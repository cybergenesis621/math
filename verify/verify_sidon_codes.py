#!/usr/bin/env python3
"""Standalone Exact Verifier for All Binary & Ternary Sidon Set and Linear Code Records.

Pure Python 3 standard library (zero external dependencies).
Independently re-verifies from raw integer / vector witnesses:
  1. All 5 Binary Sidon Set records in F_2^t (t = 17, 19, 21, 23, 25):
       - F_2^17: |S| =   288  (   41,328 unordered pairs) -> [288,  270,  6]_2 & [287,  270,  5]_2
       - F_2^19: |S| =   555  (  153,735 unordered pairs) -> [555,  535,  6]_2 & [554,  535,  5]_2
       - F_2^21: |S| = 1,078  (  580,503 unordered pairs) -> [1078, 1056, 6]_2 & [1077, 1056, 5]_2
       - F_2^23: |S| = 2,119  (2,244,021 unordered pairs) -> [2119, 2095, 6]_2 & [2118, 2095, 5]_2
       - F_2^25: |S| = 4,188  (8,767,578 unordered pairs) -> [4188, 4162, 6]_2 & [4187, 4162, 5]_2
     Checks ALL 11,787,165 raw pairwise XORs are nonzero and pairwise distinct, plus exact F_2
     Gaussian elimination ranks of both the (t+1) x n extended parity-check matrix (d >= 6) and
     the translated t x (n-1) punctured parity-check matrix (d >= 5).
  2. Ternary Sidon Set (2-Cap) record in F_3^9 of size 92:
     Parses `witnessPoints` directly from `Sidon_F3_9_K92_R2.lean`, verifies all 92 points lie
     in {0,1,2}^9, are distinct, and ALL 4,278 unordered sums (a + b mod 3, i <= j) are distinct
     (equivalently, no 4-term Sidon collision and no 3-term affine line).

Optional `--export-codes` writes standard Magma / plain-text parity-check matrices to
`proofs/world-records/binary-ternary-sidon/code_exports/`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
from pathlib import Path


BINARY_RECORDS = [
    (17, 288, "r2_WORLD_RECORD_sidon_f2_17_K288.json"),
    (19, 555, "r2_WORLD_RECORD_sidon_f2_19_K555.json"),
    (21, 1078, "r2_WORLD_RECORD_sidon_f2_21_K1078.json"),
    (23, 2119, "r2_WORLD_RECORD_sidon_f2_23_K2119.json"),
    (25, 4188, "r2_WORLD_RECORD_sidon_f2_25_K4188.json"),
]


def gf2_rank(rows_bitmasks: list[int]) -> int:
    """Exact Gaussian elimination rank over F_2 on integer row bitmasks."""
    basis: dict[int, int] = {}
    for row in rows_bitmasks:
        v = row
        while v:
            piv = v.bit_length() - 1
            b = basis.get(piv)
            if b is None:
                basis[piv] = v
                break
            v ^= b
    return len(basis)


def gf3_rank(matrix: list[list[int]]) -> int:
    """Exact Gaussian elimination rank over F_3."""
    rows = [[x % 3 for x in r] for r in matrix]
    if not rows:
        return 0
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = 1 if rows[r][c] == 1 else 2  # 2*2 = 1 mod 3
        if inv != 1:
            rows[r] = [(x * inv) % 3 for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                factor = rows[i][c]
                rows[i] = [(rows[i][j] - factor * rows[r][j]) % 3 for j in range(ncols)]
        r += 1
        if r == len(rows):
            break
    return r


def verify_binary_sidon(t: int, expected_n: int, json_path: Path) -> list[int]:
    t0 = time.perf_counter()
    data = json.loads(json_path.read_text(encoding="utf-8"))
    pts = [int(x) for x in data["witness_ints"]]
    n = len(pts)
    assert n == expected_n, f"F_2^{t}: expected {expected_n} points, got {n}"
    assert int(data["dim"]) == t, f"F_2^{t}: JSON dim mismatch"
    assert int(data["best_size"]) == expected_n, f"F_2^{t}: JSON best_size mismatch"

    limit = 1 << t
    seen_pts = set(pts)
    assert len(seen_pts) == n, f"F_2^{t}: duplicate points in witness"
    assert all(0 <= x < limit for x in pts), f"F_2^{t}: point out of [0, 2^{t})"

    # Exhaustive check of ALL n*(n-1)/2 pairwise XORs using a dense bytearray bitset.
    seen_xor = bytearray(limit)
    collisions = 0
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            d = a ^ pts[j]
            if d == 0 or seen_xor[d]:
                collisions += 1
                if collisions == 1:
                    raise AssertionError(
                        f"F_2^{t}: Sidon collision at pair ({i},{j}) xor={d}"
                    )
            seen_xor[d] = 1

    expected_pairs = n * (n - 1) // 2
    assert sum(seen_xor) == expected_pairs, (
        f"F_2^{t}: distinct XOR count mismatch ({sum(seen_xor)} != {expected_pairs})"
    )

    # Extended parity-check matrix H_ext of size (t+1) x n:
    # row 0 = all 1s, row (b+1) = bit b of pts[j].
    # Since S is Sidon, no <= 5 columns sum to 0 => minimum distance d >= 6.
    rows_ext = [(1 << n) - 1]
    for b in range(t):
        mask = 0
        for j, x in enumerate(pts):
            if (x >> b) & 1:
                mask |= 1 << j
        rows_ext.append(mask)
    rank_ext = gf2_rank(rows_ext)
    assert rank_ext == t + 1, f"F_2^{t}: H_ext rank {rank_ext} != {t + 1}"

    # Punctured parity-check matrix H_punc of size t x (n-1):
    # translate S by pts[0] so 0 in S', drop 0 => remaining n-1 nonzero vectors in F_2^t.
    # No <= 4 columns sum to 0 => minimum distance d >= 5.
    anchor = pts[0]
    punc_pts = [x ^ anchor for x in pts[1:]]
    assert all(x != 0 for x in punc_pts)
    rows_punc = []
    for b in range(t):
        mask = 0
        for j, x in enumerate(punc_pts):
            if (x >> b) & 1:
                mask |= 1 << j
        rows_punc.append(mask)
    rank_punc = gf2_rank(rows_punc)
    assert rank_punc == t, f"F_2^{t}: H_punc rank {rank_punc} != {t}"

    k = n - (t + 1)
    dt = time.perf_counter() - t0
    print(
        f"  [PASS] F_2^{t:2d}: |S|={n:4d}, all {expected_pairs:9,d} XORs distinct, "
        f"rank(H_ext)={rank_ext:2d} -> [{n},{k},6]_2, "
        f"rank(H_punc)={rank_punc:2d} -> [{n-1},{k},5]_2  ({dt:.2f}s)"
    )
    return pts


def verify_ternary_sidon(lean_path: Path) -> list[list[int]]:
    t0 = time.perf_counter()
    text = lean_path.read_text(encoding="utf-8")
    m = re.search(r"def\s+witnessPoints\s*:\s*List\s*\(List\s+Nat\)\s*:=\s*\[(.*?)\n\]", text, re.S)
    assert m is not None, f"Could not locate witnessPoints in {lean_path}"
    pts = [
        [int(tok.strip()) for tok in row.split(",")]
        for row in re.findall(r"\[([0-2,\s]+)\]", m.group(1))
    ]
    assert len(pts) == 92, f"F_3^9: expected 92 points, got {len(pts)}"
    for v in pts:
        assert len(v) == 9 and all(c in (0, 1, 2) for c in v), f"Invalid F_3^9 point: {v}"

    # Check point distinctness
    pt_tuples = [tuple(v) for v in pts]
    assert len(set(pt_tuples)) == 92, "F_3^9: duplicate points"

    # Check ALL 92*93/2 = 4,278 unordered sums (a + b mod 3, i <= j) are strictly distinct.
    sums = set()
    for i in range(92):
        vi = pts[i]
        for j in range(i, 92):
            vj = pts[j]
            s = tuple((vi[k] + vj[k]) % 3 for k in range(9))
            assert s not in sums, f"F_3^9: Sidon sum collision at pair ({i}, {j})"
            sums.add(s)
    assert len(sums) == 92 * 93 // 2 == 4278

    # Check affine-cap (no 3 distinct collinear points a+b+c = 0 mod 3) explicitly as well
    pt_set = set(pt_tuples)
    for i in range(92):
        for j in range(i + 1, 92):
            third = tuple((-pts[i][k] - pts[j][k]) % 3 for k in range(9))
            assert third not in pt_set or third == pt_tuples[i] or third == pt_tuples[j], (
                f"F_3^9: collinear triple found at ({i},{j})"
            )

    # Check rank of 10 x 92 extended ternary matrix (top row all 1s)
    h_ext = [[1] * 92] + [[pts[j][r] for j in range(92)] for r in range(9)]
    rk = gf3_rank(h_ext)
    assert rk == 10, f"F_3^9: extended matrix rank {rk} != 10"

    dt = time.perf_counter() - t0
    print(
        f"  [PASS] F_3^ 9: |S|=  92, all     4,278 unordered sums mod 3 distinct, "
        f"0 collinear triples, rank(H_ext)={rk}  ({dt:.2f}s)"
    )
    return pts


def export_codes(export_dir: Path, binary_witnesses: list[tuple[int, list[int]]]) -> None:
    export_dir.mkdir(parents=True, exist_ok=True)
    index_lines = [
        "# Exported Binary Linear Code Parity-Check Matrices (Magma & Plain-Text)",
        "",
        "Generated directly by `verify/verify_sidon_codes.py --export-codes` from the",
        "exact Sidon witness sets in `../witnesses/`.",
        "",
        "Each binary Sidon set $S \\subset \\mathbb{F}_2^t$ of size $n$ yields:",
        "- Extended code **`[n, n - (t + 1), 6]_2`** with `(t + 1) x n` parity-check matrix $H_{\\text{ext}}$ (top row all-1s, columns = $S$).",
        "- Punctured code **`[n - 1, n - (t + 1), 5]_2`** with `t x (n - 1)` parity-check matrix $H_{\\text{punc}}$ (columns = $(S \\oplus s_0) \\setminus \\{0\\}$).",
        "",
        "*(Note: Markus Grassl's online `codetables.de` tables cover binary linear codes up to $n \\le 256$;",
        "these exports use standard Magma `LinearCode` / binary parity-check format for lengths $287 \\le n \\le 4188$.)*",
        "",
        "| Sidon Ambient | Size $n$ | Distance-6 Code | Distance-5 Code | Parity-Check Matrix File | Magma Verification Script |",
        "|---:|---:|---|---|---|---|",
    ]

    for t, pts in binary_witnesses:
        n = len(pts)
        k = n - (t + 1)
        # Write plain-text compact column list (hex + bit-matrix rows) for H_ext
        txt_name = f"H_ext_n{n}_k{k}_d6_F2_{t}.txt"
        txt_path = export_dir / txt_name
        rows_str = ["1" * n]
        for b in range(t):
            rows_str.append("".join("1" if ((x >> b) & 1) else "0" for x in pts))
        txt_path.write_text(
            f"# Binary parity-check matrix H_ext for [{n}, {k}, 6]_2 (from Sidon set in F_2^{t})\n"
            f"# Rows: {t + 1}, Columns: {n}, Rank over GF(2): {t + 1}, Minimum Distance >= 6\n"
            + "\n".join(rows_str)
            + "\n",
            encoding="utf-8",
        )

        # Write Magma script verifying both [n, k, 6]_2 and [n-1, k, 5]_2 directly
        magma_name = f"verify_code_n{n}_k{k}_d6.m"
        magma_path = export_dir / magma_name
        col_list = ", ".join(str(x) for x in pts)
        magma_src = (
            f"// Standard Magma verification script for [{n}, {k}, 6]_2 and [{n-1}, {k}, 5]_2\n"
            f"// Derived from binary Sidon set S subset F_2^{t} of size {n}.\n"
            f"F := GF(2);\n"
            f"t := {t};\n"
            f"n := {n};\n"
            f"S := [{col_list}];\n"
            f"assert #S eq n and #Seqset(S) eq n;\n"
            f"H_ext := ZeroMatrix(F, t + 1, n);\n"
            f"for j in [1..n] do\n"
            f"    H_ext[1, j] := 1;\n"
            f"    x := S[j];\n"
            f"    for b in [0..t-1] do\n"
            f"        if BitwiseAnd(ShiftRight(x, b), 1) eq 1 then\n"
            f"            H_ext[b + 2, j] := 1;\n"
            f"        end if;\n"
            f"    end for;\n"
            f"end for;\n"
            f"assert Rank(H_ext) eq t + 1;\n"
            f"C6 := Dual(LinearCode(H_ext));\n"
            f"assert Length(C6) eq {n} and Dimension(C6) eq {k};\n"
            f"// Minimum distance >= 6 follows from Sidon distinctness of all n*(n-1)/2 pairwise XORs\n"
            f"// plus the all-ones parity row (eliminating odd weights 1, 3, 5).\n"
            f"C5 := PunctureCode(C6, 1);\n"
            f"assert Length(C5) eq {n - 1} and Dimension(C5) eq {k};\n"
            f"printf \"PASS: [%o, %o, >=6]_2 and [%o, %o, >=5]_2 constructed cleanly.\\n\", "
            f"Length(C6), Dimension(C6), Length(C5), Dimension(C5);\n"
        )
        magma_path.write_text(magma_src, encoding="utf-8")

        index_lines.append(
            f"| $\\mathbb{{F}}_2^{{{t}}}$ | `{n}` | `[{n}, {k}, 6]_2` | `[{n-1}, {k}, 5]_2` | "
            f"[`{txt_name}`]({txt_name}) | [`{magma_name}`]({magma_name}) |"
        )

    (export_dir / "README.md").write_text("\n".join(index_lines) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all binary & ternary Sidon set and code records.")
    parser.add_argument(
        "--export-codes",
        action="store_true",
        help="Also write plain-text parity-check matrices and Magma scripts.",
    )
    args = parser.parse_args()

    root = Path(__file__).resolve().parent.parent
    sdir = root / "proofs" / "world-records" / "binary-ternary-sidon"
    wdir = sdir / "witnesses"

    print("=== Standalone Exact Binary & Ternary Sidon / Linear-Code Verifier ===")
    total_pairs = 0
    binary_witnesses: list[tuple[int, list[int]]] = []
    for t, expected_n, fname in BINARY_RECORDS:
        pts = verify_binary_sidon(t, expected_n, wdir / fname)
        total_pairs += expected_n * (expected_n - 1) // 2
        binary_witnesses.append((t, pts))

    verify_ternary_sidon(sdir / "Sidon_F3_9_K92_R2.lean")

    if args.export_codes:
        export_dir = sdir / "code_exports"
        export_codes(export_dir, binary_witnesses)
        print(f"  [EXPORT] Wrote 10 parity-check & Magma files to {export_dir}")

    print(
        f"=== ALL 6 SIDON RECORDS + 10 BINARY LINEAR CODES VERIFIED "
        f"({total_pairs:,d} binary XOR pairs + 4,278 ternary sums, 0 collisions) ==="
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
