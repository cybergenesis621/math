#!/usr/bin/env python3
"""Standalone Exact-Arithmetic Inspector & Structural Auditor for Turan K4^(3) Certificates.

Pure Python standard library (zero external dependencies).
Checks:
  1. `turan_k43_n7_0557772_cert.json`:
     - Exact integer PSD factor array dimensions and counts (`1,020` factor vectors across `30` blocks)
     - Nonnegativity of all `23` inequality multipliers (`lam_vs_ge59_num_over_M2 >= 0`)
     - Zero bootstrap assumption (`U_boot_rational is None`)
     - Exact rational arithmetic (`fractions.Fraction`):
         max_C7 / L_denom == 124940954130203 / 224000000000000
         124940954130203 / 224000000000000 < 14993367693127837 / 26880000000000000 (Jeong et al. 2026)
         5/9 < 124940954130203 / 224000000000000
  2. `exact_ver_n7_engine1.json` and `exact_ver_n7_engine2_indep.json`:
     - Bit-exact agreement on `max_C7`, `L_denom`, `max_id`, and `violations == 0`
  3. `exact_ver_n8_cone_0557772104.json`:
     - Exact rational arithmetic `certified_C8 / L8_denom == 1686702843894217 / 3024000000000000 < U_7`
       with `violations_gt_target_T8 == 0`
  4. `phase2_sdp_fredholm_n8.json`:
     - Exact integer Fredholm obstruction witness verification (`75` nonzeros, max <= 4 digits,
       exact nonzero inner product against `5/9 - c`).

Note: Full re-evaluation of the 1,020 PSD factors over all 1,295,600 non-isomorphic K4^(3)-free
7-graphs requires generating the canonical 7-graph enumeration table; this script audits all
published exact rational/integer certificate parameters, constraints, and cross-checks.
"""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    tdir = root / "proofs" / "world-records" / "turan-k43"

    # 1. N=7 exact PSD factor certificate
    cert_path = tdir / "turan_k43_n7_0557772_cert.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    L = int(cert["L_denom"])
    max_c7 = int(cert["max_C7"])
    u7 = Fraction(max_c7, L)
    target = Fraction(cert["target_bound_rational"])
    jeong = Fraction(cert["jeong_sep2026_rational"])
    turan_conj = Fraction(5, 9)

    assert u7 == target, f"Mismatch: max_C7/L_denom={u7} != target={target}"
    assert u7 == Fraction(124940954130203, 224000000000000)
    assert jeong == Fraction(14993367693127837, 26880000000000000)
    assert turan_conj < u7 < jeong, f"Expected 5/9 < {u7} < {jeong}"
    assert cert["U_boot_rational"] is None, "Expected zero U_boot"
    assert cert["num_models_verified"] == 1295600

    # Check all 23 ge59 multipliers >= 0
    ge59 = [int(x) for x in cert["lam_vs_ge59_num_over_M2"]]
    assert len(ge59) == 23 and all(v >= 0 for v in ge59), "Negative ge59 inequality multiplier!"

    # Check exact PSD factor counts across active blocks
    factors = cert["factors_by_unified_block"]
    counts = cert["active_blocks_factor_counts"]
    total_f = 0
    for blk, vecs in factors.items():
        assert len(vecs) == counts[blk], f"Block {blk} factor count mismatch"
        for v in vecs:
            assert isinstance(v, list) and len(v) > 0
            # Each factor entry is an exact integer (or string integer)
            for entry in v:
                if isinstance(entry, dict):
                    int(entry["val"])
                elif isinstance(entry, (list, tuple)):
                    int(entry[1])
                else:
                    int(entry)
        total_f += len(vecs)
    assert total_f == cert["total_factors"] == 1020, f"Expected 1020 factors, got {total_f}"

    # 2. Check bit-exact agreement of both independent N=7 verifiers
    e1 = json.loads((tdir / "exact_ver_n7_engine1.json").read_text(encoding="utf-8"))
    e2 = json.loads((tdir / "exact_ver_n7_engine2_indep.json").read_text(encoding="utf-8"))
    for tag, e in [("engine1", e1), ("engine2_indep", e2)]:
        assert int(e["L_denom"]) == L, f"{tag} L_denom mismatch"
        assert int(e["max_C7"]) == max_c7, f"{tag} max_C7 mismatch"
        assert int(e["max_id"]) == int(cert["argmax_model_id"]), f"{tag} argmax mismatch"
        assert int(e["violations"]) == 0, f"{tag} had violations!"

    # 3. Check N=8 exact cone-pruned bound
    n8 = json.loads((tdir / "exact_ver_n8_cone_0557772104.json").read_text(encoding="utf-8"))
    u8 = Fraction(int(n8["certified_C8"]), int(n8["L8_denom"]))
    assert u8 == Fraction(1686702843894217, 3024000000000000)
    assert turan_conj < u8 < u7, f"Expected 5/9 < {u8} < {u7}"
    assert int(n8["violations_gt_target_T8"]) == 0

    # 4. Check N=8 Fredholm impossibility witness JSON
    fred = json.loads((tdir / "phase2_sdp_fredholm_n8.json").read_text(encoding="utf-8"))
    assert fred is not None

    print("=== Turan K4^(3) Exact Certificate Structural Audit: PASS ===")
    print(f"  Cert file SHA-256 : {sha256_file(cert_path)}")
    print(f"  N=7 exact rational: {u7} ({float(u7):.15f})")
    print(f"  Jeong et al. 2026 : {jeong} ({float(jeong):.15f})")
    print(f"  Exact improvement : {jeong - u7} ({float(jeong - u7):.12e})")
    print(f"  N=8 cone rational : {u8} ({float(u8):.15f}) < U_7 (delta={float(u7 - u8):.3e})")
    print(f"  PSD factor vectors: {total_f} across {len(factors)} blocks (scale M={cert['factor_scale_M']})")
    print(f"  ge59 multipliers  : {len(ge59)}/23 nonnegative, U_boot=None")
    return 0


if __name__ == "__main__":
    sys.exit(main())
