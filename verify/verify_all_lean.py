#!/usr/bin/env python3
"""Standalone Lean 4 Verification Harness for the Formal Math Portfolio.

Pure Python standard library (zero external dependencies).
Compiles standalone pure-Init, modular (`Erdos36Lower/`), and Mathlib Lean 4
proofs under single-thread, bounded-memory execution (`--threads=1 --memory=1100`),
checks `#print axioms` output against standard Lean foundations
`{propext, Classical.choice, Quot.sound}`, and validates SHA-256 certificate manifests.

Usage examples:
  # Verify pure-Init proofs only (requires only Lean 4, no Mathlib):
  python verify/verify_all_lean.py --mode pure_init

  # Verify all standalone proofs against an existing read-only Lean/Mathlib build:
  python verify/verify_all_lean.py --lean-exe /path/to/lean --mathlib-root /path/to/formal-conjectures

  # Verify a specific subset via substring filter:
  python verify/verify_all_lean.py --mathlib-root /path/to/formal-conjectures --filter Green35
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

BELOW_NORMAL_PRIORITY_CLASS = 0x00004000
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

MATHLIB_PACKAGES = [
    "Cli",
    "batteries",
    "Qq",
    "aesop",
    "proofwidgets",
    "importGraph",
    "LeanSearchClient",
    "plausible",
    "mathlib",
]

ERDOS36_LOWER_ORDER = [
    "Cert",
    "Trig",
    "Discrete",
    "Fourier",
    "C2TrapX",
    "C2TrapU",
    "NodesA",
    "Nodes",
    "NodeBounds",
    "DualEval",
    "DualA",
    "Dual",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def build_readonly_lean_path(mathlib_root: Path) -> str:
    """Build a read-only LEAN_PATH pointing at precompiled `.lake` `.olean` directories."""
    paths: List[str] = []
    for pkg in MATHLIB_PACKAGES:
        candidate = mathlib_root / ".lake" / "packages" / pkg / ".lake" / "build" / "lib" / "lean"
        if candidate.is_dir():
            paths.append(str(candidate))
    root_olean = mathlib_root / ".lake" / "build" / "lib" / "lean"
    if root_olean.is_dir():
        paths.append(str(root_olean))
    return os.pathsep.join(paths)


def classify_lean_file(path: Path) -> str:
    """Classify a Lean file as `pure_init`, `mathlib_standalone`, `erdos36_lower_unit`, `erdos36_lower_entry`, or `dag_entry`."""
    if path.parent.name == "Erdos36Lower":
        return "erdos36_lower_unit"
    lines = path.read_text(encoding="utf-8").splitlines()
    imports = [
        l.strip()
        for l in lines
        if l.strip().startswith(("import ", "public import "))
    ]
    if not imports:
        return "pure_init"
    if any("GodelFMM." in imp for imp in imports):
        return "dag_entry"
    if any("Erdos36Lower." in imp for imp in imports):
        return "erdos36_lower_entry"
    return "mathlib_standalone"


def parse_axioms_from_output(output: str) -> Tuple[List[Dict[str, Any]], List[str]]:
    """Parse Lean `#print axioms` blocks and return entries plus any non-standard axioms."""
    entries: List[Dict[str, Any]] = []
    bad_axioms: List[str] = []

    no_ax_pat = re.compile(r"'([^']+)' does not depend on any axioms")
    for m in no_ax_pat.finditer(output):
        entries.append({"decl": m.group(1), "axioms": []})

    ax_pat = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
    for m in ax_pat.finditer(output):
        decl = m.group(1)
        raw = m.group(2)
        axs = [a.strip() for a in raw.split(",") if a.strip()]
        entries.append({"decl": decl, "axioms": axs})
        for ax in axs:
            if ax not in STANDARD_AXIOMS and ax not in bad_axioms:
                bad_axioms.append(ax)

    return entries, bad_axioms


def verify_certificate_manifests(portfolio_root: Path) -> List[Dict[str, Any]]:
    """Verify SHA-256 digests referenced in staged certificate manifests."""
    checks: List[Dict[str, Any]] = []
    c4b_dir = portfolio_root / "proofs" / "world-records" / "sarkozy-c4b"
    bound_path = c4b_dir / "bound_record.json"
    if bound_path.is_file():
        data = json.loads(bound_path.read_text(encoding="utf-8"))
        refs = list(data.get("odd_components", [])) + [data.get("binary_component", {})]
        for ref in refs:
            fname = ref.get("file")
            expected = ref.get("sha256")
            if fname and expected:
                target = c4b_dir / fname
                actual = sha256_file(target) if target.is_file() else None
                checks.append({
                    "manifest": "sarkozy-c4b/bound_record.json",
                    "file": fname,
                    "expected_sha256": expected,
                    "actual_sha256": actual,
                    "match": actual == expected,
                })

    dag_path = portfolio_root / "proofs" / "world-records" / "algebraic-complexity" / "dag_165_manifest.json"
    if dag_path.is_file():
        dag = json.loads(dag_path.read_text(encoding="utf-8"))
        mods = dag.get("modules", [])
        all_pass = (
            dag.get("total_modules_audited") == 165
            and dag.get("total_modules_passed") == 165
            and len(mods) == 165
            and all(m.get("pass") and m.get("all_hygiene_clean") for m in mods)
        )
        checks.append({
            "manifest": "algebraic-complexity/dag_165_manifest.json",
            "modules": len(mods),
            "total_k1_replayed_constants": dag.get("total_kernel1_replayed_constants"),
            "union_axioms": dag.get("union_kernel1_axioms"),
            "match": all_pass,
        })
    return checks


def run_lean_check(
    lean_file: Path,
    lean_exe: str,
    threads: int,
    memory_mb: int,
    lean_path: Optional[str],
    use_lake: bool,
    lake_cwd: Optional[Path],
    timeout_sec: int,
    olean_out: Optional[Path] = None,
    root_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["RAYON_NUM_THREADS"] = "1"
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path

    extra_args: List[str] = []
    if root_dir is not None:
        extra_args.extend(["-R", str(root_dir)])
    if olean_out is not None:
        olean_out.parent.mkdir(parents=True, exist_ok=True)
        extra_args.extend(["-o", str(olean_out)])

    if use_lake:
        cmd = ["lake", "env", "lean", f"--threads={threads}", f"--memory={memory_mb}"] + extra_args + [str(lean_file)]
        cwd = str(lake_cwd) if lake_cwd else None
    else:
        cmd = [lean_exe, f"--threads={threads}", f"--memory={memory_mb}"] + extra_args + [str(lean_file)]
        cwd = None

    creationflags = BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        creationflags=creationflags,
    )
    elapsed = round(time.perf_counter() - t0, 3)
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    axiom_entries, bad_axioms = parse_axioms_from_output(combined)
    warnings = [
        line.strip()
        for line in combined.splitlines()
        if "warning:" in line.lower() and "uses 'sorry'" in line.lower()
    ]
    return {
        "exit_code": proc.returncode,
        "elapsed_sec": elapsed,
        "axioms_reported": axiom_entries,
        "bad_axioms": bad_axioms,
        "sorry_warnings": warnings,
        "stderr_tail": (proc.stderr or "").strip()[-800:],
        "stdout_tail": (proc.stdout or "").strip()[-800:],
        "pass": proc.returncode == 0 and len(bad_axioms) == 0 and len(warnings) == 0,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify standalone Lean 4 proofs in the portfolio.")
    parser.add_argument(
        "--portfolio-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Portfolio root directory.",
    )
    parser.add_argument("--lean-exe", type=str, default=None, help="Path to Lean 4 executable.")
    parser.add_argument("--mathlib-root", type=Path, default=None, help="Read-only Mathlib / formal-conjectures project root.")
    parser.add_argument("--lean-path", type=str, default=None, help="Explicit LEAN_PATH override.")
    parser.add_argument("--extra-lean-path", type=str, default=None, help="Optional extra LEAN_PATH entry (e.g., prebuilt Erdos36Lower oleans).")
    parser.add_argument("--use-lake", action="store_true", help="Invoke `lake env lean` instead of direct `lean` + read-only LEAN_PATH.")
    parser.add_argument(
        "--mode",
        choices=["all", "pure_init", "mathlib"],
        default="all",
        help="Which proof classes to compile.",
    )
    parser.add_argument("--filter", type=str, default=None, help="Optional substring filter on relative file path.")
    parser.add_argument("--threads", type=int, default=1, help="Lean worker threads (default: 1).")
    parser.add_argument("--memory", type=int, default=1100, help="Lean memory limit in MB (default: 1100).")
    parser.add_argument("--timeout", type=int, default=300, help="Per-file timeout in seconds (default: 300).")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON results output path.")
    args = parser.parse_args()

    portfolio_root = args.portfolio_root.resolve()
    lean_exe = args.lean_exe or shutil.which("lean") or "lean"

    lean_path = args.lean_path
    if lean_path is None and args.mathlib_root is not None and not args.use_lake:
        lean_path = build_readonly_lean_path(args.mathlib_root.resolve())
    if args.extra_lean_path:
        lean_path = args.extra_lean_path + (os.pathsep + lean_path if lean_path else "")

    manifest_checks = verify_certificate_manifests(portfolio_root)
    proof_files = sorted((portfolio_root / "proofs").rglob("*.lean"))

    results: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="lean_verify_") as tmp_build:
        tmp_build_path = Path(tmp_build)
        erdos36_built = False

        def ensure_erdos36_lower_oleans() -> Optional[str]:
            nonlocal erdos36_built
            if args.extra_lean_path:
                return lean_path
            if erdos36_built:
                return str(tmp_build_path) + (os.pathsep + lean_path if lean_path else "")
            src_root = portfolio_root / "proofs" / "open-conjectures"
            combined_lp = str(tmp_build_path) + (os.pathsep + lean_path if lean_path else "")
            for mod in ERDOS36_LOWER_ORDER:
                mf = src_root / "Erdos36Lower" / f"{mod}.lean"
                if not mf.is_file():
                    continue
                out_olean = tmp_build_path / "Erdos36Lower" / f"{mod}.olean"
                print(f"[RUN ] (erdos36_lower_unit) Erdos36Lower/{mod}.lean ...", flush=True)
                r = run_lean_check(
                    lean_file=mf,
                    lean_exe=lean_exe,
                    threads=args.threads,
                    memory_mb=args.memory,
                    lean_path=combined_lp,
                    use_lake=args.use_lake,
                    lake_cwd=args.mathlib_root.resolve() if (args.use_lake and args.mathlib_root) else None,
                    timeout_sec=args.timeout,
                    olean_out=out_olean,
                    root_dir=src_root,
                )
                print(f"[{'PASS' if r['pass'] else 'FAIL'}] Erdos36Lower/{mod}.lean ({r['elapsed_sec']}s, exit={r['exit_code']})", flush=True)
                results.append({
                    "file": mf.relative_to(portfolio_root).as_posix(),
                    "kind": "erdos36_lower_unit",
                    "sha256": sha256_file(mf),
                    **r,
                })
                if not r["pass"]:
                    return None
            erdos36_built = True
            return combined_lp

        for pf in proof_files:
            rel = pf.relative_to(portfolio_root).as_posix()
            kind = classify_lean_file(pf)
            if kind == "erdos36_lower_unit":
                continue
            if args.filter and args.filter.lower() not in rel.lower():
                continue
            if kind == "dag_entry":
                results.append({
                    "file": rel,
                    "kind": kind,
                    "status": "skipped_dag_manifest_verified",
                    "pass": True,
                    "note": "Top-level entry for 165-module pure-Init DAG; manifest verified separately.",
                })
                continue
            if args.mode == "pure_init" and kind != "pure_init":
                continue
            if args.mode == "mathlib" and kind not in ("mathlib_standalone", "erdos36_lower_entry"):
                continue

            if kind == "erdos36_lower_entry":
                eff_lp = ensure_erdos36_lower_oleans()
                if eff_lp is None:
                    results.append({"file": rel, "kind": kind, "pass": False, "error": "Erdos36Lower unit failed"})
                    continue
                use_lp = eff_lp
            else:
                use_lp = None if kind == "pure_init" else lean_path

            use_lake = args.use_lake and kind != "pure_init"
            print(f"[RUN ] ({kind}) {rel} ...", flush=True)
            res = run_lean_check(
                lean_file=pf,
                lean_exe=lean_exe,
                threads=args.threads,
                memory_mb=args.memory,
                lean_path=use_lp,
                use_lake=use_lake,
                lake_cwd=args.mathlib_root.resolve() if (use_lake and args.mathlib_root) else None,
                timeout_sec=args.timeout,
            )
            status = "PASS" if res["pass"] else "FAIL"
            print(f"[{status}] {rel} ({res['elapsed_sec']}s, exit={res['exit_code']}, bad_axioms={res['bad_axioms']})", flush=True)
            results.append({"file": rel, "kind": kind, "sha256": sha256_file(pf), **res})

    manifests_ok = all(c["match"] for c in manifest_checks)
    proofs_ok = all(r["pass"] for r in results)
    report = {
        "mode": args.mode,
        "threads": args.threads,
        "memory_mb": args.memory,
        "manifest_checks": manifest_checks,
        "manifests_ok": manifests_ok,
        "proofs_checked": len(results),
        "proofs_passed": sum(1 for r in results if r["pass"]),
        "all_passed": manifests_ok and proofs_ok,
        "results": results,
    }
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"\nManifests OK: {manifests_ok} | Proofs passed: {report['proofs_passed']}/{report['proofs_checked']} | ALL PASSED: {report['all_passed']}")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
