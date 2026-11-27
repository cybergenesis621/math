#!/usr/bin/env python3
"""Topological Pure-Init Lean 4 Module Compiler & Strict Axiom Auditor.

Pure Python standard library (zero external dependencies).
Discovers the exact transitive import DAG rooted at one or more Lean 4 modules,
compiles every module in topological order using `lean -R <src-root> -o <out>`,
and runs a fresh `lean --stdin` `#check` + `#print axioms` audit on every
requested theorem, failing if any non-standard axiom appears.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Set, Tuple

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def parse_imports(path: Path) -> List[str]:
    txt = path.read_text(encoding="utf-8")
    return re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", txt, re.M)


def discover_dag(src_root: Path, roots: List[str]) -> Tuple[Dict[str, Path], Dict[str, List[str]]]:
    paths: Dict[str, Path] = {}
    deps: Dict[str, List[str]] = {}
    queue = list(roots)
    while queue:
        mod = queue.pop(0)
        if mod in paths:
            continue
        fp = src_root.joinpath(*mod.split(".")).with_suffix(".lean")
        if not fp.is_file():
            raise FileNotFoundError(f"Missing Lean module {mod} (expected {fp})")
        imps = parse_imports(fp)
        paths[mod] = fp
        deps[mod] = imps
        for imp in imps:
            if imp not in paths:
                queue.append(imp)
    return paths, deps


def compile_one(
    lean_exe: str,
    src_root: Path,
    out_dir: Path,
    mod: str,
    src_path: Path,
    memory_mb: int,
    threads_per_proc: int,
) -> Tuple[str, float]:
    t0 = time.monotonic()
    olean_path = out_dir.joinpath(*mod.split(".")).with_suffix(".olean")
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    existing = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = str(out_dir) + (os.pathsep + existing if existing else "")
    cmd = [
        lean_exe,
        f"--threads={threads_per_proc}",
        f"--memory={memory_mb}",
        "-R",
        str(src_root),
        "-o",
        str(olean_path),
        str(src_path),
    ]
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt = time.monotonic() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"FAILED compiling {mod} (rc={proc.returncode}, {dt:.2f}s):\n"
            f"{proc.stdout}\n{proc.stderr}"
        )
    return mod, dt


def audit_theorems(
    lean_exe: str,
    out_dir: Path,
    roots: List[str],
    theorems: List[str],
    allowed_axioms: Set[str],
) -> None:
    if not theorems:
        return
    lines = [f"import {m}" for m in roots]
    for thm in theorems:
        lines.append(f"#check @{thm}")
        lines.append(f"#print axioms {thm}")
    script = "\n".join(lines) + "\n"
    env = os.environ.copy()
    existing = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = str(out_dir) + (os.pathsep + existing if existing else "")
    proc = subprocess.run(
        [lean_exe, "--stdin"],
        input=script,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    print(proc.stdout.strip())
    if proc.stderr.strip():
        print(proc.stderr.strip(), file=sys.stderr)
    if proc.returncode != 0:
        raise RuntimeError(f"Theorem/axiom audit failed (rc={proc.returncode})")

    seen_decls: Set[str] = set()
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", proc.stdout):
        seen_decls.add(m.group(1))
    for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout, re.S):
        decl = m.group(1)
        seen_decls.add(decl)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = sorted(axs - allowed_axioms)
        if bad:
            raise RuntimeError(f"Disallowed axioms on {decl}: {bad} (allowed={sorted(allowed_axioms)})")

    for thm in theorems:
        if thm not in seen_decls:
            raise RuntimeError(f"Expected axiom report for {thm}, got {sorted(seen_decls)}")


def compile_dag(
    lean_exe: str,
    src_root: Path,
    roots: List[str],
    theorems: List[str],
    jobs: int,
    memory_mb: int,
    threads_per_proc: int,
    allowed_axioms: Set[str],
) -> None:
    t_all = time.monotonic()
    paths, deps = discover_dag(src_root, roots)
    in_deg: Dict[str, int] = {m: len(deps[m]) for m in paths}
    rev: Dict[str, List[str]] = {m: [] for m in paths}
    for m, imps in deps.items():
        for imp in imps:
            rev[imp].append(m)

    ready = sorted(m for m, d in in_deg.items() if d == 0)
    done = 0
    total = len(paths)
    print(f"[compile_dag] Root(s)={roots} | Total modules={total} | jobs={jobs}")

    with tempfile.TemporaryDirectory(prefix="lean_dag_") as tmp:
        out_dir = Path(tmp)
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            inflight: Dict[concurrent.futures.Future, str] = {}
            while ready or inflight:
                while ready and len(inflight) < jobs:
                    m = ready.pop(0)
                    fut = pool.submit(
                        compile_one,
                        lean_exe,
                        src_root,
                        out_dir,
                        m,
                        paths[m],
                        memory_mb,
                        threads_per_proc,
                    )
                    inflight[fut] = m
                done_futs, _ = concurrent.futures.wait(
                    inflight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
                )
                for fut in done_futs:
                    inflight.pop(fut)
                    mod, dt = fut.result()
                    done += 1
                    if done == total or done % 25 == 0 or total <= 15:
                        print(f"  [{done}/{total}] {mod} ({dt:.2f}s)")
                    for child in rev[mod]:
                        in_deg[child] -= 1
                        if in_deg[child] == 0:
                            ready.append(child)
                    ready.sort()

        if done != total:
            raise RuntimeError(f"Cycle detected in module DAG: compiled {done}/{total}")

        audit_theorems(lean_exe, out_dir, roots, theorems, allowed_axioms)
    print(f"[compile_dag] PASS: {total}/{total} modules compiled & audited in {time.monotonic() - t_all:.2f}s")


def main() -> int:
    ap = argparse.ArgumentParser(description="Compile & audit a Pure-Init Lean 4 module DAG.")
    ap.add_argument("--src-root", type=Path, required=True)
    ap.add_argument("--root-module", action="append", required=True, dest="roots")
    ap.add_argument("--theorem", action="append", default=[], dest="theorems")
    ap.add_argument("--lean-exe", default="lean")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--memory", type=int, default=2048)
    ap.add_argument("--allowed-axioms", default="propext,Classical.choice,Quot.sound")
    args = ap.parse_args()

    allowed = {a.strip() for a in args.allowed_axioms.split(",") if a.strip()}
    compile_dag(
        lean_exe=args.lean_exe,
        src_root=args.src_root.resolve(),
        roots=args.roots,
        theorems=args.theorems,
        jobs=args.jobs,
        memory_mb=args.memory,
        threads_per_proc=args.threads,
        allowed_axioms=allowed,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
