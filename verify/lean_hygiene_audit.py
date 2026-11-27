#!/usr/bin/env python3
"""Standalone Lean 4 Proof Hygiene Auditor.

Pure Python standard library (zero external dependencies).
Scans every `.lean` file in a target directory tree (after stripping nested
`/- ... -/` block comments, `-- ...` line comments, and string literals) and
verifies:
  - zero `sorry`
  - zero `admit`
  - zero `native_decide`
  - zero custom `axiom` declarations
  - zero `unsafe`, `@[implemented_by]`, or `@[extern]` escapes
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 nested `/- ... -/` comments, `-- ...` comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if depth == 0 and ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth += 1
            out.append("  ")
            i += 2
            continue
        if depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            out.append("  ")
            i += 2
            continue
        if depth == 0 and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if depth > 0:
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def check_lean_hygiene(raw: str) -> Dict[str, Any]:
    code = strip_lean_comments_and_strings(raw)
    checks = {
        "sorry_count": len(re.findall(r"\bsorry\b", code)),
        "admit_count": len(re.findall(r"\badmit\b", code)),
        "native_decide_count": len(re.findall(r"\bnative_decide\b", code)),
        "custom_axiom_count": len(re.findall(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", code)),
        "unsafe_count": len(re.findall(r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b", code)),
        "implemented_by_count": len(re.findall(r"implemented_by\b", code)),
        "extern_attr_count": len(re.findall(r"@\[[^\]]*\bextern\b", code)),
    }
    return {"clean": all(v == 0 for v in checks.values()), **checks}


def audit_tree(root: Path) -> Dict[str, Any]:
    lean_results: List[Dict[str, Any]] = []
    for path in sorted(root.rglob("*.lean")):
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        hygiene = check_lean_hygiene(text)
        lean_results.append({
            "file": path.relative_to(root).as_posix(),
            "lines": len(text.splitlines()),
            "bytes": path.stat().st_size,
            "sha256": sha256_file(path),
            **hygiene,
        })

    failures = [r for r in lean_results if not r["clean"]]
    return {
        "root": root.name,
        "lean_files_scanned": len(lean_results),
        "lean_hygiene_failures": len(failures),
        "lean_totals": {
            "total_lines": sum(r["lines"] for r in lean_results),
            "sorry_count": sum(r["sorry_count"] for r in lean_results),
            "admit_count": sum(r["admit_count"] for r in lean_results),
            "native_decide_count": sum(r["native_decide_count"] for r in lean_results),
            "custom_axiom_count": sum(r["custom_axiom_count"] for r in lean_results),
            "unsafe_count": sum(r["unsafe_count"] for r in lean_results),
        },
        "all_checks_passed": len(failures) == 0,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Standalone Lean 4 Proof Hygiene Auditor")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (default: parent of verify/).",
    )
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON output path.")
    args = parser.parse_args()

    result = audit_tree(args.root.resolve())
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

    print(json.dumps(result, indent=2))
    return 0 if result["all_checks_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
