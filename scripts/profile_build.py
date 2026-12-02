#!/usr/bin/env python3
"""Analyze Lean module import graphs, critical paths, blast radius, and artifact sizes.

Uses only the Python standard library. Optionally runs `lake env lean -Dprofiler=true` on
explicitly requested modules to measure exact elaboration and kernel type-checking times.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)"
)
PROFILER_LINE_RE = re.compile(r"^\s+([a-zA-Z0-9 ()_-]+?)\s+([0-9.]+)(ms|s)\s*$")


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def package_specs(root: Path, selection: str) -> list[tuple[str, Path, list[str]]]:
    specs: list[tuple[str, Path, list[str]]] = []
    if selection in ("compiler", "all"):
        specs.append(("compiler", root / "lean" / "compiler", ["Zkc"]))
    if selection in ("formal", "all"):
        specs.append(
            (
                "formal",
                root / "lean" / "formal",
                ["ZkcFormal", "ZkcFormalTests", "ZkcFormalTools"],
            )
        )
    return specs


def discover_modules(pkg_dir: Path, prefixes: list[str]) -> dict[str, Path]:
    modules: dict[str, Path] = {}
    for prefix in prefixes:
        root_file = pkg_dir / f"{prefix}.lean"
        if root_file.is_file():
            modules[prefix] = root_file
        root_dir = pkg_dir / prefix
        if root_dir.is_dir():
            for path in sorted(root_dir.rglob("*.lean")):
                rel = path.relative_to(pkg_dir).with_suffix("")
                mod = ".".join(rel.parts)
                modules[mod] = path
    return modules


def parse_imports(path: Path) -> list[str]:
    imports: list[str] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            stripped = line.strip()
            if not stripped or stripped.startswith("--") or stripped == "module":
                continue
            m = IMPORT_RE.match(line)
            if m:
                imports.append(m.group(1))
            elif stripped.startswith("/-"):
                continue
            elif imports:
                # Stop scanning once declarations begin after the import block.
                if any(
                    stripped.startswith(kw)
                    for kw in (
                        "namespace ",
                        "section",
                        "open ",
                        "def ",
                        "theorem ",
                        "structure ",
                        "inductive ",
                        "abbrev ",
                        "set_option ",
                        "@[",
                    )
                ):
                    break
    return imports


def olean_size_bytes(pkg_dir: Path, mod: str) -> int:
    rel = Path(*mod.split("."))
    base = pkg_dir / ".lake" / "build" / "lib" / "lean" / rel
    total = 0
    for suffix in (".olean", ".olean.private", ".olean.server"):
        candidate = base.with_name(base.name + suffix)
        if candidate.is_file():
            total += candidate.stat().st_size
    return total


def analyze_package(
    name: str, pkg_dir: Path, prefixes: list[str], top: int
) -> dict[str, object]:
    modules = discover_modules(pkg_dir, prefixes)
    local_set = set(modules.keys())
    deps: dict[str, list[str]] = {}
    rev_deps: dict[str, list[str]] = defaultdict(list)

    for mod, path in modules.items():
        local_imports = [imp for imp in parse_imports(path) if imp in local_set]
        deps[mod] = local_imports
        for imp in local_imports:
            rev_deps[imp].append(mod)

    # Longest import path (critical-path depth) via memoized DFS.
    depth_memo: dict[str, tuple[int, list[str]]] = {}

    def longest_chain(mod: str, stack: set[str]) -> tuple[int, list[str]]:
        if mod in depth_memo:
            return depth_memo[mod]
        if mod in stack:
            return (0, [mod])
        stack.add(mod)
        best_len = 0
        best_path: list[str] = []
        for imp in deps[mod]:
            d, p = longest_chain(imp, stack)
            if d + 1 > best_len:
                best_len = d + 1
                best_path = p
        stack.remove(mod)
        res = (best_len, best_path + [mod])
        depth_memo[mod] = res
        return res

    for mod in modules:
        longest_chain(mod, set())

    critical_depth = 0
    critical_path: list[str] = []
    for mod, (d, p) in depth_memo.items():
        if d > critical_depth:
            critical_depth = d
            critical_path = p

    # Transitive dependent count (rebuild blast radius) per module.
    blast_radius: dict[str, int] = {}
    for mod in modules:
        seen: set[str] = set()
        queue = list(rev_deps[mod])
        while queue:
            curr = queue.pop()
            if curr in seen:
                continue
            seen.add(curr)
            queue.extend(rev_deps[curr])
        blast_radius[mod] = len(seen)

    sizes = {mod: olean_size_bytes(pkg_dir, mod) for mod in modules}
    total_olean = sum(sizes.values())

    top_depth = sorted(
        ((d, mod) for mod, (d, _) in depth_memo.items()),
        key=lambda x: (-x[0], x[1]),
    )[:top]
    top_blast = sorted(
        ((count, mod) for mod, count in blast_radius.items()),
        key=lambda x: (-x[0], x[1]),
    )[:top]
    top_size = sorted(
        ((sz, mod) for mod, sz in sizes.items() if sz > 0),
        key=lambda x: (-x[0], x[1]),
    )[:top]

    return {
        "package": name,
        "moduleCount": len(modules),
        "criticalPathDepth": critical_depth,
        "criticalPath": critical_path,
        "totalOleanBytes": total_olean,
        "topByDepth": [{"module": m, "depth": d} for d, m in top_depth],
        "topByBlastRadius": [
            {"module": m, "transitiveDependents": c} for c, m in top_blast
        ],
        "topByOleanSize": [{"module": m, "bytes": s} for s, m in top_size],
    }


def profile_module(pkg_dir: Path, mod: str) -> dict[str, object]:
    rel = Path(*mod.split(".")).with_suffix(".lean")
    target = pkg_dir / rel
    if not target.is_file():
        raise FileNotFoundError(f"module source not found: {target}")
    start = time.monotonic()
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-Dprofiler=true",
            "-Dprofiler.threshold=100",
            str(rel),
        ],
        cwd=pkg_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed_ms = int((time.monotonic() - start) * 1000)
    phases: dict[str, float] = {}
    in_cumulative = False
    for line in (proc.stdout + "\n" + proc.stderr).splitlines():
        if line.strip().startswith("cumulative profiling times:"):
            in_cumulative = True
            continue
        if in_cumulative:
            m = PROFILER_LINE_RE.match(line)
            if m:
                label, val_str, unit = m.group(1), m.group(2), m.group(3)
                ms = float(val_str) * (1000.0 if unit == "s" else 1.0)
                phases[label] = round(ms, 2)
    return {
        "module": mod,
        "exitCode": proc.returncode,
        "elapsedMs": elapsed_ms,
        "phasesMs": phases,
    }


def format_mib(num_bytes: int) -> str:
    return f"{num_bytes / (1024 * 1024):.2f} MiB"


def format_kib(num_bytes: int) -> str:
    if num_bytes >= 1024 * 1024:
        return format_mib(num_bytes)
    return f"{num_bytes / 1024:.1f} KiB"


def print_text_report(
    reports: list[dict[str, object]], profiled: list[dict[str, object]]
) -> None:
    for rep in reports:
        print(
            f"=== {rep['package']} ({rep['moduleCount']} modules, "
            f"max import depth {rep['criticalPathDepth']}, "
            f"total .olean {format_mib(int(rep['totalOleanBytes']))}) ==="
        )
        chain: list[str] = rep["criticalPath"]  # type: ignore[assignment]
        print(f"longest import chain ({len(chain)} modules):")
        print("  " + " -> ".join(chain))
        print("top modules by transitive dependents (rebuild blast radius):")
        for item in rep["topByBlastRadius"][:10]:  # type: ignore[index]
            print(f"  {item['transitiveDependents']:4d}  {item['module']}")
        top_sizes = rep["topByOleanSize"]  # type: ignore[assignment]
        if top_sizes:
            print("top modules by .olean artifact size:")
            for item in top_sizes[:15]:
                print(f"  {format_kib(int(item['bytes'])):>10s}  {item['module']}")
        print()

    if profiled:
        print("=== live module profiles (`lean -Dprofiler=true`) ===")
        for entry in profiled:
            status = "ok" if entry["exitCode"] == 0 else f"exit {entry['exitCode']}"
            phases = entry["phasesMs"]
            tc = phases.get("type checking", 0.0)
            elab = phases.get("elaboration", 0.0)
            imp = phases.get("import", 0.0)
            print(
                f"  {entry['module']}: {entry['elapsedMs']} ms ({status}) "
                f"[import={imp:.0f}ms, elab={elab:.0f}ms, typecheck={tc:.0f}ms]"
            )


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Profile Lean module import depth, blast radius, .olean sizes, and live compile timings."
    )
    parser.add_argument(
        "--package",
        choices=("compiler", "formal", "all"),
        default="compiler",
        help="Which Lean package(s) to analyze (default: compiler).",
    )
    parser.add_argument(
        "--top",
        type=int,
        default=20,
        help="Number of entries to keep in ranked tables (default: 20).",
    )
    parser.add_argument(
        "--profile-module",
        action="append",
        default=[],
        help="Run `lake env lean -Dprofiler=true` on a specific module (repeatable).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON report to stdout.",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Write structured JSON report to a file.",
    )
    args = parser.parse_args(argv)

    root = repo_root()
    specs = package_specs(root, args.package)
    reports = [analyze_package(name, pkg_dir, prefixes, args.top) for name, pkg_dir, prefixes in specs]

    profiled: list[dict[str, object]] = []
    for mod in args.profile_module:
        pkg_dir = (
            root / "lean" / "formal"
            if mod.startswith("ZkcFormal")
            else root / "lean" / "compiler"
        )
        profiled.append(profile_module(pkg_dir, mod))

    payload = {"packages": reports, "profiledModules": profiled}
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        print_text_report(reports, profiled)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
