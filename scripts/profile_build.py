#!/usr/bin/env python3
"""Analyze Lean module import graphs, critical paths, blast radius, and artifact sizes.

Uses only the Python standard library. Discovers packages and modules dynamically from
`lakefile.toml` via `tomllib`, models Lean 4.36 / Lake 5.0.0 module-system visibility and
4-trace rebuild propagation (`transTrace`, `metaTransTrace`, `allTransTrace`, `legacyTransTrace`),
splits `.olean`/`.olean.private`/`.olean.server` artifact sizes, and optionally runs
`lake env lean -Dprofiler=true` on explicitly requested modules.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
import re
import subprocess
import sys
import time
import tomllib
from pathlib import Path

IMPORT_RE = re.compile(
    r"^\s*(?:(public|private)\s+)?(meta\s+)?import\s+(all\s+)?([A-Za-z0-9_.']+)\s*$"
)
PROFILER_LINE_RE = re.compile(
    r"^\s+([a-zA-Z0-9 ()_/-]+?)\s+([0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)(ms|s)\s*$"
)


@dataclass
class ImportEdge:
    target: str
    is_public: bool
    is_meta: bool
    is_all: bool


@dataclass
class ParsedHeader:
    is_module: bool
    imports: list[ImportEdge]


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def load_lakefile(pkg_dir: Path) -> dict[str, object]:
    lakefile = pkg_dir / "lakefile.toml"
    if not lakefile.is_file():
        return {}
    with lakefile.open("rb") as fh:
        return tomllib.load(fh)


def package_dirs(root: Path, selection: str) -> list[tuple[str, Path]]:
    specs: list[tuple[str, Path]] = []
    if selection in ("compiler", "all"):
        specs.append(("compiler", root / "lean" / "compiler"))
    if selection in ("formal", "all"):
        specs.append(("formal", root / "lean" / "formal"))
    return specs


def _add_module_if_file(modules: dict[str, Path], pkg_dir: Path, mod: str) -> None:
    rel = Path(*mod.split(".")).with_suffix(".lean")
    candidate = pkg_dir / rel
    if candidate.is_file():
        modules[mod] = candidate


def _add_glob(modules: dict[str, Path], pkg_dir: Path, glob: str) -> None:
    if glob.endswith(".+"):
        prefix = glob[:-2]
        sub_dir = pkg_dir / Path(*prefix.split("."))
        if sub_dir.is_dir():
            for path in sorted(sub_dir.rglob("*.lean")):
                rel = path.relative_to(pkg_dir).with_suffix("")
                modules[".".join(rel.parts)] = path
    elif glob.endswith(".*"):
        prefix = glob[:-2]
        _add_module_if_file(modules, pkg_dir, prefix)
        sub_dir = pkg_dir / Path(*prefix.split("."))
        if sub_dir.is_dir():
            for path in sorted(sub_dir.rglob("*.lean")):
                rel = path.relative_to(pkg_dir).with_suffix("")
                modules[".".join(rel.parts)] = path
    else:
        _add_module_if_file(modules, pkg_dir, glob)


def discover_modules(pkg_dir: Path) -> dict[str, Path]:
    """Discover all Lean modules declared by `[[lean_lib]]` and `[[lean_exe]]` in `lakefile.toml`."""
    data = load_lakefile(pkg_dir)
    modules: dict[str, Path] = {}
    for lib in data.get("lean_lib", []):
        if not isinstance(lib, dict):
            continue
        globs = lib.get("globs")
        roots = lib.get("roots", [])
        if isinstance(globs, list) and globs:
            for g in globs:
                if isinstance(g, str):
                    _add_glob(modules, pkg_dir, g)
        elif isinstance(roots, list):
            for r in roots:
                if isinstance(r, str):
                    _add_module_if_file(modules, pkg_dir, r)
                    _add_glob(modules, pkg_dir, f"{r}.+")
    for exe in data.get("lean_exe", []):
        if not isinstance(exe, dict):
            continue
        root_mod = exe.get("root")
        if isinstance(root_mod, str):
            _add_module_if_file(modules, pkg_dir, root_mod)
    return dict(sorted(modules.items()))


def strip_lean_comments(text: str) -> str:
    """Character-level Lean comment stripper handling nested `/- ... -/` and `-- ...` comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def parse_header(path: Path) -> ParsedHeader:
    """Strictly parse a Lean 4.36 module header (`module`, `prelude`, `import` directives)."""
    raw = path.read_text(encoding="utf-8")
    stripped_text = strip_lean_comments(raw)
    is_module = False
    seen_import = False
    merged: dict[str, ImportEdge] = {}

    for line in stripped_text.splitlines():
        s = line.strip()
        if not s:
            continue
        if not seen_import and s == "module":
            is_module = True
            continue
        if not seen_import and s == "prelude":
            continue
        m = IMPORT_RE.match(line)
        if m:
            seen_import = True
            vis, meta_kw, all_kw, target = m.group(1), m.group(2), m.group(3), m.group(4)
            is_meta = meta_kw is not None
            is_all = all_kw is not None
            if is_module:
                is_public = vis == "public"
            else:
                # Non-module files behave as legacy public imports.
                is_public = vis != "private"
            prev = merged.get(target)
            if prev is None:
                merged[target] = ImportEdge(
                    target=target, is_public=is_public, is_meta=is_meta, is_all=is_all
                )
            else:
                prev.is_public = prev.is_public or is_public
                prev.is_meta = prev.is_meta or is_meta
                prev.is_all = prev.is_all or is_all
            continue
        # First non-empty non-header line ends the Lean module header strictly.
        break

    return ParsedHeader(is_module=is_module, imports=list(merged.values()))


def olean_size_breakdown(pkg_dir: Path, mod: str) -> tuple[int, int, int]:
    """Return `(public_olean, private_olean, server_olean)` byte sizes for `mod`."""
    rel = Path(*mod.split("."))
    base = pkg_dir / ".lake" / "build" / "lib" / "lean" / rel
    sizes: list[int] = []
    for suffix in (".olean", ".olean.private", ".olean.server"):
        candidate = base.with_name(base.name + suffix)
        sizes.append(candidate.stat().st_size if candidate.is_file() else 0)
    return (sizes[0], sizes[1], sizes[2])


def _longest_chain_map(
    nodes: list[str], adj: dict[str, list[str]]
) -> dict[str, tuple[int, list[str]]]:
    memo: dict[str, tuple[int, list[str]]] = {}

    def dfs(mod: str, stack: set[str]) -> tuple[int, list[str]]:
        if mod in memo:
            return memo[mod]
        if mod in stack:
            return (0, [mod])
        stack.add(mod)
        best_len = 0
        best_path: list[str] = []
        for imp in adj[mod]:
            d, p = dfs(imp, stack)
            if d + 1 > best_len:
                best_len = d + 1
                best_path = p
        stack.remove(mod)
        res = (best_len, best_path + [mod])
        memo[mod] = res
        return res

    for mod in nodes:
        dfs(mod, set())
    return memo


def analyze_package(name: str, pkg_dir: Path, top: int) -> dict[str, object]:
    modules = discover_modules(pkg_dir)
    mod_list = list(modules.keys())
    local_set = set(mod_list)

    headers: dict[str, ParsedHeader] = {}
    all_deps: dict[str, list[str]] = {}
    pub_deps: dict[str, list[str]] = {}
    rev_all: dict[str, list[str]] = defaultdict(list)

    for mod, path in modules.items():
        hdr = parse_header(path)
        local_edges = [e for e in hdr.imports if e.target in local_set]
        headers[mod] = ParsedHeader(is_module=hdr.is_module, imports=local_edges)
        all_deps[mod] = [e.target for e in local_edges]
        pub_deps[mod] = [
            e.target for e in local_edges if (not hdr.is_module) or e.is_public
        ]
        for e in local_edges:
            rev_all[e.target].append(mod)

    # Full import critical path (all edges) and public-interface critical path.
    depth_memo = _longest_chain_map(mod_list, all_deps)
    pub_depth_memo = _longest_chain_map(mod_list, pub_deps)

    critical_depth, critical_path = 0, []
    for _, (d, p) in depth_memo.items():
        if d > critical_depth:
            critical_depth, critical_path = d, p

    pub_critical_depth, pub_critical_path = 0, []
    for _, (d, p) in pub_depth_memo.items():
        if d > pub_critical_depth:
            pub_critical_depth, pub_critical_path = d, p

    # Full-graph transitive dependents (backwards-compatible `transitiveDependents`).
    trans_dependents: dict[str, int] = {}
    for mod in mod_list:
        seen: set[str] = set()
        queue = list(rev_all[mod])
        while queue:
            curr = queue.pop()
            if curr in seen:
                continue
            seen.add(curr)
            queue.extend(rev_all[curr])
        trans_dependents[mod] = len(seen)

    # Lake 5.0.0 4-trace dependency model (Lake/Build/Module.lean:342-430):
    # Each module X contributes two trace atoms: (X, False) for public `.olean`,
    # (X, True) for private `.olean.private` / `.ir`.
    pub_trace: dict[str, set[tuple[str, bool]]] = {}
    meta_trace: dict[str, set[tuple[str, bool]]] = {}
    all_trace: dict[str, set[tuple[str, bool]]] = {}
    legacy_trace: dict[str, set[tuple[str, bool]]] = {}

    def get_legacy(m: str, stack: set[str]) -> set[tuple[str, bool]]:
        if m in legacy_trace:
            return legacy_trace[m]
        if m in stack:
            return set()
        stack.add(m)
        res: set[tuple[str, bool]] = {(m, False), (m, True)}
        for e in headers[m].imports:
            res |= get_legacy(e.target, stack)
        stack.remove(m)
        legacy_trace[m] = res
        return res

    def get_pub(m: str, stack: set[str]) -> set[tuple[str, bool]]:
        if m in pub_trace:
            return pub_trace[m]
        if m in stack:
            return set()
        if not headers[m].is_module:
            res = set(get_legacy(m, stack))
            pub_trace[m] = res
            return res
        stack.add(m)
        res: set[tuple[str, bool]] = {(m, False)}
        for e in headers[m].imports:
            if e.is_public:
                if e.is_meta:
                    res |= get_meta(e.target, stack)
                elif e.is_all:
                    res |= get_all(e.target, stack)
                else:
                    res |= get_pub(e.target, stack)
        stack.remove(m)
        pub_trace[m] = res
        return res

    def get_meta(m: str, stack: set[str]) -> set[tuple[str, bool]]:
        if m in meta_trace:
            return meta_trace[m]
        if m in stack:
            return set()
        stack.add(m)
        res: set[tuple[str, bool]] = {(m, False), (m, True)}
        for e in headers[m].imports:
            # Lake's metaTransTrace propagates meta/private closure across imports so
            # compile-time evaluation reflects private/IR dependencies.
            res |= get_meta(e.target, stack)
        stack.remove(m)
        meta_trace[m] = res
        return res

    def get_all(m: str, stack: set[str]) -> set[tuple[str, bool]]:
        if m in all_trace:
            return all_trace[m]
        if m in stack:
            return set()
        if not headers[m].is_module:
            res = set(get_legacy(m, stack))
            all_trace[m] = res
            return res
        stack.add(m)
        res: set[tuple[str, bool]] = {(m, False), (m, True)}
        for e in headers[m].imports:
            if e.is_meta:
                res |= get_meta(e.target, stack)
            elif e.is_all:
                res |= get_all(e.target, stack)
            else:
                res |= get_pub(e.target, stack)
        stack.remove(m)
        all_trace[m] = res
        return res

    for mod in mod_list:
        get_pub(mod, set())
        get_meta(mod, set())
        get_all(mod, set())
        get_legacy(mod, set())

    # Exact build input trace per module M (`recBuildLean`):
    # - `module` file: normal imports read `transTrace` (pub), `import all` reads `allTransTrace`,
    #   `meta import` reads `metaTransTrace`.
    # - non-module file: all imports read `legacyTransTrace`.
    pub_rebuild_dependents: dict[str, int] = {m: 0 for m in mod_list}
    priv_rebuild_dependents: dict[str, int] = {m: 0 for m in mod_list}
    pub_iface_dependents: dict[str, int] = {m: 0 for m in mod_list}

    for mod in mod_list:
        hdr = headers[mod]
        build_atoms: set[tuple[str, bool]] = set()
        if hdr.is_module:
            for e in hdr.imports:
                if e.is_meta:
                    build_atoms |= meta_trace[e.target]
                elif e.is_all:
                    build_atoms |= all_trace[e.target]
                else:
                    build_atoms |= pub_trace[e.target]
        else:
            for e in hdr.imports:
                build_atoms |= legacy_trace[e.target]

        seen_pub: set[str] = set()
        seen_priv: set[str] = set()
        for target, is_priv in build_atoms:
            if target == mod:
                continue
            if is_priv:
                seen_priv.add(target)
            else:
                seen_pub.add(target)
        for t in seen_pub:
            pub_rebuild_dependents[t] += 1
        for t in seen_priv:
            priv_rebuild_dependents[t] += 1

        for target, is_priv in pub_trace[mod]:
            if target != mod and not is_priv:
                pub_iface_dependents[target] += 1

    size_parts = {mod: olean_size_breakdown(pkg_dir, mod) for mod in mod_list}
    total_pub = sum(p[0] for p in size_parts.values())
    total_priv = sum(p[1] for p in size_parts.values())
    total_srv = sum(p[2] for p in size_parts.values())
    total_olean = total_pub + total_priv + total_srv

    top_depth = sorted(
        ((d, mod) for mod, (d, _) in depth_memo.items()),
        key=lambda x: (-x[0], x[1]),
    )[:top]
    top_pub_depth = sorted(
        ((d, mod) for mod, (d, _) in pub_depth_memo.items()),
        key=lambda x: (-x[0], x[1]),
    )[:top]
    top_blast = sorted(
        ((count, mod) for mod, count in trans_dependents.items()),
        key=lambda x: (-x[0], x[1]),
    )[:top]
    top_pub_blast = sorted(
        ((pub_rebuild_dependents[mod], priv_rebuild_dependents[mod], pub_iface_dependents[mod], mod)
         for mod in mod_list),
        key=lambda x: (-x[0], -x[1], x[3]),
    )[:top]
    top_size = sorted(
        ((p[0] + p[1] + p[2], p[0], p[1], p[2], mod)
         for mod, p in size_parts.items() if p[0] + p[1] + p[2] > 0),
        key=lambda x: (-x[0], x[4]),
    )[:top]
    top_pub_size = sorted(
        ((p[0], p[1], p[2], mod) for mod, p in size_parts.items() if p[0] > 0),
        key=lambda x: (-x[0], x[3]),
    )[:top]

    module_system_count = sum(1 for h in headers.values() if h.is_module)

    return {
        "package": name,
        "moduleCount": len(mod_list),
        "moduleSystemCount": module_system_count,
        "criticalPathDepth": critical_depth,
        "criticalPath": critical_path,
        "publicCriticalPathDepth": pub_critical_depth,
        "publicCriticalPath": pub_critical_path,
        "totalOleanBytes": total_olean,
        "totalPublicOleanBytes": total_pub,
        "totalPrivateOleanBytes": total_priv,
        "totalServerOleanBytes": total_srv,
        "topByDepth": [{"module": m, "depth": d} for d, m in top_depth],
        "topByPublicDepth": [{"module": m, "depth": d} for d, m in top_pub_depth],
        "topByBlastRadius": [
            {
                "module": m,
                "transitiveDependents": c,
                "rebuildBlastRadius": pub_rebuild_dependents[m],
                "privateBlastRadius": priv_rebuild_dependents[m],
                "publicTransitiveDependents": pub_iface_dependents[m],
            }
            for c, m in top_blast
        ],
        "topByPublicBlastRadius": [
            {
                "module": m,
                "rebuildBlastRadius": rb,
                "privateBlastRadius": prb,
                "publicTransitiveDependents": ptd,
                "transitiveDependents": trans_dependents[m],
            }
            for rb, prb, ptd, m in top_pub_blast
        ],
        "topByOleanSize": [
            {
                "module": m,
                "bytes": tot,
                "publicBytes": pub,
                "privateBytes": priv,
                "serverBytes": srv,
            }
            for tot, pub, priv, srv, m in top_size
        ],
        "topByPublicOleanSize": [
            {
                "module": m,
                "publicBytes": pub,
                "privateBytes": priv,
                "serverBytes": srv,
            }
            for pub, priv, srv, m in top_pub_size
        ],
    }


def _lean_option_flags(pkg_dir: Path) -> list[str]:
    data = load_lakefile(pkg_dir)
    opts = data.get("leanOptions", {})
    if not isinstance(opts, dict):
        return []
    flags: list[str] = []
    for k, v in opts.items():
        if isinstance(v, bool):
            val = "true" if v else "false"
        else:
            val = str(v)
        flags.append(f"-D{k}={val}")
    return flags


def profile_module(
    pkg_dir: Path, mod: str, threshold_ms: int = 1
) -> dict[str, object]:
    rel = Path(*mod.split(".")).with_suffix(".lean")
    target = pkg_dir / rel
    if not target.is_file():
        return {
            "module": mod,
            "exitCode": 1,
            "elapsedMs": 0,
            "phasesMs": {},
            "error": f"module source not found: {target}",
        }
    opt_flags = _lean_option_flags(pkg_dir)
    cmd = [
        "lake",
        "env",
        "lean",
        *opt_flags,
        "-Dprofiler=true",
        f"-Dprofiler.threshold={threshold_ms}",
        str(rel),
    ]
    start = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=pkg_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed_ms = int((time.monotonic() - start) * 1000)
    phases: dict[str, float] = {}
    in_cumulative = False
    combined = proc.stdout + "\n" + proc.stderr
    for line in combined.splitlines():
        stripped = line.strip()
        if stripped.startswith("cumulative profiling times:"):
            in_cumulative = True
            continue
        if in_cumulative:
            m = PROFILER_LINE_RE.match(line)
            if m:
                label, val_str, unit = m.group(1), m.group(2), m.group(3)
                ms = float(val_str) * (1000.0 if unit == "s" else 1.0)
                phases[label] = round(ms, 2)
            elif stripped:
                in_cumulative = False
    entry: dict[str, object] = {
        "module": mod,
        "exitCode": proc.returncode,
        "elapsedMs": elapsed_ms,
        "phasesMs": phases,
    }
    if proc.returncode != 0:
        err_lines = [l for l in combined.splitlines() if "error:" in l]
        entry["error"] = "\n".join(err_lines[:10]) if err_lines else combined.strip()[:500]
    return entry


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
            f"{rep['moduleSystemCount']} module-system, "
            f"max depth {rep['criticalPathDepth']} all / {rep['publicCriticalPathDepth']} public, "
            f".olean {format_mib(int(rep['totalOleanBytes']))} "
            f"[pub {format_mib(int(rep['totalPublicOleanBytes']))}, "
            f"priv {format_mib(int(rep['totalPrivateOleanBytes']))}, "
            f"srv {format_mib(int(rep['totalServerOleanBytes']))}]) ==="
        )
        chain: list[str] = rep["criticalPath"]  # type: ignore[assignment]
        print(f"longest import chain ({len(chain)} modules):")
        print("  " + " -> ".join(chain))
        pub_chain: list[str] = rep["publicCriticalPath"]  # type: ignore[assignment]
        if pub_chain != chain:
            print(f"longest public import chain ({len(pub_chain)} modules):")
            print("  " + " -> ".join(pub_chain))
        print("top modules by Lake 5 rebuild blast radius (pub-edit / priv-edit / all-deps):")
        for item in rep["topByPublicBlastRadius"][:10]:  # type: ignore[index]
            print(
                f"  {item['rebuildBlastRadius']:4d} pub / "
                f"{item['privateBlastRadius']:4d} priv / "
                f"{item['transitiveDependents']:4d} all  {item['module']}"
            )
        top_sizes = rep["topByOleanSize"]  # type: ignore[assignment]
        if top_sizes:
            print("top modules by .olean artifact size (total [pub + priv + srv]):")
            for item in top_sizes[:15]:
                print(
                    f"  {format_kib(int(item['bytes'])):>10s} "
                    f"[{format_kib(int(item['publicBytes'])):>9s} + "
                    f"{format_kib(int(item['privateBytes'])):>9s} + "
                    f"{format_kib(int(item['serverBytes'])):>8s}]  {item['module']}"
                )
        print()

    if profiled:
        print("=== live module profiles (`lean -Dprofiler=true`) ===")
        for entry in profiled:
            status = "ok" if entry["exitCode"] == 0 else f"exit {entry['exitCode']}"
            phases: dict[str, float] = entry["phasesMs"]  # type: ignore[assignment]
            tc = phases.get("type checking", 0.0)
            elab = phases.get("elaboration", 0.0)
            imp = phases.get("import", 0.0)
            comp = phases.get("compilation", phases.get("compile", 0.0))
            print(
                f"  {entry['module']}: {entry['elapsedMs']} ms ({status}) "
                f"[import={imp:.0f}ms, elab={elab:.0f}ms, typecheck={tc:.0f}ms, compile={comp:.0f}ms]"
            )
            if entry.get("error"):
                print(f"    error: {entry['error']}", file=sys.stderr)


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
        "--profiler-threshold",
        type=int,
        default=1,
        help="Lean `-Dprofiler.threshold` in milliseconds (default: 1).",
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
    specs = package_dirs(root, args.package)
    reports = [analyze_package(name, pkg_dir, args.top) for name, pkg_dir in specs]

    # Dynamically map every module across all known packages for `--profile-module` routing.
    all_pkg_modules: dict[str, Path] = {}
    for _, pkg_dir in package_dirs(root, "all"):
        for mod in discover_modules(pkg_dir):
            all_pkg_modules[mod] = pkg_dir

    profiled: list[dict[str, object]] = []
    has_error = False
    for mod in args.profile_module:
        pkg_dir = all_pkg_modules.get(mod)
        if pkg_dir is None:
            has_error = True
            msg = f"module not declared in any package lakefile.toml: {mod}"
            if args.json:
                print(f"error: {msg}", file=sys.stderr)
            profiled.append(
                {"module": mod, "exitCode": 1, "elapsedMs": 0, "phasesMs": {}, "error": msg}
            )
            continue
        entry = profile_module(pkg_dir, mod, threshold_ms=args.profiler_threshold)
        if entry["exitCode"] != 0:
            has_error = True
        profiled.append(entry)

    payload = {"packages": reports, "profiledModules": profiled}
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        print_text_report(reports, profiled)
    return 1 if has_error else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
