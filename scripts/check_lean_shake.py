#!/usr/bin/env python3
"""Check that Lean library imports remain minimal under `lake shake`.

Discovers every `requiresModuleSystem = true` library root declared in
`lean/compiler/lakefile.toml` and `lean/formal/lakefile.toml` and runs
`lake shake --force` over them, expecting zero unexpected import edits,
zero stderr output, zero parse/crash errors, and zero stale exemptions.
Both packages (including `ZkcKernel`) must be built before running this check.

In `lean/formal`, Mathlib imports `Aesop` as `public meta import Aesop`, which
causes Lean 4.36's `recordExtraModUseFromDecl` to emit non-meta
`Aesop.BuiltinRules` extra-use entries on `ZkcFormal/Written/FeeRules.lean` and
`ZkcFormal/Written/Views.lean`. `ZkcFormalTools/Audit.lean` explicitly forbids
importing `Aesop` directly in `ZkcFormal`, so those two exact suggestions are
filtered out while every other suggestion (and any stale exemption) fails the check.
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent.parent

KNOWN_FORMAL_FALSE_POSITIVES: dict[str, set[str]] = {
    "lean/formal/ZkcFormal/Written/FeeRules.lean": {
        "add #[public import Aesop.BuiltinRules]",
    },
    "lean/formal/ZkcFormal/Written/Views.lean": {
        "add #[import Aesop.BuiltinRules]",
    },
}


def discover_module_system_roots(pkg_dir: Path) -> list[str]:
    """Read `requiresModuleSystem = true` library roots from `lakefile.toml`."""
    data = tomllib.loads((pkg_dir / "lakefile.toml").read_text(encoding="utf-8"))
    roots: list[str] = []
    for lib in data.get("lean_lib", []):
        if lib.get("requiresModuleSystem", False):
            lib_roots = lib.get("roots") or [lib["name"]]
            for root in lib_roots:
                if root not in roots:
                    roots.append(root)
    return roots


def parse_shake_blocks(output: str) -> tuple[list[tuple[str, list[str]]], list[str]]:
    blocks: list[tuple[str, list[str]]] = []
    other_lines: list[str] = []
    cur_file: str | None = None
    cur_lines: list[str] = []

    for raw in output.splitlines():
        line = raw.rstrip()
        if not line:
            continue
        if line.endswith(".lean:") and not line.startswith(" "):
            if cur_file is not None:
                blocks.append((cur_file, cur_lines))
            path = Path(line[:-1])
            cur_file = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else line[:-1]
            cur_lines = []
        elif cur_file is not None and line.startswith("  "):
            cur_lines.append(line.strip())
        else:
            other_lines.append(line)

    if cur_file is not None:
        blocks.append((cur_file, cur_lines))
    return blocks, other_lines


def evaluate_shake_result(
    pkg_dir: Path,
    returncode: int,
    stdout: str,
    stderr: str,
    allowed: dict[str, set[str]],
) -> list[str]:
    """Validate `lake shake` exit status, stdout/stderr separation, and exemption freshness."""
    failures: list[str] = []
    rel_pkg = str(pkg_dir.relative_to(ROOT)) if pkg_dir.is_relative_to(ROOT) else str(pkg_dir)

    if returncode not in (0, 1):
        failures.append(f"{rel_pkg}: lake shake crashed with exit code {returncode}")
        if stdout.strip():
            failures.extend(stdout.strip().splitlines())
        if stderr.strip():
            failures.extend(stderr.strip().splitlines())
        return failures

    if stderr.strip():
        failures.append(f"{rel_pkg}: unexpected stderr from lake shake (exit {returncode}):")
        failures.extend(f"  {line}" for line in stderr.strip().splitlines())
        if "object file" in stderr or ".olean" in stderr or "not found" in stderr:
            failures.append(
                "  Hint: build all module-system libraries first "
                "(e.g. `cd lean/compiler && lake build ZkcCore ZkcVocabulary ZkcSubject ZkcKernel ZkcFrontend`, "
                "`cd lean/formal && lake build ZkcFormal`)."
            )

    if returncode == 0:
        if stdout.strip():
            failures.append(
                f"{rel_pkg}: lake shake exited 0 with non-empty stdout (possible parseHeader error):"
            )
            failures.extend(f"  {line}" for line in stdout.strip().splitlines())
        for rel_path, expected in sorted(allowed.items()):
            for act in sorted(expected):
                failures.append(
                    f"stale exemption (no longer reported by lake shake): {rel_path}: {act}"
                )
        return failures

    # returncode == 1: parse stdout suggestion blocks strictly
    blocks, other_lines = parse_shake_blocks(stdout)
    for line in other_lines:
        failures.append(line)

    seen_exemptions: dict[str, set[str]] = {}
    for rel_path, actions in blocks:
        exempt = allowed.get(rel_path, set())
        remaining: list[str] = []
        for act in actions:
            if act in exempt:
                seen_exemptions.setdefault(rel_path, set()).add(act)
            else:
                remaining.append(act)
        if remaining:
            failures.append(f"{rel_path}:")
            for act in remaining:
                failures.append(f"  {act}")

    if not blocks and not other_lines and not failures:
        failures.append(f"{rel_pkg}: lake shake exited 1 with no output")

    for rel_path, expected in sorted(allowed.items()):
        seen = seen_exemptions.get(rel_path, set())
        for act in sorted(expected - seen):
            failures.append(
                f"stale exemption (no longer reported by lake shake): {rel_path}: {act}"
            )

    return failures


def run_shake(pkg_dir: Path, modules: list[str], allowed: dict[str, set[str]]) -> list[str]:
    if not modules:
        return [f"{pkg_dir}: no requiresModuleSystem libraries discovered in lakefile.toml"]
    proc = subprocess.run(
        ["lake", "shake", "--force", *modules],
        cwd=pkg_dir,
        capture_output=True,
        text=True,
    )
    return evaluate_shake_result(pkg_dir, proc.returncode, proc.stdout, proc.stderr, allowed)


def main() -> int:
    compiler_dir = ROOT / "lean/compiler"
    formal_dir = ROOT / "lean/formal"
    compiler_mods = discover_module_system_roots(compiler_dir)
    formal_mods = discover_module_system_roots(formal_dir)

    failures: list[str] = []
    failures.extend(run_shake(compiler_dir, compiler_mods, {}))
    failures.extend(run_shake(formal_dir, formal_mods, KNOWN_FORMAL_FALSE_POSITIVES))

    if failures:
        print("shake check: failure(s) detected:", file=sys.stderr)
        for line in failures:
            print(line, file=sys.stderr)
        return 1

    print(
        f"shake check: compiler ({', '.join(compiler_mods)}) "
        f"and formal ({', '.join(formal_mods)}) clean"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
