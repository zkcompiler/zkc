#!/usr/bin/env python3
"""Check that Lean library imports remain minimal under `lake shake`.

Runs `lake shake --force` over the compiler libraries (`Zkc.Core`,
`Zkc.Vocabulary`, `Zkc.Subject`, `Zkc.Frontend`) and the formal library
(`ZkcFormal`), expecting zero unexpected import edits. Both packages must be
built before running this check (`just build` / `just test-formal`).

In `lean/formal`, Mathlib imports `Aesop` as `public meta import Aesop`, which
causes Lean 4.36's `recordExtraModUseFromDecl` to emit non-meta
`Aesop.BuiltinRules` extra-use entries on `ZkcFormal/Written/FeeRules.lean` and
`ZkcFormal/Written/Views.lean`. `ZkcFormalTools/Audit.lean` explicitly forbids
importing `Aesop` directly in `ZkcFormal`, so those two exact suggestions are
filtered out while every other suggestion fails the check.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

KNOWN_FORMAL_FALSE_POSITIVES: dict[str, set[str]] = {
    "lean/formal/ZkcFormal/Written/FeeRules.lean": {
        "add #[public import Aesop.BuiltinRules]",
    },
    "lean/formal/ZkcFormal/Written/Views.lean": {
        "add #[import Aesop.BuiltinRules]",
    },
}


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


def run_shake(pkg_dir: Path, modules: list[str], allowed: dict[str, set[str]]) -> list[str]:
    proc = subprocess.run(
        ["lake", "shake", "--force", *modules],
        cwd=pkg_dir,
        capture_output=True,
        text=True,
    )
    combined = "\n".join(part for part in (proc.stdout, proc.stderr) if part.strip())
    if proc.returncode == 0:
        return []

    blocks, other_lines = parse_shake_blocks(combined)
    unexpected: list[str] = []
    for line in other_lines:
        unexpected.append(line)
    for rel_path, actions in blocks:
        exempt = allowed.get(rel_path, set())
        remaining = [act for act in actions if act not in exempt]
        if remaining:
            unexpected.append(f"{rel_path}:")
            for act in remaining:
                unexpected.append(f"  {act}")

    if not unexpected and not blocks:
        unexpected.append(f"lake shake failed in {pkg_dir} (exit {proc.returncode}) with no output")
    return unexpected


def main() -> int:
    failures: list[str] = []
    failures.extend(
        run_shake(
            ROOT / "lean/compiler",
            ["Zkc.Core", "Zkc.Vocabulary", "Zkc.Subject", "Zkc.Frontend"],
            {},
        )
    )
    failures.extend(
        run_shake(
            ROOT / "lean/formal",
            ["ZkcFormal"],
            KNOWN_FORMAL_FALSE_POSITIVES,
        )
    )

    if failures:
        print("shake check: unexpected import suggestions found:", file=sys.stderr)
        for line in failures:
            print(line, file=sys.stderr)
        return 1

    print(
        "shake check: compiler (Zkc.Core, Zkc.Vocabulary, Zkc.Subject, Zkc.Frontend) "
        "and formal (ZkcFormal) clean"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
