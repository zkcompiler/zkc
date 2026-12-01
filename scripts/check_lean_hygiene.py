#!/usr/bin/env python3
"""Check Lean library and test modules for stray diagnostic commands.

With Lake's artifact cache enabled, a module that logs an informational message
(such as `#print axioms`, `#check`, `#reduce`, or a library `#eval`) could
produce a cached `.olean` whose synthetic fetch trace omits that log on later
builds. This fast static check rejects bare diagnostic commands outside
`#guard_msgs` blocks across library and test trees so `--iofail` stays airtight.
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent

# Library roots: forbid #print, #check, #reduce, and #eval outside #guard_msgs.
LIBRARY_DIRS = [
    "lean/compiler/Zkc/Core",
    "lean/compiler/Zkc/Vocabulary",
    "lean/compiler/Zkc/Subject",
    "lean/compiler/Zkc/Kernel",
    "lean/compiler/Zkc/Frontend",
    "lean/formal/ZkcFormal",
]

# Test roots: forbid #print, #check, and #reduce outside #guard_msgs
# (silent `#eval` build-time assertion runners remain allowed).
TEST_DIRS = [
    "lean/compiler/Zkc/Tests/Core",
    "lean/compiler/Zkc/Tests/Vocabulary",
    "lean/formal/ZkcFormalTests",
]

LIBRARY_CMD = re.compile(r"^\s*(#print|#check|#reduce|#eval)\b")
TEST_CMD = re.compile(r"^\s*(#print|#check|#reduce)\b")
GUARD_MSGS = re.compile(r"(?<!\w)#guard_msgs\b")


def strip_comments_and_strings(text: str) -> list[tuple[int, str]]:
    """Return (1-based line_no, code_only_line) with comments and string contents blanked."""
    out: list[tuple[int, str]] = []
    block_depth = 0
    in_string = False
    escape = False
    line_no = 1
    buf: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch == "\n":
            out.append((line_no, "".join(buf)))
            buf.clear()
            line_no += 1
            escape = False
            i += 1
            continue
        if in_string:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == '"':
                in_string = False
                buf.append('"')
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
                i += 1
            continue
        if ch == "-" and nxt == "-":
            # Line comment: skip until newline.
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_string = True
            buf.append('"')
            i += 1
            continue
        buf.append(ch)
        i += 1
    out.append((line_no, "".join(buf)))
    return out


def check_file(path: Path, pattern: re.Pattern[str]) -> list[str]:
    findings: list[str] = []
    guard_pending = False
    for line_no, code in strip_comments_and_strings(path.read_text(encoding="utf-8")):
        stripped = code.strip()
        if not stripped:
            continue
        if GUARD_MSGS.search(stripped):
            # `#guard_msgs ... in <cmd>` on the same line consumes its target immediately.
            after_in = re.split(r"\bin\b", stripped, maxsplit=1)
            if len(after_in) == 2 and after_in[1].strip():
                guard_pending = False
            else:
                guard_pending = True
            continue
        if guard_pending:
            # Handle multi-line `#guard_msgs ... in` headers before the guarded command.
            if stripped == "in" or stripped.endswith(" in"):
                continue
            guard_pending = False
            continue
        match = pattern.match(code)
        if match:
            rel = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
            findings.append(f"{rel}:{line_no}: bare `{match.group(1)}` outside `#guard_msgs`")
    return findings


def main() -> int:
    findings: list[str] = []
    checked = 0
    for rel_dir in LIBRARY_DIRS:
        base = ROOT / rel_dir
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.lean")):
            checked += 1
            findings.extend(check_file(path, LIBRARY_CMD))
    for rel_dir in TEST_DIRS:
        base = ROOT / rel_dir
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.lean")):
            checked += 1
            findings.extend(check_file(path, TEST_CMD))
    if findings:
        for line in findings:
            print(line, file=sys.stderr)
        print(f"lean hygiene: {len(findings)} finding(s) across {checked} files", file=sys.stderr)
        return 1
    print(f"lean hygiene: {checked} files clean")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
