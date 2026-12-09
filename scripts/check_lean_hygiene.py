#!/usr/bin/env python3
"""Check Lean library, tool, and test modules for stray diagnostic commands.

With Lake's artifact cache enabled, a module that logs an informational message
(such as `#print axioms`, `#check`, `#reduce`, `dbg_trace`, `set_option trace.*`,
or a library `#eval`) could produce a cached `.olean` whose synthetic fetch trace
omits that log on later builds. This fast static check discovers the Lake packages
at the top level of the repository and their targets from each `lakefile.toml`, and
tokenizes every Lean source file so `--iofail` stays airtight.

It also refuses a source file of more than `MAX_LINES` lines.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parent.parent

# A Lake package is a directory at the top level that holds a `lakefile.toml`.
PACKAGES = sorted(lakefile.parent for lakefile in ROOT.glob("*/lakefile.toml"))

MAX_LINES = 1000

STRICT_CMDS = frozenset({"#print", "#check", "#reduce", "#eval"})
TEST_CMDS = frozenset({"#print", "#check", "#reduce"})

# Lean built-in message interpolation macros whose immediate string argument
# uses `{...}` interpolation without an explicit `m!` prefix.
INTERP_MESSAGE_MACROS = frozenset({"throwError", "logInfo", "logWarning", "logError"})

# Modifiers that may sit between `#guard_msgs ... in` and the guarded command.
GUARD_MODIFIERS = frozenset({"open", "set_option", "attribute", "local", "scoped", "universe"})

# Lean single-line character literal: `'c'`, `'\n'`, `'\''`, `'\x41'`, `'\u0041'`.
CHAR_LIT_RE = re.compile(
    r"'(?:\\(?:[ntr\"'\\]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^'\\\n])'"
)

# Raw string prefix after leading `r`: zero or more `#` followed immediately by `"`.
RAW_STR_PREFIX_RE = re.compile(r'(#*)"')


@dataclass(frozen=True)
class Token:
    kind: str  # "CMD", "IDENT", "LIT", "NAME_LIT", "PUNCT"
    text: str
    line: int
    col: int


def _is_ident_start(ch: str) -> bool:
    return ch == "_" or ch.isalpha()


def _is_ident_continue(ch: str) -> bool:
    return ch in "_'?!" or ch.isalnum()


def tokenize(text: str) -> list[Token]:
    """Tokenize Lean 4.36 source, accurately skipping comments, strings, chars, and guillemets."""
    tokens: list[Token] = []
    n = len(text)
    i = 0
    line = 1
    col = 0

    # Stack of active interpolated-string scopes. Each entry stores the current
    # `{...}` brace depth inside an active interpolation expression. When `}`
    # drops the top depth to 0, lexing resumes scanning the enclosing string.
    interp_brace_depths: list[int] = []

    def advance(k: int = 1) -> None:
        nonlocal i, line, col
        for _ in range(k):
            if text[i] == "\n":
                line += 1
                col = 0
            else:
                col += 1
            i += 1

    def scan_plain_string() -> None:
        """Scan from the opening `"` of a plain Lean string literal."""
        start_line, start_col = line, col
        advance(1)  # opening `"`
        while i < n:
            ch = text[i]
            if ch == "\\":
                advance(2 if i + 1 < n else 1)
                continue
            if ch == '"':
                advance(1)
                break
            advance(1)
        tokens.append(Token("LIT", '""', start_line, start_col))

    def scan_raw_string(hashes: int, start_line: int, start_col: int) -> None:
        """Scan a raw string `r#*"..."#*` starting right after the opening `"`."""
        closing_hashes = "#" * hashes
        while i < n:
            if text[i] == '"':
                if hashes == 0 or text[i + 1 : i + 1 + hashes] == closing_hashes:
                    advance(1 + hashes)
                    break
                # Advance by only 1 so `""#` re-checks the second `"` as the closing quote.
                advance(1)
                continue
            advance(1)
        tokens.append(Token("LIT", 'r""', start_line, start_col))

    def scan_interp_string(start_line: int, start_col: int, emit_lit: bool) -> None:
        """Scan an interpolated string body until closing `"` or interpolation `{`."""
        while i < n:
            ch = text[i]
            if ch == "\\":
                advance(2 if i + 1 < n else 1)
                continue
            if ch == '"':
                advance(1)
                if emit_lit:
                    tokens.append(Token("LIT", 's!""', start_line, start_col))
                return
            if ch == "{":
                advance(1)
                interp_brace_depths.append(1)
                if emit_lit:
                    tokens.append(Token("LIT", 's!""', start_line, start_col))
                return
            advance(1)
        if emit_lit:
            tokens.append(Token("LIT", 's!""', start_line, start_col))

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        # Whitespace
        if ch in " \t\r\n":
            advance(1)
            continue

        # Line comment `-- ...`
        if ch == "-" and nxt == "-":
            advance(2)
            while i < n and text[i] != "\n":
                advance(1)
            continue

        # Nested block comment `/- ... -/` (includes `/--` and `/-!`)
        if ch == "/" and nxt == "-":
            depth = 1
            advance(2)
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    advance(2)
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    advance(2)
                else:
                    advance(1)
            continue

        # Guillemet-escaped identifier `«...»`
        if ch == "«":
            start_line, start_col = line, col
            start_i = i
            advance(1)
            while i < n and text[i] != "»":
                advance(1)
            if i < n:
                advance(1)
            tokens.append(Token("IDENT", text[start_i:i], start_line, start_col))
            continue

        # `#command` token (e.g. `#print`, `#check`, `#reduce`, `#eval`, `#guard_msgs`)
        if ch == "#" and i + 1 < n and _is_ident_start(text[i + 1]):
            start_line, start_col = line, col
            start_i = i
            advance(2)
            while i < n and _is_ident_continue(text[i]):
                advance(1)
            tokens.append(Token("CMD", text[start_i:i], start_line, start_col))
            continue

        # Backtick Name literal `` `foo.bar `` or `` ``foo.bar `` (not syntax quotation `` `( ``)
        if ch == "`":
            ticks = 2 if nxt == "`" else 1
            after = i + ticks
            if after < n and (_is_ident_start(text[after]) or text[after] == "«"):
                start_line, start_col = line, col
                start_i = i
                advance(ticks)
                while i < n:
                    if text[i] == "«":
                        advance(1)
                        while i < n and text[i] != "»":
                            advance(1)
                        if i < n:
                            advance(1)
                    elif _is_ident_start(text[i]):
                        advance(1)
                        while i < n and _is_ident_continue(text[i]):
                            advance(1)
                    else:
                        break
                    if i < n and text[i] == "." and i + 1 < n and (
                        _is_ident_start(text[i + 1]) or text[i + 1] == "«"
                    ):
                        advance(1)
                    else:
                        break
                tokens.append(Token("NAME_LIT", text[start_i:i], start_line, start_col))
                continue
            tokens.append(Token("PUNCT", "`", line, col))
            advance(1)
            continue

        # Raw strings `r#*"..."#*`, interpolated strings `<ident>!"..."`, or plain identifiers.
        # Identifiers are consumed whole before char-literal matching so `x'` and `a'b` never
        # trigger `'...'` matching.
        if _is_ident_start(ch):
            start_line, start_col = line, col
            if ch == "r":
                raw_match = RAW_STR_PREFIX_RE.match(text, i + 1)
                if raw_match is not None:
                    hashes = len(raw_match.group(1))
                    advance(1 + hashes + 1)  # `r`, `#*`, `"`
                    scan_raw_string(hashes, start_line, start_col)
                    continue
            start_i = i
            advance(1)
            while i < n and _is_ident_continue(text[i]):
                advance(1)
            ident = text[start_i:i]
            if ident.endswith("!") and i < n and text[i] == '"':
                advance(1)  # opening `"`
                scan_interp_string(start_line, start_col, emit_lit=True)
                continue
            tokens.append(Token("IDENT", ident, start_line, start_col))
            continue

        # Plain string literal `"..."` (or bare interpolated string after `throwError`/`logInfo`/...)
        if ch == '"':
            if (
                tokens
                and tokens[-1].kind == "IDENT"
                and tokens[-1].text in INTERP_MESSAGE_MACROS
            ):
                start_line, start_col = line, col
                advance(1)
                scan_interp_string(start_line, start_col, emit_lit=True)
            else:
                scan_plain_string()
            continue

        # Single-line character literal `'...'` (only matches valid Lean char literals; `''` falls through)
        if ch == "'":
            char_match = CHAR_LIT_RE.match(text, i)
            if char_match is not None:
                start_line, start_col = line, col
                advance(char_match.end() - i)
                tokens.append(Token("LIT", "''", start_line, start_col))
                continue
            tokens.append(Token("PUNCT", "'", line, col))
            advance(1)
            continue

        # Track `{` and `}` when nested inside an interpolated string expression
        if ch == "{" and interp_brace_depths:
            interp_brace_depths[-1] += 1
            tokens.append(Token("PUNCT", "{", line, col))
            advance(1)
            continue
        if ch == "}" and interp_brace_depths:
            interp_brace_depths[-1] -= 1
            if interp_brace_depths[-1] == 0:
                interp_brace_depths.pop()
                advance(1)  # closing `}`
                scan_interp_string(line, col, emit_lit=False)
                continue
            tokens.append(Token("PUNCT", "}", line, col))
            advance(1)
            continue

        # Other punctuation / digits
        tokens.append(Token("PUNCT", ch, line, col))
        advance(1)

    return tokens


def is_test_module(mod: str) -> bool:
    """A test module is under a root whose name ends in `Tests` (`QuodTests.Datum.Bytes`)."""
    return mod.split(".")[0].removesuffix(".+").endswith("Tests")


def expand_glob(src_root: Path, glob: str) -> list[Path]:
    """Expand a Lake module glob (`Mod`, `Mod.+`, or `Mod.*`) into existing `.lean` paths."""
    found: list[Path] = []
    if glob.endswith(".*"):
        mod = glob[:-2]
        mod_file = src_root.joinpath(*mod.split(".")).with_suffix(".lean")
        mod_dir = src_root.joinpath(*mod.split("."))
        if mod_file.is_file():
            found.append(mod_file)
        if mod_dir.is_dir():
            found.extend(sorted(mod_dir.rglob("*.lean")))
    elif glob.endswith(".+"):
        mod = glob[:-2]
        mod_dir = src_root.joinpath(*mod.split("."))
        if mod_dir.is_dir():
            found.extend(sorted(mod_dir.rglob("*.lean")))
    else:
        mod_file = src_root.joinpath(*glob.split(".")).with_suffix(".lean")
        if mod_file.is_file():
            found.append(mod_file)
    return found


def discover_targets() -> list[tuple[Path, bool]]:
    """Discover `(path, is_test)` for every Lean source selected by `lakefile.toml`."""
    # Map path -> is_test (Strict takes precedence over Test if a file ever appeared in both).
    discovered: dict[Path, bool] = {}

    def record(path: Path, is_test: bool) -> None:
        resolved = path.resolve()
        if resolved in discovered:
            discovered[resolved] = discovered[resolved] and is_test
        else:
            discovered[resolved] = is_test

    for pkg_dir in PACKAGES:
        lakefile = pkg_dir / "lakefile.toml"
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        pkg_src_dir = data.get("srcDir", ".")

        for lib in data.get("lean_lib", []):
            src_root = pkg_dir / lib.get("srcDir", pkg_src_dir)
            roots = lib.get("roots") or [lib["name"]]
            globs = lib.get("globs") or roots
            is_test = all(is_test_module(r) for r in roots)
            for root in roots:
                for p in expand_glob(src_root, root):
                    record(p, is_test)
            for glob in globs:
                for p in expand_glob(src_root, glob):
                    record(p, is_test)

        for exe in data.get("lean_exe", []):
            src_root = pkg_dir / exe.get("srcDir", pkg_src_dir)
            root = exe.get("root") or exe["name"]
            is_test = is_test_module(root)
            for p in expand_glob(src_root, root):
                record(p, is_test)

    return sorted(discovered.items(), key=lambda item: str(item[0]))


def check_text(text: str, rel_label: str, *, is_test: bool) -> list[str]:
    """Check tokenized Lean source text and return formatted findings."""
    tokens = tokenize(text)
    forbidden_cmds = TEST_CMDS if is_test else STRICT_CMDS
    findings: list[str] = []

    # First-token column on each line (used to bound `run_cmd` / `run_meta` blocks).
    line_first_col: dict[int, int] = {}
    for tok in tokens:
        if tok.line not in line_first_col:
            line_first_col[tok.line] = tok.col

    # `#guard_msgs ... in` state machine:
    #   None                   -> not guarded
    #   "AWAIT_IN"             -> saw `#guard_msgs`, scanning options until `in`
    #   "GUARDED_CMD"          -> saw `in`, immediately next command is guarded
    #   "GUARDED_MOD_AWAIT_IN" -> saw a modifier (`open`, `set_option`, ...) after `#guard_msgs in`,
    #                             waiting for its `in` before the guarded command
    guard_state: str | None = None
    guard_paren_depth = 0

    # Active top-level `run_cmd` / `run_meta` block tracking.
    in_run_block = False
    run_block_kind = ""
    run_block_col = 0
    run_block_line = 0
    run_block_guarded = False
    run_paren_depth = 0

    n = len(tokens)
    for idx, tok in enumerate(tokens):
        prev = tokens[idx - 1] if idx > 0 else None

        # Close active `run_cmd`/`run_meta` block when a subsequent line starts at or left of its column
        # outside parenthesized expressions.
        if (
            in_run_block
            and tok.line > run_block_line
            and run_paren_depth == 0
            and tok.col == line_first_col[tok.line]
            and tok.col <= run_block_col
        ):
            in_run_block = False
            run_block_guarded = False

        if in_run_block:
            if tok.kind == "PUNCT":
                if tok.text in "([{":
                    run_paren_depth += 1
                elif tok.text in ")]}" and run_paren_depth > 0:
                    run_paren_depth -= 1

        # Track `#guard_msgs` state transitions
        if tok.kind == "CMD" and tok.text == "#guard_msgs":
            guard_state = "AWAIT_IN"
            guard_paren_depth = 0
            continue

        if guard_state == "AWAIT_IN":
            if tok.kind == "PUNCT":
                if tok.text in "([{":
                    guard_paren_depth += 1
                elif tok.text in ")]}" and guard_paren_depth > 0:
                    guard_paren_depth -= 1
            elif guard_paren_depth == 0 and tok.kind == "IDENT" and tok.text == "in":
                guard_state = "GUARDED_CMD"
            elif guard_paren_depth == 0 and tok.kind == "CMD":
                # Bare `#guard_msgs` without `in` followed by another `#...` command: drop guard.
                guard_state = None
            else:
                continue
            if guard_state is not None:
                continue

        if guard_state == "GUARDED_MOD_AWAIT_IN":
            if tok.kind == "PUNCT":
                if tok.text in "([{":
                    guard_paren_depth += 1
                elif tok.text in ")]}" and guard_paren_depth > 0:
                    guard_paren_depth -= 1
            elif guard_paren_depth == 0 and tok.kind == "IDENT" and tok.text == "in":
                guard_state = "GUARDED_CMD"
            elif guard_paren_depth == 0 and tok.kind == "CMD":
                guard_state = None
            if guard_state is not None:
                continue

        # Check diagnostic `#` commands (`#print`, `#check`, `#reduce`, and `#eval` in strict tier)
        if tok.kind == "CMD":
            if tok.text in forbidden_cmds:
                if guard_state == "GUARDED_CMD":
                    guard_state = None
                else:
                    findings.append(
                        f"{rel_label}:{tok.line}: bare `{tok.text}` outside `#guard_msgs`"
                    )
            else:
                guard_state = None
            continue

        # Handle token right after `#guard_msgs ... in`
        is_guarded_start = False
        if guard_state == "GUARDED_CMD":
            if tok.kind == "IDENT" and tok.text in GUARD_MODIFIERS:
                guard_state = "GUARDED_MOD_AWAIT_IN"
                guard_paren_depth = 0
                # Still inspect `set_option trace.*` / `profiler*` below even if guarded?
                # Wait: allow `#guard_msgs in set_option ... in` to proceed normally while
                # still flagging `set_option trace.*`/`profiler*` below if ever committed.
            elif tok.kind == "IDENT" and tok.text in ("run_cmd", "run_meta"):
                is_guarded_start = True
                guard_state = None
            else:
                guard_state = None

        # Start of `run_cmd` / `run_meta` block
        if (
            tok.kind == "IDENT"
            and tok.text in ("run_cmd", "run_meta")
            and not (prev and prev.kind == "PUNCT" and prev.text == ".")
        ):
            in_run_block = True
            run_block_kind = tok.text
            run_block_col = line_first_col[tok.line]
            run_block_line = tok.line
            run_block_guarded = is_guarded_start
            run_paren_depth = 0
            continue

        # Rule: `dbg_trace` anywhere in code
        if (
            tok.kind == "IDENT"
            and tok.text == "dbg_trace"
            and not (prev and prev.kind == "PUNCT" and prev.text == ".")
        ):
            findings.append(f"{rel_label}:{tok.line}: stray `dbg_trace`")
            continue

        # Rule: `set_option trace.*` or `set_option profiler*`
        if (
            tok.kind == "IDENT"
            and tok.text == "set_option"
            and not (prev and prev.kind == "PUNCT" and prev.text == ".")
            and idx + 1 < n
            and tokens[idx + 1].kind == "IDENT"
        ):
            opt_head = tokens[idx + 1].text
            if opt_head == "trace" or opt_head == "profiler":
                findings.append(
                    f"{rel_label}:{tok.line}: stray `set_option {opt_head}...`"
                )
            continue

        # Rule: `logInfo` / `logInfoAt` inside unguarded `run_cmd` / `run_meta` blocks
        if (
            in_run_block
            and not run_block_guarded
            and tok.kind == "IDENT"
            and tok.text in ("logInfo", "logInfoAt")
        ):
            findings.append(
                f"{rel_label}:{tok.line}: `{tok.text}` inside `{run_block_kind}` logs at compile time"
            )
            continue

    return findings


def check_file(path: Path, *, is_test: bool) -> list[str]:
    rel = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
    text = path.read_text(encoding="utf-8")
    findings = check_text(text, rel, is_test=is_test)
    lines = text.count("\n")
    if lines > MAX_LINES:
        findings.append(f"{rel}: {lines} lines; a source file has at most {MAX_LINES}")
    return findings


def main() -> int:
    targets = discover_targets()
    if not targets:
        print("lean hygiene: no Lean files discovered from lakefile.toml", file=sys.stderr)
        return 1
    findings: list[str] = []
    strict_count = 0
    test_count = 0
    for path, is_test in targets:
        if is_test:
            test_count += 1
        else:
            strict_count += 1
        findings.extend(check_file(path, is_test=is_test))
    if findings:
        for line in findings:
            print(line, file=sys.stderr)
        print(
            f"lean hygiene: {len(findings)} finding(s) across {len(targets)} files "
            f"({strict_count} strict, {test_count} test)",
            file=sys.stderr,
        )
        return 1
    print(f"lean hygiene: {len(targets)} files clean ({strict_count} strict, {test_count} test)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
