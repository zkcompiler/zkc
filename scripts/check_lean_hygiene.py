#!/usr/bin/env python3
"""Check every Lean source for stray diagnostic commands, for its length and for its names.

With Lake's artifact cache enabled, a module that logs an informational message
(such as `#print axioms`, `#check`, `#reduce`, `#synth`, `dbg_trace`,
`set_option trace.*`, or an `#eval`) could produce a cached `.olean` whose synthetic
fetch trace omits that log on later builds. This fast static check tokenizes every
Lean source file that git tracks or would track, so `--iofail` stays airtight and no
file is left out because no target selects it.

It also refuses a source file of more than `MAX_LINES` lines, and a public name that two sources
declare. The toolchain's check of the project (`lake check`) imports every module into one
environment, which holds a name once, and a build does so only where one module imports both. It
reads the names that a source writes: not those that Lean makes for a declaration or for a macro.

The limit of lines is for a source that a person writes. The modules that `just data` writes from
texts may be longer: the module of the data of a text, and those of its rules. Which these are the
recipe says, with the folders that it gives its commands, and the printer, with its table of the
modules of the rules. Every other rule holds of them.

Before it reads the sources it reads its own cases, so a rule on names or on lengths that stopped
refusing fails the check.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent

MAX_LINES = 1000

# What the file of a text of the language ends with, and the name of the module of its data, which
# `just data` writes beside it.
TEXT_SUFFIX = ".quod"
DATA_MODULE = "Datum.lean"
# The table of the modules of the rules of a text, which `just data` writes beside the data, and a
# row of it.
RULE_TABLE = ROOT / "quod/Quod/Cli/Rules/Modules.lean"
RULE_MODULE = re.compile(r"\{ +name := `(\w+)\n")
# The recipe that writes these modules, with its lines, and how it runs a command of Lean.
DATA_RECIPE = re.compile(r"^data:\n((?:[ \t].*\n)+)", re.MULTILINE)
RUN_COMMAND = ["python3", "scripts/run_main.py"]

# Commands that log when they are elaborated. Each is refused unless `#guard_msgs` consumes
# what it logs. After `#exit` nothing of a source is compiled.
LOGGING_CMDS = frozenset({
    "#print", "#check", "#check_failure", "#reduce", "#eval", "#eval!", "#synth", "#where",
    "#exit",
})

# The prefixes of an interpolated string, and the macros of the toolchain whose string
# argument is interpolated without a prefix. A string after any other word is plain: read as
# interpolated, a brace in it would open an expression that the source does not have, and the
# rest of the file would be read out of step.
INTERP_PREFIXES = frozenset({"s!", "m!", "f!"})
INTERP_MESSAGE_MACROS = frozenset({
    "throwError", "println!", "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!"})
# The macros with a class in brackets or a term between the word and the string.
INTERP_BRACKET_MACROS = frozenset({"trace", "trace_goal"})
INTERP_AT_MACROS = frozenset({"throwErrorAt"})

# Modifiers that may sit between `#guard_msgs ... in` and the guarded command.
GUARD_MODIFIERS = frozenset({"open", "set_option", "attribute", "local", "scoped", "universe"})

# Lean single-line character literal: `'c'`, `'\n'`, `'\''`, `'\x41'`, `'\u0041'`.
CHAR_LIT_RE = re.compile(
    r"'(?:\\(?:[ntr\"'\\]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^'\\\n])'"
)

# Raw string prefix after leading `r`: zero or more `#` followed immediately by `"`.
RAW_STR_PREFIX_RE = re.compile(r'(#*)"')

# The commands that declare a name, and the words that may stand before one.
DECLARING = frozenset({
    "abbrev", "class", "def", "inductive", "instance", "lemma", "opaque", "structure", "theorem"})
MODIFIERS = frozenset({
    "local", "meta", "noncomputable", "nonrec", "private", "protected", "public", "scoped"})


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


def _interpolated_after(tokens: list[Token]) -> bool:
    """Whether a string that follows these tokens is interpolated without a prefix."""
    if not tokens:
        return False
    last = tokens[-1]
    if last.kind == "IDENT" and last.text in INTERP_MESSAGE_MACROS:
        return True
    if last.kind == "IDENT" and len(tokens) >= 2 and tokens[-2].text in INTERP_AT_MACROS:
        return True
    if last.text == "]":
        for back in range(2, min(len(tokens), 12) + 1):
            if tokens[-back].text == "[":
                return back < len(tokens) and tokens[-back - 1].text in INTERP_BRACKET_MACROS
    return False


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

        # Nested block comment `/- ... -/` (includes `/--` and `/-!`). Lean takes one character
        # after `/-` before it looks for the end, so `/-/` and `/--/` open a comment and close none.
        if ch == "/" and nxt == "-":
            depth = 1
            advance(min(3, n - i))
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

        # Raw strings `r#*"..."#*`, interpolated strings `s!"..."`, or plain identifiers.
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
            if ident in INTERP_PREFIXES and i < n and text[i] == '"':
                advance(1)  # opening `"`
                scan_interp_string(start_line, start_col, emit_lit=True)
                continue
            tokens.append(Token("IDENT", ident, start_line, start_col))
            continue

        # Plain string literal `"..."` (or bare interpolated string after `throwError` and its like)
        if ch == '"':
            if _interpolated_after(tokens):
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


def tracked(suffix: str) -> list[Path]:
    """The files with this suffix that git tracks or would track: ignored files are no sources."""
    listing = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", f"*{suffix}"],
        cwd=ROOT, check=True, capture_output=True).stdout
    paths = [ROOT / name.decode() for name in listing.split(b"\0") if name]
    return sorted(path for path in paths if path.is_file())


def lean_sources() -> list[Path]:
    """The sources in Lean."""
    return tracked(".lean")


def texts() -> list[Path]:
    """The texts of the language, each by its path from the root."""
    return [path.relative_to(ROOT) for path in tracked(TEXT_SUFFIX)]


def written_modules(justfile: str, table: str, sources: Iterable[Path]) -> set[Path]:
    """The modules that `just data` writes: that of the data and those of the table, beside each of
    these texts that stands below a folder which the recipe gives a command. A recipe that is not
    read gives none."""
    recipe = DATA_RECIPE.search(justfile)
    commands = [line.split() for line in recipe[1].splitlines()] if recipe else []
    folders = [folder for words in commands if words[:2] == RUN_COMMAND for folder in words[3:]]
    names = [DATA_MODULE, *(f"{name}.lean" for name in RULE_MODULE.findall(table))]
    return {text.with_name(name) for text in sources
            if any(text.is_relative_to(folder) for folder in folders) for name in names}


def too_long(path: Path, lines: int, written: set[Path]) -> list[str]:
    """The finding on a source with more lines than a person's may have."""
    if lines <= MAX_LINES or path in written:
        return []
    return [f"{path}: {lines} lines; a source file has at most {MAX_LINES}"]


def _name_at(tokens: list[Token], at: int) -> list[str]:
    """The parts of the name that starts at a token; none where the next command does."""
    parts: list[str] = []
    while at < len(tokens) and tokens[at].kind == "IDENT" and tokens[at].col > 0:
        parts.append(tokens[at].text)
        if at + 1 == len(tokens) or tokens[at + 1].text != ".":
            break
        at += 2
    return parts


def public_names(tokens: list[Token]) -> dict[str, int]:
    """The names that a source declares for the modules that import it, each with its line. A
    command starts in the first column."""
    names: dict[str, int] = {}
    # What each open scope adds to a name, and whether it makes a declaration public.
    scopes: list[tuple[str, bool]] = []
    at = 0
    while at < len(tokens):
        if tokens[at].col > 0:
            at += 1
            continue
        # The attributes `@[...]` and the modifiers of the command.
        words: set[str] = set()
        depth = 0
        while at < len(tokens) and (depth or tokens[at].text in MODIFIERS | {"@", "["}):
            depth += {"[": 1, "]": -1}.get(tokens[at].text, 0)
            if not depth:
                words.add(tokens[at].text)
            at += 1
        if at == len(tokens):
            break
        command, line = tokens[at].text, tokens[at].line
        name = _name_at(tokens, at + 1)
        if command == "class" and name in (["abbrev"], ["inductive"]):
            name = _name_at(tokens, at + 2)
        if command in ("namespace", "section"):
            scopes += [(part if command == "namespace" else "", "public" in words)
                       for part in name or [""]]
        elif command == "mutual":
            scopes.append(("", False))
        elif command == "end":
            del scopes[max(len(scopes) - max(len(name), 1), 0):]
        elif command in DECLARING and name and "private" not in words and (
                "public" in words or any(public for _, public in scopes)):
            whole = name[1:] if name[0] == "_root_" else [
                *(part for part, _ in scopes if part), *name]
            names.setdefault(".".join(whole), line)
        at += 1
    return names


def declared_twice(names: dict[str, dict[str, int]]) -> list[str]:
    """The names that two sources declare, each with its places."""
    places: dict[str, list[str]] = {}
    for label, declared in names.items():
        for name, line in declared.items():
            places.setdefault(name, []).append(f"{label}:{line}")
    return [
        f"{' and '.join(found)}: two modules declare `{name}`, and the toolchain's check of the "
        "project imports all modules into one environment"
        for name, found in places.items() if len(found) > 1]


# Sources, with the names that a module which imports one sees.
NAMED: tuple[tuple[str, set[str]], ...] = (
    ("module\n\npublic meta def main (words : List String) : IO Unit := pure ()\n", {"main"}),
    ("def main := 0\n\nprivate def one := 1\n", set()),
    ("public def main := 0\n-- def two := 2\n/-\npublic def two := 2\n-/\n", {"main"}),
    ("namespace A.B\npublic def main := 0\nend A.B\npublic def main := 1\n",
     {"A.B.main", "main"}),
    ("namespace A\nnamespace B\nend B\npublic def _root_.main := 0\npublic def C.one := 0\n",
     {"main", "A.C.one"}),
    ("@[expose] public section\n\nnamespace A\n\n@[simp, grind =]\ntheorem one.{u} : x = x := rfl\n"
     "\nprivate def two := 2\n\nend A\n\nend\n\ndef three := 3\n", {"A.one"}),
    ("public section\nmutual\ninductive One\nclass inductive Two\nend\ninstance : One := x\n"
     "local instance three : One := x\nend\nstructure Four where\n  five : Nat\n",
     {"One", "Two", "three"}),
    ("public theorem one : a.end = 1 := rfl\npublic\n  def two := 0\n", {"one", "two"}),
)


# A recipe that writes the modules of the texts below two folders, before another recipe with a
# folder, and texts of which it writes the first two modules.
RECIPES = """data:
    python3 scripts/run_main.py One.Write one
    python3 scripts/run_main.py Two.Write two/first two/second
    python3 scripts/check_texts.py

other:
    python3 scripts/run_main.py Three.Write three
"""
# A table of the modules of the rules, with two rows.
TABLE = """def sheets : List Sheet :=
  [{  name := `Steps
      title := ("The steps of {·}") },
    { name := `Rules
      beside := [`Steps]
      title := ("The rules of {·}") }]
"""
TEXTS = tuple(Path(name) for name in (
    "one/some/one.quod", "two/second/two.quod", "two/three.quod", "three/four.quod",
    "scripts/five.quod"))
WRITTEN = {Path(folder) / f"{name}.lean" for folder in ("one/some", "two/second")
           for name in ("Datum", "Steps", "Rules")}
# Sources by their number of lines, each with whether it is refused.
LENGTHS = (
    ("one/some/Datum.lean", MAX_LINES + 1, False),
    ("one/some/Rules.lean", MAX_LINES + 1, False),
    ("one/some/Other.lean", MAX_LINES, False),
    ("one/some/Other.lean", MAX_LINES + 1, True),
    ("one/other/Datum.lean", MAX_LINES + 1, True),
    ("one/other/Rules.lean", MAX_LINES + 1, True),
    ("two/Datum.lean", MAX_LINES + 1, True),
    ("three/Datum.lean", MAX_LINES + 1, True),
)


def length_test() -> list[str]:
    """What the rule on lengths reads wrongly in its own cases."""
    failures = []
    if (found := written_modules(RECIPES, TABLE, TEXTS)) != WRITTEN:
        failures.append(f"self-test: `just data` is read as writing {sorted(map(str, found))}")
    if written_modules(RECIPES.replace("data:", "data other:"), TABLE, TEXTS):
        failures.append("self-test: a module is written by a recipe that is not there")
    return failures + [
        f"self-test: {path} with {lines} lines is {'taken' if refused else 'refused'}"
        for path, lines, refused in LENGTHS
        if bool(too_long(Path(path), lines, WRITTEN)) != refused]


def self_test() -> list[str]:
    """What the rule on names reads wrongly in its own cases."""
    failures = [
        f"self-test: the names of a source are read as {sorted(found)}: {source!r}"
        for source, names in NAMED if (found := public_names(tokenize(source)).keys()) != names]
    one, other = "public def main := 0\n", "namespace B\npublic def main := 0\nend B\n"
    if not declared_twice({"a": public_names(tokenize(one)), "b": public_names(tokenize(one))}):
        failures.append("self-test: a name that two sources declare is not refused")
    if declared_twice({"a": public_names(tokenize(one)), "b": public_names(tokenize(other))}):
        failures.append("self-test: a name below a namespace is refused")
    return failures


def check_tokens(tokens: list[Token], rel_label: str) -> list[str]:
    """Check tokenized Lean source text and return formatted findings."""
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

        # Check the `#` commands that log
        if tok.kind == "CMD":
            if tok.text in LOGGING_CMDS:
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


def check_file(path: Path, written: set[Path]) -> tuple[list[str], dict[str, int]]:
    """What is refused in one source, and the names that it declares."""
    rel = path.relative_to(ROOT)
    text = path.read_text(encoding="utf-8")
    tokens = tokenize(text)
    return (check_tokens(tokens, str(rel)) + too_long(rel, len(text.splitlines()), written),
            public_names(tokens))


def main() -> int:
    sources = lean_sources()
    if not sources:
        print("lean hygiene: no Lean source found", file=sys.stderr)
        return 1
    findings = self_test() + length_test()
    table = RULE_TABLE.read_text(encoding="utf-8")
    if not RULE_MODULE.search(table):
        findings.append(f"{RULE_TABLE.relative_to(ROOT)}: no row of the table of modules is read")
    written = written_modules((ROOT / "justfile").read_text(encoding="utf-8"), table, texts())
    names: dict[str, dict[str, int]] = {}
    for path in sources:
        refused, names[str(path.relative_to(ROOT))] = check_file(path, written)
        findings.extend(refused)
    findings.extend(declared_twice(names))
    if findings:
        for line in findings:
            print(line, file=sys.stderr)
        print(f"lean hygiene: {len(findings)} finding(s) across {len(sources)} files",
              file=sys.stderr)
        return 1
    print(f"lean hygiene: {len(sources)} files clean, "
          f"{sum(map(len, names.values()))} public names, each of one module")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
