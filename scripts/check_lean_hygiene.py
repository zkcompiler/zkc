#!/usr/bin/env python3
"""Check every Lean source for stray diagnostic commands, for its length and for its names.

With Lake's artifact cache enabled, a module that logs an informational message
(such as `#print axioms`, `#check`, `#reduce`, `#synth`, `dbg_trace`,
`set_option trace.*`, or an `#eval`) could produce a cached `.olean` whose synthetic
fetch trace omits that log on later builds. This fast static check tokenizes every
Lean source file that git tracks or would track, so `--iofail` stays airtight and no
file is left out because no target selects it. Of the commands that begin with a number
sign only `#guard` and those that a source here declares may stand bare, so one that a
version of the toolchain or of a requirement brings is refused though no list has it.
That is seen in the first column and after `in`. At any other place such a word is read as
a term, so an indented command passes unless `LOGGING_CMDS` has it.

It also refuses a source file of more than `MAX_LINES` lines, and a public name that two sources
declare. The toolchain's check of the project (`lake check`) imports every module into one
environment, which holds a name once, and a build does so only where one module imports both. It
reads the names that a source writes: not those that Lean makes for a declaration or for a macro.

The limit of lines is for a source that a person writes. The modules that `just data` writes from
texts may be longer: the module of the data of a text, and those of its rules. Which these are the
recipe says, with the folders that it gives its commands, and the printer, with its table of the
modules of the rules. Every other rule holds of them.

Before it reads the sources it runs its own cases, so a rule that stopped refusing fails the check.
Among them are those of the reader of Lean that all the scripts share (`sources.py`).
"""

from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path
import re
import sys

from sources import (
    DATA_MODULE, Import, ROOT, Token, header, in_code, lean_sources, texts, tokenize,
    without_comments)

MAX_LINES = 1000

# The table of the modules of the rules of a text, which `just data` writes beside the data, and a
# row of it.
RULE_TABLE = ROOT / "quod/Quod/Cli/Rules/Modules.lean"
RULE_MODULE = re.compile(r"\{ +name := `(\w+)\n")
# The recipe that writes these modules, with its lines, and how it runs a command of Lean.
DATA_RECIPE = re.compile(r"^data:\n((?:[ \t].*\n)+)", re.MULTILINE)
RUN_COMMAND = ["python3", "scripts/run_main.py"]

# Commands that log when they are elaborated. Each is refused at every place, since one is a tactic
# too, unless `#guard_msgs` consumes what it logs. After `#exit` nothing of a source is compiled.
LOGGING_CMDS = frozenset({
    "#print", "#check", "#check_failure", "#reduce", "#eval", "#eval!", "#synth", "#where",
    "#exit",
})
# How a source declares a command with a number sign. What such a command logs a build says.
OWN_COMMAND = r'\b(?P<word>elab|syntax) "(?P<name>#\w+) "'

# Modifiers that may sit between `#guard_msgs ... in` and the guarded command.
GUARD_MODIFIERS = frozenset({"open", "set_option", "attribute", "local", "scoped", "universe"})

# The commands that declare a name, and the words that may stand before one.
DECLARING = frozenset({
    "abbrev", "class", "def", "inductive", "instance", "lemma", "opaque", "structure", "theorem"})
MODIFIERS = frozenset({
    "local", "meta", "noncomputable", "nonrec", "private", "protected", "public", "scoped"})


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


# Sources, with the code that is read in them, word by word. A literal is one word, and of an
# interpolated string what stands before its first term is one, and the rest is none.
READ: tuple[tuple[str, list[str]], ...] = (
    # Lean takes one character after `/-` before it looks for the end of the comment.
    ("/-/- a -/ b", ["b"]), ("/-/ a -/ b", ["b"]), ('/--/ " -/ b -- "', ["b"]),
    ("/--/- a -/ c -/ b", ["b"]), ("/- /-/ a -/ c -/ b", ["b"]), ("/-!-/ b", ["b"]), ("/-", []),
    ("a /- b", ["a"]), ('a -- "\nb', ["a", "b"]), ('"--" a "/-" b', ['"--"', "a", '"/-"', "b"]),
    (r'"\"" a "\\" b', [r'"\""', "a", r'"\\"', "b"]), ('"{" a', ['"{"', "a"]), ('"a', ['"a']),
    ('r"\\" a r#"b"c"# d', ['r"\\"', "a", 'r#"b"c"#', "d"]), ('ar"b" c', ["ar", '"b"', "c"]),
    ("'\"' a", ["'\"'", "a"]), (r"'\'' a", [r"'\''", "a"]), ("'ab' c", ["'", "ab'", "c"]),
    ("a' 'b' c'", ["a'", "'b'", "c'"]), ("a? b! d.1", ["a?", "b!", "d", ".", "1"]),
    ("a²b ²c", ["a²b", "²", "c"]),
    ("«a \"b» c", ['«a "b»', "c"]), ("`a.b.c ``d.«e f»", ["`a.b.c", "``d.«e f»"]),
    ("`(a) `[b]", ["`", "(", "a", ")", "`", "[", "b", "]"]),
    ("#a b #[c]", ["#a", "b", "#", "[", "c", "]"]),
    ('s!"a {b "c}"} d {e}" f', ['s!"a {', "b", '"c}"', "e", "f"]),
    ('m!"{ {a} }" b f!"\\{" c', ['m!"{', "{", "a", "}", "b", 'f!"\\{"', "c"]),
    ('s!"{s!"{a}"}" b', ['s!"{', 's!"{', "a", "b"]),
    ('throwError "{a}" b', ["throwError", '"{', "a", "b"]),
    ('throwErrorAt a "{b}" c', ["throwErrorAt", "a", '"{', "b", "c"]),
    ('trace[a.b] "{c}" d', ["trace", "[", "a", ".", "b", "]", '"{', "c", "d"]),
    ('a[b] "{" c', ["a", "[", "b", "]", '"{"', "c"]),
)
# A source with the places of its words: the line of each, and what stands before it in the line.
PLACED = ('a /- b\n -/ c\n  "d\ne" f\n\n#g', [(1, 0), (2, 4), (3, 2), (4, 3), (6, 0)])
# A source with its text without the comments. The last `b` alone is code.
PLAIN = ('a/- b -/c "/- b\n-/" -- b\nb', 'a c "/- b\0-/" \nb')
# The beginnings of sources, with the words before their imports, and with the imports.
HEADERS: tuple[tuple[str, list[str], list[Import]], ...] = (
    ("module\n\npublic import A.B\nmeta import C\npublic meta import D\nimport all E\n\n"
     "/-!\nimport F\n-/\n\nnamespace A\nimport G\n", ["module"],
     [Import("A.B", public=True), Import("C"), Import("D", public=True), Import("E", opened=True)]),
    ("-- module\nimport A import B.\nC", [], [Import("A"), Import("B.")]),
    ("module\n\nprelude\npublic import Init\n", ["module", "prelude"],
     [Import("Init", public=True)]),
    ("private import A\nmeta import B\nprivate def c := 0\n", [], [Import("A"), Import("B")]),
    ("", [], []),
)

# Sources, each with whether one of its commands is refused.
LOGS: tuple[tuple[str, bool], ...] = (
    ("#eval 1\n", True), ("-- #eval 1\n", False), ("#guard 1 == 1\n", False),
    ("#guard_msgs in\n#eval 1\n", False), ("#guard_msgs in\n#eval 1\n#eval 2\n", True),
    ("#guard_msgs (drop info) in open A in\n#print axioms b\n", False),
    ("#guard_msgs in set_option trace.a true in\n#check b\n", True),
    ("#guard_msgs\n#check b\n", True), ("#guard_msgs in\ndef a := 1\n#check b\n", True),
    ("#guard_msgs in\n#where\n#check b\n", True),
    ("def a := b\n  #eval a\n", True), ("def a :=\n  #s\n", False),
    ("#new a\n", True), ("open A in #new a\n", True), ("#guard_msgs in\n#new a\n", False),
    ('elab "#new " a:ident : command => b a\n#new a\n', False),
    ('def a := "#new "\n#new a\n', True), ('-- elab "#new " a\n#new a\n', True),
    ('/-- elab "#new " a -/\n#new a\n', True),
    ("set_option profiler true\n", True), ("set_option maxRecDepth 9 in\ndef a := 1\n", False),
    ("def a := dbg_trace \"b\"; 1\n", True), ("def a := b.dbg_trace\n", False),
    ("run_cmd\n  logInfo a\n", True), ("#guard_msgs in\nrun_cmd\n  logInfo a\n", False),
    ("run_cmd\n  pure ()\ndef a := logInfo b\n", False),
)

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


def reader_test() -> list[str]:
    """What the reader of Lean reads wrongly in its own cases."""
    failures = [
        f"self-test: the words of a source are read as {found}: {source!r}"
        for source, words in READ if (found := [token.text for token in tokenize(source)]) != words]
    source, places = PLACED
    if (found := [(token.line, token.col) for token in tokenize(source)]) != places:
        failures.append(f"self-test: the places of the words are read as {found}: {source!r}")
    source, plain = PLAIN
    if (found := without_comments(source)) != plain:
        failures.append(f"self-test: without its comments a source is {found!r}: {source!r}")
    if [word.end() for word in in_code(r"\b(?P<word>b)\b", source)] != [len(source)]:
        failures.append(f"self-test: more or less than the last `b` is read as code: {source!r}")
    return failures + [
        f"self-test: the header of a source is read as {found}: {source!r}"
        for source, words, imports in HEADERS if (found := header(source)) != (words, imports)]


def self_test() -> list[str]:
    """What the rules on commands and on names read wrongly in their own cases."""
    failures = [
        f"self-test: a source is {'taken' if refused else 'refused'}: {source!r}"
        for source, refused in LOGS
        if bool(check_tokens(tokenize(source), "", silent_in([source]))) != refused]
    failures += [
        f"self-test: the names of a source are read as {sorted(found)}: {source!r}"
        for source, names in NAMED if (found := public_names(tokenize(source)).keys()) != names]
    one, other = "public def main := 0\n", "namespace B\npublic def main := 0\nend B\n"
    if not declared_twice({"a": public_names(tokenize(one)), "b": public_names(tokenize(one))}):
        failures.append("self-test: a name that two sources declare is not refused")
    if declared_twice({"a": public_names(tokenize(one)), "b": public_names(tokenize(other))}):
        failures.append("self-test: a name below a namespace is refused")
    return failures


def silent_in(sources: Iterable[str]) -> set[str]:
    """The commands with a number sign that may stand bare: a test, and those that these sources
    declare."""
    return {"#guard", *(found["name"] for text in sources for found in in_code(OWN_COMMAND, text))}


def check_tokens(tokens: list[Token], rel_label: str, silent: set[str]) -> list[str]:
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

        # Close active `run_cmd`/`run_meta` block when a subsequent line starts at or left of its
        # column outside parenthesized expressions.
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

        # Check the `#` commands that may log. Such a word begins a command in the first column or
        # after `in`, and is a term at any other place, as `#s` is for the size of a set.
        if tok.kind == "CMD":
            begins = tok.col == 0 or prev is not None and prev.text == "in"
            if guard_state != "GUARDED_CMD" and (
                    tok.text in LOGGING_CMDS or begins and tok.text not in silent):
                findings.append(f"{rel_label}:{tok.line}: bare `{tok.text}` outside `#guard_msgs`")
            guard_state = None
            continue

        # Handle token right after `#guard_msgs ... in`
        is_guarded_start = False
        if guard_state == "GUARDED_CMD":
            if tok.kind == "IDENT" and tok.text in GUARD_MODIFIERS:
                # The guard is of the command after the `in` of the modifier. The modifier itself
                # is read by the rules below, so a guarded `set_option trace.*` is refused too.
                guard_state = "GUARDED_MOD_AWAIT_IN"
                guard_paren_depth = 0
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
                f"{rel_label}:{tok.line}: `{tok.text}` inside `{run_block_kind}` logs at compile "
                "time")
            continue

    return findings


def main() -> int:
    sources = {path.relative_to(ROOT): path.read_text(encoding="utf-8") for path in lean_sources()}
    if not sources:
        print("lean hygiene: no Lean source found", file=sys.stderr)
        return 1
    findings = reader_test() + self_test() + length_test()
    table = RULE_TABLE.read_text(encoding="utf-8")
    if not RULE_MODULE.search(table):
        findings.append(f"{RULE_TABLE.relative_to(ROOT)}: no row of the table of modules is read")
    written = written_modules((ROOT / "justfile").read_text(encoding="utf-8"), table, texts())
    silent = silent_in(sources.values())
    names: dict[str, dict[str, int]] = {}
    for path, text in sources.items():
        tokens = tokenize(text)
        findings += check_tokens(tokens, str(path), silent)
        findings += too_long(path, len(text.splitlines()), written)
        names[str(path)] = public_names(tokens)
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
