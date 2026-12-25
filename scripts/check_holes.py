#!/usr/bin/env python3
"""Check that `sorry` appears only at a marked hole, and that the holes are the listed ones.

A hole is a declaration whose body is still open. Its form in a source is exact:

    set_option warn.sorry false in
    /-- What the declaration is.

    HOLE(<name>): what is owed. -/
    def <declaration> ... := sorry

The option covers that declaration alone, the marker is in its documentation comment, and
the declaration starts in the first column. This check reads every Lean source that git
tracks or would track and refuses:

- a `sorry` outside a hole, and `sorryAx` or `admit` anywhere;
- the option `warn.sorry` set otherwise than `false in` before a marked declaration, and set
  in a Lake file;
- a hole with no `sorry` in it (a filled hole drops its option and its marker);
- a marker `HOLE(` outside the documentation comment of a hole;
- an `axiom`, and any option of the group `debug` (one of them turns the kernel's check
  off), set as an option or written as a name;
- a name between `«` and `»`: a word that this script refuses is not seen inside one, and no
  source of a library needs one;
- what the kernel does not check or what has no body: `opaque`, `partial`, `unsafe`,
  `implemented_by`, `extern`, `native_decide`, `+native`, `native := `,
  `addDeclWithoutChecking`, the tactics `bv_decide` and `bv_check`, which rest on compiled
  code, and the tactic `impossible`, which admits its goal;
- in a source of a library, code that runs when the module is compiled (a macro, an
  elaborator, a notation, an initializer, anything `meta`), outside the sources listed here:
  such code can add a declaration that the kernel never checked and can spell any word that
  this script refuses;
- a second declaration, or `#guard_msgs`, inside a hole;
- a hole that is a definition with its body exposed: inside an exposed section such a hole
  carries `@[no_expose]`, and nowhere `@[expose]`, so no proof computes with the open body;
- a difference between the holes of the sources and the rows of `docs/holes.md`;
- a missing axiom audit command for a library root, or a module that its audit does
  not import. The command only examines declarations from the listed roots that it sees;
- a hole whose declaration no audit names in a `#hole_statements` command, which reports a
  digest of what the hole states, and a name in such a command that is no hole of the sources.

It reads text and builds nothing, so it is a first check and not the proof: a source can
spell a refused word in a way that no reading of text sees. What says that the libraries and
their tests rest on the three axioms is the kernel: the test of what the libraries rest on,
for every declaration of the libraries, and the sandboxed check, which replays every default
target. Before it reads the tree it runs its own cases, so a rule that stopped refusing fails
the check.
"""

from __future__ import annotations

from pathlib import Path
import re
import subprocess
import sys

from check_layers import (
    AUDITS, SOURCE_FOLDERS, Import, check_audit_command, check_audits, read_imports,
)
from check_lean_hygiene import ROOT, Token, lean_sources, tokenize

LIST = ROOT / "docs" / "holes.md"
LIBRARIES = {(folder, product) for folder, (product, _) in SOURCE_FOLDERS.items()}

DECLARATIONS = frozenset({"def", "theorem", "lemma", "abbrev", "instance"})
PROOFS = frozenset({"theorem", "lemma"})
MODIFIERS = frozenset({"private", "protected", "public", "noncomputable", "meta"})
UNCHECKED = frozenset({
    "opaque", "partial", "unsafe", "implemented_by", "extern", "native_decide", "bv_decide",
    "bv_check",
})
# Code that runs when a module is compiled, and the sources of the libraries that hold some:
# the literal of a key, which is a numeral.
COMPILE_TIME = frozenset({
    "meta", "run_cmd", "run_meta", "run_elab", "elab", "elab_rules", "macro", "macro_rules",
    "syntax", "declare_syntax_cat", "initialize", "builtin_initialize", "notation", "infix",
    "infixl", "infixr", "prefix", "postfix", "binder_predicate", "register_option",
})
COMPILE_TIME_IN = frozenset({"quod/Quod/Datum/Key.lean"})
MARKER_RE = re.compile(r"HOLE\(([A-Za-z0-9.]*)\)")
ROW_RE = re.compile(r"^\| `([^`]+)` \| `([^`]+)` \| `([^`]+)` \|")

Hole = tuple[str, str, str]  # marker name, declaration, path


def _is(tok: Token, kind: str, text: str) -> bool:
    return tok.kind == kind and tok.text == text


def _impossible_at(tokens: list[Token], idx: int) -> bool:
    """Whether the word at `idx` is the tactic: `impossible`, its options, and then `by`. The
    word is also a name that a proof gives a hypothesis, which nothing follows by `by`."""
    idx += 1
    while idx < len(tokens):
        tok = tokens[idx]
        if tok.text in ("+", "-") and idx + 1 < len(tokens) and tokens[idx + 1].kind == "IDENT":
            idx += 2
        elif tok.text == "(":
            depth = 0
            while idx < len(tokens):
                depth += {"(": 1, ")": -1}.get(tokens[idx].text, 0)
                idx += 1
                if depth == 0:
                    break
        else:
            return tok.text == "by"
    return False


def _debug_option_at(tokens: list[Token], idx: int) -> bool:
    """Whether the tokens from `idx` spell an option of the group `debug`, whatever its name:
    one of them turns the kernel's check off, and no source of a library sets any."""
    return (
        idx + 2 < len(tokens)
        and _is(tokens[idx], "IDENT", "debug")
        and _is(tokens[idx + 1], "PUNCT", ".")
        and tokens[idx + 2].kind == "IDENT"
        and idx > 0
        and tokens[idx - 1].kind == "IDENT"
        and tokens[idx - 1].text == "set_option"
    )


def _option_at(tokens: list[Token], idx: int, head: str, tail: str) -> bool:
    """Whether the tokens from `idx` spell the option name `head.tail`."""
    return (
        idx + 2 < len(tokens)
        and _is(tokens[idx], "IDENT", head)
        and _is(tokens[idx + 1], "PUNCT", ".")
        and _is(tokens[idx + 2], "IDENT", tail)
    )


def check_text(text: str, label: str, library: bool = False) -> tuple[list[Hole], list[str]]:
    """The holes of one source and what is refused in it. `library` says that the source is a
    module of a library and not of its tests."""
    tokens = tokenize(text)
    lines = text.splitlines()
    holes: list[Hole] = []
    findings: list[str] = []
    allowed: set[int] = set()  # indices of `sorry` tokens inside a hole, or in the option name
    marker_lines: set[int] = set()
    n = len(tokens)
    # Whether each token is inside an exposed section. A section, a namespace and a mutual
    # block are each closed by an `end`; a section is exposed where `@[expose]` is before it.
    exposed: list[bool] = []
    scopes: list[bool] = []
    pending = False
    for idx, tok in enumerate(tokens):
        exposed.append(any(scopes))
        if tok.kind != "IDENT" or (idx > 0 and _is(tokens[idx - 1], "PUNCT", ".")):
            # A field named as a keyword is (`range.end`) opens and closes nothing.
            continue
        if tok.text == "expose" and idx >= 2 and _is(tokens[idx - 1], "PUNCT", "["):
            pending = True
        elif tok.text == "section":
            scopes.append(pending)
            pending = False
        elif tok.text in DECLARATIONS:
            # The attribute was on a declaration, and exposes no section after it.
            pending = False
        elif tok.text in ("namespace", "mutual"):
            scopes.append(False)
        elif tok.text == "end" and scopes:
            scopes.pop()

    for idx, tok in enumerate(tokens):
        if not (_is(tok, "IDENT", "set_option") and _option_at(tokens, idx + 1, "warn", "sorry")):
            continue
        allowed.add(idx + 3)
        where = f"{label}:{tok.line}"
        if not (
            idx + 5 < n
            and _is(tokens[idx + 4], "IDENT", "false")
            and _is(tokens[idx + 5], "IDENT", "in")
            and tok.col == 0
        ):
            findings.append(f"{where}: `warn.sorry` is set only as `false in`, before a hole")
            continue
        start = idx + 6
        cursor = start
        # Attributes `@[...]` and modifiers before the keyword.
        while cursor < n:
            if _is(tokens[cursor], "PUNCT", "@"):
                while cursor < n and not _is(tokens[cursor], "PUNCT", "]"):
                    cursor += 1
                cursor += 1
            elif tokens[cursor].kind == "IDENT" and tokens[cursor].text in MODIFIERS:
                cursor += 1
            else:
                break
        if not (
            cursor < n
            and tokens[cursor].kind == "IDENT"
            and tokens[cursor].text in DECLARATIONS
            and tokens[start].col == 0
        ):
            findings.append(f"{where}: `warn.sorry` is not followed by a declaration")
            continue
        keyword = cursor
        if (
            exposed[keyword]
            and tokens[keyword].text not in PROOFS
            and not any(_is(tokens[position], "IDENT", "no_expose") for position in range(start, keyword))
        ):
            findings.append(f"{where}: a hole that is a definition is `@[no_expose]` in an exposed section")
        if tokens[keyword].text not in PROOFS and any(
            _is(tokens[position], "IDENT", "expose") for position in range(start, keyword)
        ):
            findings.append(f"{where}: a hole that is a definition is not `@[expose]`")
        parts: list[str] = []
        cursor += 1
        while cursor < n and tokens[cursor].kind == "IDENT":
            parts.append(tokens[cursor].text)
            if cursor + 2 < n and _is(tokens[cursor + 1], "PUNCT", ".") and (
                tokens[cursor + 2].kind == "IDENT"
            ):
                cursor += 2
            else:
                break
        name = ".".join(parts)
        if not name:
            findings.append(f"{where}: a hole is a named declaration")
            continue
        # The declaration ends where the next command starts: the next token in the first
        # column on a later line.
        end = keyword + 1
        while end < n and not (tokens[end].col == 0 and tokens[end].line > tokens[keyword].line):
            end += 1
        inside = [
            position for position in range(start, end)
            if _is(tokens[position], "IDENT", "sorry")
            and not (position >= 2 and _option_at(tokens, position - 2, "warn", "sorry"))
        ]
        if not inside:
            findings.append(f"{where}: the hole `{name}` holds no `sorry`; drop its option and marker")
        if any(
            tokens[position].text == "#guard_msgs" or (
                tokens[position].kind == "IDENT"
                and tokens[position].text in DECLARATIONS | {"example"}
                and not _is(tokens[position - 1], "PUNCT", "."))
            for position in range(keyword + 1, end)
        ):
            findings.append(f"{where}: the hole `{name}` holds a second declaration or `#guard_msgs`")
        allowed.update(inside)
        # The documentation comment lies between the option and the declaration.
        comment = lines[tok.line : tokens[start].line - 1]
        markers = [
            (tok.line + 1 + offset, found.group(1))
            for offset, line in enumerate(comment)
            for found in MARKER_RE.finditer(line)
        ]
        if len(markers) != 1 or not markers[0][1]:
            findings.append(
                f"{where}: the hole `{name}` has exactly one marker `HOLE(<name>)` in its comment"
            )
            continue
        marker_lines.add(markers[0][0])
        holes.append((markers[0][1], name, label))

    for idx, tok in enumerate(tokens):
        where = f"{label}:{tok.line}"
        if tok.kind == "NAME_LIT" and any(
            word in tok.text for word in ("debug.", "skipKernelTC", "warn.sorry")
        ):
            findings.append(f"{where}: the option `{tok.text.lstrip('`')}`, written as a name")
        if tok.kind != "IDENT":
            continue
        after_dot = idx > 0 and _is(tokens[idx - 1], "PUNCT", ".")
        if (
            library and label not in COMPILE_TIME_IN and tok.text in COMPILE_TIME
            and not after_dot
        ):
            findings.append(
                f"{where}: `{tok.text}`: code that runs when the module is compiled, in a library")
        if tok.text == "sorry" and idx not in allowed:
            findings.append(f"{where}: `sorry` outside a marked hole")
        elif tok.text in ("sorryAx", "admit"):
            findings.append(f"{where}: `{tok.text}`")
        elif tok.text == "axiom" and not after_dot:
            findings.append(f"{where}: an `axiom`")
        elif tok.text in UNCHECKED and not after_dot:
            findings.append(f"{where}: `{tok.text}`")
        elif tok.text.startswith("«"):
            findings.append(f"{where}: a name between `«` and `»`, which no rule here reads")
        elif tok.text == "impossible" and not after_dot and _impossible_at(tokens, idx):
            findings.append(f"{where}: the tactic `impossible`")
        elif tok.text == "addDeclWithoutChecking":
            findings.append(f"{where}: `addDeclWithoutChecking`")
        elif tok.text == "native" and idx > 0 and _is(tokens[idx - 1], "PUNCT", "+"):
            findings.append(f"{where}: `+native`")
        elif tok.text == "native" and not after_dot and "".join(
            later.text for later in tokens[idx + 1 : idx + 3]
        ).startswith(":="):
            findings.append(f"{where}: `native := `")
        elif _debug_option_at(tokens, idx):
            findings.append(f"{where}: the option `debug.{tokens[idx + 2].text}`")

    for number, line in enumerate(lines, start=1):
        if "HOLE(" in line and number not in marker_lines:
            findings.append(f"{label}:{number}: a marker `HOLE(` outside the comment of a hole")

    return holes, findings


def lake_files() -> list[Path]:
    listing = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
         "*lakefile.toml", "*lakefile.lean"],
        cwd=ROOT, check=True, capture_output=True).stdout
    paths = [ROOT / name.decode() for name in listing.split(b"\0") if name]
    return sorted(path for path in paths if path.is_file())


def reported(tokens: list[Token]) -> set[str]:
    """The names that the `#hole_statements` commands of an audit are given."""
    names: set[str] = set()
    idx = 0
    while idx < len(tokens):
        if not _is(tokens[idx], "CMD", "#hole_statements"):
            idx += 1
            continue
        idx += 1
        while idx < len(tokens) and tokens[idx].kind == "IDENT":
            parts = [tokens[idx].text]
            idx += 1
            while (idx + 1 < len(tokens) and _is(tokens[idx], "PUNCT", ".")
                   and tokens[idx + 1].kind == "IDENT"):
                parts.append(tokens[idx + 1].text)
                idx += 2
            names.add(".".join(parts))
    return names


def check_reported(holes: list[Hole], names: set[str]) -> list[str]:
    """Each hole is reported by an audit under a name that ends with its declaration, and an
    audit reports nothing else."""
    findings = []
    matched: set[str] = set()
    for marker, declaration, source in holes:
        found = {name for name in names
                 if name == declaration or name.endswith("." + declaration)}
        if not found:
            findings.append(f"no audit reports the statement of the hole `{marker}` "
                            f"(`#hole_statements` with `{declaration}` of {source})")
        matched |= found
    for name in sorted(names - matched):
        findings.append(
            f"an audit reports the statement of `{name}`, which is no hole of the sources")
    return findings


def listed() -> tuple[list[Hole], list[str]]:
    """The rows of the list of holes."""
    if not LIST.is_file():
        return [], [f"{LIST.relative_to(ROOT)}: the list of holes is missing"]
    rows = [
        (found.group(1), found.group(2), found.group(3))
        for line in LIST.read_text(encoding="utf-8").splitlines()
        if (found := ROW_RE.match(line))
    ]
    return rows, []


HOLE_CASE = """set_option warn.sorry false in
/-- What it is.

HOLE(part.name): the body. -/
@[no_expose] def Thing.value (n : Nat) :
    Nat :=
  sorry

def other : Nat := 1
"""

# Each case: a source, the holes it has, and a word of each finding it must give.
CASES: list[tuple[str, list[Hole], list[str]]] = [
    (HOLE_CASE, [("part.name", "Thing.value", "case")], []),
    ("def bare : Nat := sorry\n", [], ["outside a marked hole"]),
    ("theorem t : True := by\n  sorry\n", [], ["outside a marked hole"]),
    ("set_option warn.sorry false\n\ndef bare : Nat := sorry\n", [],
     ["only as `false in`", "outside a marked hole"]),
    ("set_option warn.sorry false in\n/-- No marker. -/\ndef bare : Nat := sorry\n", [],
     ["exactly one marker"]),
    ("set_option warn.sorry false in\n/-- Filled.\n\nHOLE(a.b): done. -/\ndef full : Nat := 1\n",
     [("a.b", "full", "case")], ["holds no `sorry`"]),
    (HOLE_CASE + "\ndef second : Nat := sorry\n", [("part.name", "Thing.value", "case")],
     ["outside a marked hole"]),
    ("/-! HOLE(a.b): owed. -/\n\ndef fine : Nat := 1\n", [], ["outside the comment of a hole"]),
    ("axiom choice : False\n", [], ["an `axiom`"]),
    ("theorem t : True := by\n  admit\n", [], ["`admit`"]),
    ("def t : Nat := sorryAx Nat\n", [], ["`sorryAx`"]),
    ("set_option debug.skipKernelTC true in\ndef t : Nat := 1\n", [], ["debug.skipKernelTC"]),
    ("set_option debug.«skipKernelTC» true in\ndef t : Nat := 1\n", [],
     ["the option `debug.", "between `«` and `»`"]),
    ("set_option debug.byAsSorry true in\ndef t : Nat := 1\n", [], ["debug.byAsSorry"]),
    ("def t : Nat := «sorryAx» Nat\n", [], ["between `«` and `»`"]),
    ("theorem t : (2 : Nat) ^ 10 = 1024 := by decide +native\n", [], ["`+native`"]),
    ("def t : Nat := 1\nrun_meta Lean.addDeclWithoutChecking d\n", [],
     ["`addDeclWithoutChecking`"]),
    ("-- sorry in a comment\ndef text : String := \"sorry\"\n", [], []),
    ("theorem t : (2 : Nat) ^ 10 = 1024 := by decide (config := { native := true })\n", [],
     ["`native := `"]),
    ("run_meta withOptions (fun o => o.setBool `debug.skipKernelTC true) <| pure ()\n", [],
     ["the option `debug.skipKernelTC`, written as a name"]),
    # A plain string with a brace after a word that takes no interpolated string: what
    # follows it is read in step.
    ("def note : CoreM Unit := logInfo \"{\"\ntheorem fast : 2 ^ 10 = 1024 := by native_decide\n"
     "def tail : String := \"x\"\n", [], ["`native_decide`"]),
    ("def note : CoreM Unit := throwError \"{1} and {\"{\"}\"\ndef bare : Nat := sorry\n", [],
     ["outside a marked hole"]),
    ("def note : CoreM Unit := do trace[Meta.debug] \"{1}\"\ndef bare : Nat := sorry\n", [],
     ["outside a marked hole"]),
    (HOLE_CASE.replace("  sorry\n", "  sorry\n  #guard_msgs in\n  theorem smuggled : 1 = 2 := sorry\n"),
     [("part.name", "Thing.value", "case")], ["holds a second declaration or `#guard_msgs`"]),
    ("opaque Thing.value : Nat -> Nat\n", [], ["`opaque`"]),
    ("partial def spin (n : Nat) : Nat := spin n\n", [], ["`partial`"]),
    ("unsafe def cast (n : Nat) : Nat := n\n", [], ["`unsafe`"]),
    ("@[implemented_by id] def g : Nat -> Nat := id\n", [], ["`implemented_by`"]),
    ("@[extern \"c_g\"] def g : Nat -> Nat := id\n", [], ["`extern`"]),
    ("theorem t : (2 : Nat) ^ 10 = 1024 := by native_decide\n", [], ["`native_decide`"]),
    ("theorem t (x : BitVec 8) : x &&& x = x := by bv_decide\n", [], ["`bv_decide`"]),
    ("theorem t (x : BitVec 8) : x &&& x = x := by\n  bv_check \"t.lrat\"\n", [], ["`bv_check`"]),
    ("theorem t (n : Nat) (h : n < 0) : False := by\n  impossible by omega\n", [],
     ["the tactic `impossible`"]),
    ("theorem t (n : Nat) (h : n < 0) : False := by impossible +safe (depth := 2) by omega\n",
     [], ["the tactic `impossible`"]),
    ("theorem t (n : Nat) (impossible : n < 0) : False :=\n  absurd impossible (by omega)\n", [], []),
    ("def t : Empty → Nat := fun impossible => nomatch impossible\n", [], []),
    ("@[expose] public section\n\n" + HOLE_CASE, [("part.name", "Thing.value", "case")], []),
    ("@[expose] public section\n\n" + HOLE_CASE.replace("@[no_expose] ", ""),
     [("part.name", "Thing.value", "case")], ["`@[no_expose]` in an exposed section"]),
    ("@[expose] public section\n\ndef a : Nat := 1\n\nend\n\npublic section\n\n"
     + HOLE_CASE.replace("@[no_expose] ", ""), [("part.name", "Thing.value", "case")], []),
    ("@[expose] public section\n\nnamespace A\n\nmutual\n\ndef a : Nat := 1\n\nend\n\n"
     + HOLE_CASE.replace("@[no_expose] ", ""),
     [("part.name", "Thing.value", "case")], ["`@[no_expose]` in an exposed section"]),
    ("@[expose] public section\n\n" + HOLE_CASE.replace("@[no_expose] def", "theorem"),
     [("part.name", "Thing.value", "case")], []),
    (HOLE_CASE.replace("@[no_expose] ", ""), [("part.name", "Thing.value", "case")], []),
    ("@[expose] def a : Nat := 1\n\npublic section\n\n" + HOLE_CASE.replace("@[no_expose] ", ""),
     [("part.name", "Thing.value", "case")], []),
    (HOLE_CASE.replace("@[no_expose] ", "@[expose] "),
     [("part.name", "Thing.value", "case")], ["a hole that is a definition is not `@[expose]`"]),
    ("@[expose] public section\n\ndef a (r : Range) : Nat := r.end\n\n"
     + HOLE_CASE.replace("@[no_expose] ", ""),
     [("part.name", "Thing.value", "case")], ["`@[no_expose]` in an exposed section"]),
]


# Each case of a library's source: a source, its label, and a word of each finding.
LIBRARY_CASES: list[tuple[str, str, list[str]]] = [
    ("macro \"fast\" : tactic => `(tactic| decide)\n", "quod/Quod/Datum/Def.lean",
     ["code that runs when the module is compiled"]),
    ("elab \"fast\" : tactic => pure ()\n", "demonstrandum/Demonstrandum/Game.lean",
     ["code that runs when the module is compiled"]),
    ("public meta import Lean.Elab.Command\nrun_meta pure ()\n", "quod/Quod/Datum/Def.lean",
     ["`meta`", "`run_meta`"]),
    ("notation \"⟪\" x \"⟫\" => id x\n", "quod/Quod/Datum/Def.lean",
     ["code that runs when the module is compiled"]),
    ("syntax \"key% \" str : term\n", "quod/Quod/Datum/Key.lean", []),
    ("def find (text : String) : Bool := text.prefix.isEmpty\n", "quod/Quod/Datum/Def.lean", []),
]


def self_test() -> list[str]:
    failures: list[str] = []
    audited = {root for roots in AUDITS.values() for root in roots}
    if audited != {root for _, root in LIBRARIES}:
        failures.append("every product library must have an axiom audit")
    for number, (source, label, words) in enumerate(LIBRARY_CASES, start=1):
        _, findings = check_text(source, label, library=True)
        if len(findings) != len(words) or any(
            word not in finding for word, finding in zip(words, findings)
        ):
            failures.append(f"own case of a library {number}: findings {findings}, expected {words}")
        if words and check_text(source, "quod/QuodTests/Case.lean")[1]:
            failures.append(f"own case of a library {number}: refused in a test")
    given = reported(tokenize(
        "#hole_statements A.B.first\n  second\n\n/-- info: third -/\n#guard_msgs in\n"
        "#rests_on_holes Fourth\n-- #hole_statements fifth\n"))
    if given != {"A.B.first", "second"}:
        failures.append(f"own case of the reported statements: {sorted(given)}")
    case = [("part.name", "B.first", "case"), ("other.name", "second", "case")]
    if check_reported(case, given):
        failures.append("own case of the reported statements: both holes are reported")
    if len(check_reported(case, {"A.B.first"})) != 1:
        failures.append("own case of the reported statements: a hole that no audit reports")
    if len(check_reported(case[:1], given)) != 1:
        failures.append("own case of the reported statements: a report of no hole")
    if len(check_reported([("part.name", "first", "case")], {"A.B.unfirst"})) != 2:
        failures.append("own case of the reported statements: a name that only ends alike")
    for number, (source, holes, words) in enumerate(CASES, start=1):
        found, findings = check_text(source, "case")
        if found != holes:
            failures.append(f"own case {number}: holes {found}, expected {holes}")
        if len(findings) != len(words) or any(
            word not in finding for word, finding in zip(words, findings)
        ):
            failures.append(f"own case {number}: findings {findings}, expected {words}")
    return failures


def main() -> int:
    failures = self_test()
    if failures:
        for line in failures:
            print(line, file=sys.stderr)
        return 1

    holes: list[Hole] = []
    findings: list[str] = []
    modules: dict[str, list[Import]] = {}
    statements: set[str] = set()
    for path in lean_sources():
        rel = path.relative_to(ROOT)
        library = rel.parts[:2] in LIBRARIES
        source = path.read_text(encoding="utf-8")
        module = ".".join(rel.with_suffix("").parts[1:])
        if module in AUDITS:
            tokens = tokenize(source)
            modules[module] = read_imports(tokens)
            findings.extend(check_audit_command(module, tokens))
            statements |= reported(tokens)
        elif library:
            modules[module] = []
        found, refused = check_text(source, str(rel), library)
        holes.extend(found)
        findings.extend(refused)
    for path in lake_files():
        text = path.read_text(encoding="utf-8")
        for option in ("warn.sorry", "skipKernelTC", "debug."):
            if option in text:
                findings.append(f"{path.relative_to(ROOT)}: a Lake file sets `{option}`")

    names = [name for name, _, _ in holes]
    for name in sorted({name for name in names if names.count(name) > 1}):
        findings.append(f"the marker `HOLE({name})` is on more than one declaration")

    rows, missing = listed()
    findings.extend(missing)
    list_label = str(LIST.relative_to(ROOT))
    for hole in sorted(set(holes) - set(rows)):
        findings.append(f"{list_label}: no row for the hole `{hole[0]}` (`{hole[1]}` in {hole[2]})")
    for row in sorted(set(rows) - set(holes)):
        findings.append(f"{list_label}: the row `{row[0]}` (`{row[1]}` in {row[2]}) is no hole of the sources")
    if len(rows) != len(set(rows)):
        findings.append(f"{list_label}: a row is repeated")

    findings.extend(check_audits(modules))
    findings.extend(check_reported(holes, statements))
    if findings:
        for line in findings:
            print(line, file=sys.stderr)
        print(f"holes: {len(findings)} finding(s)", file=sys.stderr)
        return 1
    print(f"holes: {len(holes)} marked, as listed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
