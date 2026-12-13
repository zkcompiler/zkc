#!/usr/bin/env python3
"""Check which module imports which, and that every Lean source is a module of a library.

The libraries are cut into layers, and a layer imports the layers that the table below names
and no other. The cut keeps what a statement is read against small and apart from how it is
proved:

- the data of code (`Quod.Datum`) imports no bytes, no digest, no linking and no description;
- the meaning of code imports no probability and none of the requirements;
- what a goal states imports the data, the meaning that is read and the games, and nothing of
  the theory, the laws or the bridges;
- the theory imports the games and, of the data, a key alone: it knows no code;
- no library imports its tests, and nothing imports a unit of the library or a scheme but
  another of them.

Three more rules are checked here because they are rules on imports:

- a module opens another privately (`import all`) only where the list below says so;
- what the statement of a goal reaches lies in the layers that a person reads to trust a
  release, with the writer of a natural as the only module of bytes;
- every Lean source lies under the root of a library of the package file, in that library's
  source folder, with a name below the root: a library takes the modules under its root, so a
  file elsewhere would be built by nothing and checked by nothing;
- the package file gives each library every module under its root and names every library as
  a default target, since the sandboxed check replays the default targets and no other;
- a test module says by its place what it is of: it lies under the name of a folder or a
  module of the library that it tests, or under `Support`, which holds what tests share and
  is no test, or it is the test of what the libraries rest on.

A rule that one layer knows one module of another (the theory knows a key; the meaning knows
the bytes of a natural) is a rule on what a module reaches, through any number of imports, and
is checked so.

It reads the header of each source as text and builds nothing: it sees the imports that are
written, and a source with `prelude` in its header is refused because its imports would not be
read. "The meaning imports none of the requirements" is the rule on what the meaning writes:
through the substrate it loads the free monad of the probability library. Before it reads the
tree it runs its own cases, so a rule that stopped refusing fails the check.
"""

from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path
import sys
import tomllib

from check_lean_hygiene import ROOT, lean_sources, tokenize

# Each source folder with the roots of the libraries in it: the library and its tests.
SOURCE_FOLDERS = {
    "quod": ("Quod", "QuodTests"),
    "demonstrandum": ("Demonstrandum", "DemonstrandumTests"),
    "library": ("QuodLibrary", "QuodLibraryTests"),
    "schemes": ("QuodSchemes", "QuodSchemesTests"),
}

# The roots of the modules that the toolchain ships. Any module may import them.
TOOLCHAIN = ("Init", "Std", "Lean", "Lake")

# A layer by the module that its modules lie at or below; the first that fits. A module of the
# theory is one of its definitions where it sits directly under `Theory` or is a builder, and
# one of its proofs otherwise.
PREFIXES = (
    ("Quod.Bytes", "bytes"),
    ("Quod.Datum", "datum"),
    ("Quod.Description", "description"),
    ("Quod.Codec", "codec"),
    ("Quod.Store", "store"),
    ("Quod.Frontend", "frontend"),
    ("Quod.Printer", "printer"),
    ("Quod.Cli", "command line"),
    ("QuodTests", "tests of the compiler"),
    ("Demonstrandum.Substrate", "substrate"),
    ("Demonstrandum.Probability", "probability"),
    ("Demonstrandum.Game", "games"),
    ("Demonstrandum.Semantics.Spec", "meaning, read"),
    ("Demonstrandum.Semantics", "meaning, laws"),
    ("Demonstrandum.Statement", "statements"),
    ("Demonstrandum.Theory", "theory"),
    ("Demonstrandum.Construction", "constructions"),
    ("Demonstrandum.Bridge", "bridges"),
    ("Demonstrandum.Derive", "metaprogram"),
    ("Demonstrandum.Gate", "gate"),
    ("DemonstrandumTests", "tests of the formal library"),
    ("QuodLibraryTests", "tests of the units"),
    ("QuodSchemesTests", "tests of the schemes"),
)

COMPILER = frozenset({"bytes", "datum", "description", "codec", "store"})
BASE = frozenset({"substrate", "probability", "games"})
FORMAL = COMPILER - {"codec", "store"} | BASE | frozenset({
    "meaning, read", "meaning, laws", "statements", "theory, definitions", "theory, proofs",
    "constructions", "bridges", "requirement",
})

# What each layer imports, besides the toolchain. `requirement` is a module of a package that
# the manifest pins.
ALLOWED: dict[str, frozenset[str]] = {
    "bytes": frozenset({"bytes"}),
    "datum": frozenset({"datum"}),
    "description": frozenset({"datum", "description"}),
    "codec": frozenset({"bytes", "datum", "description", "codec"}),
    "store": COMPILER,
    "frontend": COMPILER | {"frontend"},
    "printer": COMPILER | {"printer"},
    "command line": COMPILER | {"frontend", "printer", "command line"},
    "tests of the compiler": COMPILER | {"frontend", "printer", "command line", "tests of the compiler"},
    "substrate": frozenset({"substrate", "requirement"}),
    "probability": frozenset({"substrate", "probability", "requirement"}),
    "games": frozenset({"datum", "substrate", "probability", "games", "requirement"}),
    "meaning, read": frozenset({"datum", "bytes", "substrate", "meaning, read"}),
    "meaning, laws": frozenset({
        "datum", "description", "bytes", "substrate", "meaning, read", "meaning, laws"}),
    "statements": frozenset({"datum", "meaning, read", "statements"}) | BASE,
    "theory, definitions": frozenset({"datum", "theory, definitions", "requirement"}) | BASE,
    "theory, proofs": frozenset({
        "datum", "theory, definitions", "theory, proofs", "requirement"}) | BASE,
    "constructions": frozenset({
        "datum", "meaning, read", "statements", "theory, definitions", "constructions",
        "requirement"}) | BASE,
    "bridges": FORMAL,
    "metaprogram": COMPILER | frozenset({
        "substrate", "meaning, read", "meaning, laws", "metaprogram"}),
    "gate": COMPILER | BASE | {"meaning, read", "statements", "gate"},
    "tests of the formal library": FORMAL | {
        "codec", "store", "metaprogram", "gate", "tests of the compiler",
        "tests of the formal library"},
    "unit, data": frozenset({"datum", "description", "unit, data"}),
    "unit, read": frozenset({
        "datum", "meaning, read", "statements", "unit, data", "unit, read",
        "requirement"}) | BASE,
    "unit": FORMAL | {"metaprogram", "unit, data", "unit, read", "unit"},
    "scheme, data": frozenset({"datum", "description", "unit, data", "scheme, data"}),
    "challenge": frozenset({
        "datum", "bytes", "meaning, read", "statements", "unit, data", "unit, read",
        "constructions", "requirement"}) | BASE,
    "scheme": FORMAL | {
        "metaprogram", "unit, data", "unit, read", "unit", "scheme, data", "scheme"},
    "tests of the units": FORMAL | {
        "metaprogram", "unit, data", "unit, read", "unit", "tests of the formal library",
        "tests of the units"},
    "tests of the schemes": FORMAL | {
        "metaprogram", "unit, data", "unit, read", "unit", "scheme, data", "challenge",
        "scheme", "tests of the formal library", "tests of the units", "tests of the schemes"},
}

# Of a layer, the modules that a module of the layer named beside it reaches, through any
# number of imports: the games and the theory know a key and no code; the meaning that is read,
# and a challenge, know one writer of bytes; the laws of the meaning and the bridges know it
# with its laws.
NATURAL = "Quod.Bytes.Natural"
ONLY: dict[tuple[str, str], frozenset[str]] = {
    ("games", "datum"): frozenset({"Quod.Datum.Key"}),
    ("theory, definitions", "datum"): frozenset({"Quod.Datum.Key"}),
    ("theory, proofs", "datum"): frozenset({"Quod.Datum.Key"}),
    ("meaning, read", "bytes"): frozenset({NATURAL}),
    ("challenge", "bytes"): frozenset({NATURAL}),
    ("meaning, laws", "bytes"): frozenset({NATURAL, NATURAL + ".Laws"}),
    ("bridges", "bytes"): frozenset({NATURAL, NATURAL + ".Laws"}),
}

# The modules that open another privately, each with what it opens.
PRIVATE_OPENINGS: dict[str, frozenset[str]] = {}

# What a person reads to trust a release. Of the theory, the definitions that an entry of a
# construction is written over are read through that entry.
READ = frozenset({
    "datum", "substrate", "probability", "games", "meaning, read", "statements",
    "constructions", "unit, data", "unit, read", "challenge",
})
STATEMENT = "Demonstrandum.Statement.GoalStatement"

Import = tuple[str, bool]  # the module imported, and whether it is opened privately


def layer(module: str) -> str:
    """The layer of a module by its name."""
    parts = module.split(".")
    if parts[0] in TOOLCHAIN:
        return "toolchain"
    for root, data, read, challenge, rest in (
        ("QuodLibrary", "unit, data", "unit, read", None, "unit"),
        ("QuodSchemes", "scheme, data", None, "challenge", "scheme"),
    ):
        if parts[0] == root:
            if parts[-1] == "Datum":
                return data
            if parts[-1] == "Spec" and read:
                return read
            if parts[-1] == "Challenge" and challenge:
                return challenge
            return rest
    for prefix, name in PREFIXES:
        if module == prefix or module.startswith(prefix + "."):
            if name == "theory":
                definition = len(parts) == 3 or parts[-1] == "Build"
                return "theory, definitions" if definition else "theory, proofs"
            return name
    return "requirement"


def is_prelude(text: str) -> bool:
    """Whether a source's header says `prelude`. Such a source takes nothing it does not
    import, and its imports follow the word; no source of the libraries is one."""
    tokens = tokenize(text)
    idx = 1 if tokens and tokens[0].text == "module" else 0
    return idx < len(tokens) and tokens[idx].text == "prelude"


def imports_of(text: str) -> list[Import]:
    """The imports of a source: the header before its first command."""
    tokens = tokenize(text)
    found: list[Import] = []
    idx = 0
    if idx < len(tokens) and tokens[idx].text == "module":
        idx += 1
    if idx < len(tokens) and tokens[idx].text == "prelude":
        idx += 1
    while idx < len(tokens):
        start = idx
        while idx < len(tokens) and tokens[idx].text in ("public", "private", "meta"):
            idx += 1
        if idx >= len(tokens) or tokens[idx].text != "import":
            idx = start
            break
        idx += 1
        opened = idx < len(tokens) and tokens[idx].text == "all"
        if opened:
            idx += 1
        parts: list[str] = []
        line = tokens[idx].line if idx < len(tokens) else -1
        while idx < len(tokens) and tokens[idx].line == line:
            if tokens[idx].kind == "IDENT" and (not parts or parts[-1] == "."):
                parts.append(tokens[idx].text)
            elif tokens[idx].text == "." and parts and parts[-1] != ".":
                parts.append(".")
            else:
                break
            idx += 1
        if parts:
            found.append(("".join(parts), opened))
    return found


def check_imports(modules: dict[str, list[Import]]) -> list[str]:
    """What the table and the list of private openings refuse."""
    findings: list[str] = []
    for module in sorted(modules):
        own = layer(module)
        allowed = ALLOWED.get(own)
        if allowed is None:
            findings.append(f"{module}: no layer of the table has a module of this name")
            continue
        for target, opened in modules[module]:
            other = layer(target)
            if opened and target not in PRIVATE_OPENINGS.get(module, frozenset()):
                findings.append(
                    f"{module}: opens {target} privately and is not listed as doing so")
            if other == "toolchain":
                continue
            if other not in allowed:
                findings.append(
                    f"{module} ({own}) imports {target} ({other}), which its layer does not")
        rules = {other: only for (layer_, other), only in ONLY.items() if layer_ == own}
        if not rules:
            continue
        for target in sorted(reached(modules, module) - {module}):
            only = rules.get(layer(target))
            if only is not None and target not in only:
                findings.append(
                    f"{module} ({own}) reaches {target}; of the layer '{layer(target)}' it "
                    f"reaches {' and '.join(sorted(only))} alone")
    return findings


def reached(modules: dict[str, list[Import]], start: str) -> set[str]:
    """The modules that `start` reaches through imports, itself among them."""
    seen = {start}
    stack = [start]
    while stack:
        for target, _ in modules.get(stack.pop(), []):
            if target not in seen:
                seen.add(target)
                stack.append(target)
    return seen


# The library that each library of tests is of, and what a test module lies under besides a
# folder or a module of that library.
TESTED = {tests: library for library, tests in SOURCE_FOLDERS.values()}
TEST_PLACES = frozenset({"Support", "Axioms"})


def check_tests(modules: Iterable[str]) -> list[str]:
    """A test module lies under the name of a folder or a module of the library that it
    tests, or at one of the places that are of no one module."""
    names = sorted(modules)
    findings: list[str] = []
    for tests, library in TESTED.items():
        places = {name.split(".")[1] for name in names if name.startswith(library + ".")}
        for name in names:
            parts = name.split(".")
            if parts[0] == tests and parts[1] not in places | TEST_PLACES:
                findings.append(
                    f"{name}: a test lies under the name of a folder or a module of {library}, "
                    f"or under Support; `{parts[1]}` is neither")
    return findings


def check_statement(modules: dict[str, list[Import]]) -> list[str]:
    """What the statement of a goal reaches outside what is read."""
    if STATEMENT not in modules:
        return [f"{STATEMENT}: the statement of a goal is not among the sources"]
    findings: list[str] = []
    for module in sorted(reached(modules, STATEMENT)):
        own = layer(module)
        if own in ("toolchain", "requirement") or own in READ:
            continue
        if module == NATURAL:
            continue
        findings.append(f"the statement of a goal reaches {module} ({own}), which is not read")
    return findings


def module_of(path: Path, libraries: dict[str, str]) -> tuple[str | None, str]:
    """The module of a source by its path, or why it is none. `libraries` gives each library
    of the package file its source folder."""
    rel = path.relative_to(ROOT) if path.is_absolute() else path
    parts = rel.with_suffix("").parts
    roots = sorted(name for name, folder in libraries.items() if parts and folder == parts[0])
    if not roots:
        return None, f"{rel}: a Lean source outside the source folder of a library"
    if len(parts) < 3 or parts[1] not in roots:
        return None, (
            f"{rel}: not a module below the root of a library of this folder "
            f"({', '.join(roots)}), so no library builds it")
    return ".".join(parts[1:]), ""


def check_package(text: str) -> tuple[dict[str, str], list[str]]:
    """The libraries of the package file with their source folders, and what is refused: a
    library that is not one of the listed ones, one that does not take every module under its
    root, and one that is not a default target."""
    try:
        package = tomllib.loads(text)
    except tomllib.TOMLDecodeError as error:
        return {}, [f"lakefile.toml: not read: {error}"]
    libraries: dict[str, str] = {}
    findings: list[str] = []
    for library in package.get("lean_lib", []):
        name, folder = library.get("name"), library.get("srcDir")
        if name not in SOURCE_FOLDERS.get(folder, ()):
            findings.append(f"lakefile.toml: the library {name} in {folder}/ is not listed here")
            continue
        libraries[name] = folder
        if library.get("globs") != [f"{name}.+"]:
            findings.append(
                f"lakefile.toml: the library {name} does not take every module under its root")
    if not libraries:
        findings.append("lakefile.toml: no library found")
    if sorted(package.get("defaultTargets", [])) != sorted(libraries):
        findings.append(
            "lakefile.toml: the default targets are every library, "
            "since the sandboxed check replays the default targets and no other")
    return libraries, findings


CASES: tuple[tuple[str, dict[str, list[Import]], str], ...] = (
    ("the data of code imports bytes",
     {"Quod.Datum.Key": [("Quod.Bytes.Frame", False)]}, "which its layer does not"),
    ("the meaning that is read imports a module of bytes that is not the writer of a natural",
     {"Demonstrandum.Semantics.Spec.Format": [("Quod.Bytes.Frame", False)]},
     "Quod.Bytes.Natural alone"),
    ("the meaning that is read reaches the frame through a module of the datum",
     {"Demonstrandum.Semantics.Spec.Format": [("Quod.Datum.Key", False)],
      "Quod.Datum.Key": [("Quod.Bytes.Frame", False)]},
     "Demonstrandum.Semantics.Spec.Format (meaning, read) reaches Quod.Bytes.Frame"),
    ("the theory reaches code through the key",
     {"Demonstrandum.Theory.Route": [("Quod.Datum.Key", False)],
      "Quod.Datum.Key": [("Quod.Datum.Def", False)]},
     "Demonstrandum.Theory.Route (theory, definitions) reaches Quod.Datum.Def"),
    ("a law of the meaning imports the frame",
     {"Demonstrandum.Semantics.Format": [("Quod.Bytes.Frame", False)]},
     "Quod.Bytes.Natural and Quod.Bytes.Natural.Laws alone"),
    ("a bridge imports the digest",
     {"Demonstrandum.Bridge.Goal": [("Quod.Bytes.Digest", False)]},
     "Quod.Bytes.Natural and Quod.Bytes.Natural.Laws alone"),
    ("a module beside the games takes their layer by the start of its name",
     {"Demonstrandum.Gameplay": [("Quod.Datum.Key", False)]},
     "no layer of the table has a module of this name"),
    ("the meaning imports a requirement",
     {"Demonstrandum.Semantics.Spec.Eval": [("Mathlib.Data.Nat.Basic", False)]},
     "which its layer does not"),
    ("the meaning imports the probability",
     {"Demonstrandum.Semantics.Exits": [("Demonstrandum.Probability", False)]},
     "which its layer does not"),
    ("a statement imports the theory",
     {"Demonstrandum.Statement.Model": [("Demonstrandum.Theory.Route", False)]},
     "which its layer does not"),
    ("a statement imports a law of the meaning",
     {"Demonstrandum.Statement.Model": [("Demonstrandum.Semantics.Exits", False)]},
     "which its layer does not"),
    ("the theory imports code",
     {"Demonstrandum.Theory.Route": [("Quod.Datum.Def", False)]}, "Quod.Datum.Key alone"),
    ("the theory imports the meaning",
     {"Demonstrandum.Theory.Route": [("Demonstrandum.Semantics.Spec.Eval", False)]},
     "which its layer does not"),
    ("a definition of the theory imports a proof",
     {"Demonstrandum.Theory.Line": [("Demonstrandum.Theory.Line.Route", False)]},
     "which its layer does not"),
    ("a library imports its tests",
     {"Quod.Store.Link": [("QuodTests.Support.Expect", False)]}, "which its layer does not"),
    ("the formal library imports a unit",
     {"Demonstrandum.Bridge.Goal": [("QuodLibrary.Hash.Spec", False)]},
     "which its layer does not"),
    ("the data of a unit imports the meaning",
     {"QuodLibrary.Hash.Datum": [("Demonstrandum.Semantics.Spec.Eval", False)]},
     "which its layer does not"),
    ("a challenge imports a proof of its scheme",
     {"QuodSchemes.Schnorr.Release.Challenge": [("QuodSchemes.Schnorr.Sound", False)]},
     "which its layer does not"),
    ("a module opens another privately",
     {"Demonstrandum.Semantics.Branch": [("Demonstrandum.Semantics.Spec.Eval", True)]},
     "opens Demonstrandum.Semantics.Spec.Eval privately"),
)

ACCEPTED: dict[str, list[Import]] = {
    "Quod.Codec.Key": [("Quod.Datum.Key", False), ("Quod.Bytes.Frame", False)],
    "Demonstrandum.Game": [("Quod.Datum.Key", False), ("VCVio.OracleComp.OracleComp", False)],
    "Demonstrandum.Game.Laws": [("Demonstrandum.Game", False)],
    "Demonstrandum.Semantics.Format": [("Quod.Bytes.Natural.Laws", False)],
    "Demonstrandum.Derive.Load": [("Quod.Codec.Key", False), ("Quod.Store.Link", False)],
    "Demonstrandum.Semantics.Spec.Format": [
        ("Quod.Bytes.Natural", False), ("Quod.Datum.Ground", False), ("Lean", False)],
    "Demonstrandum.Theory.Line.Route": [
        ("Demonstrandum.Theory.Line", False), ("Demonstrandum.Game", False)],
    "Demonstrandum.Construction.Fork": [
        ("Demonstrandum.Theory.Interaction", False), ("Demonstrandum.Statement.Model", False)],
    "QuodSchemes.Schnorr.Release.Challenge": [
        ("Demonstrandum.Statement.GoalStatement", False),
        ("Demonstrandum.Construction.Fork", False), ("QuodLibrary.Hash.Spec", False)],
    "DemonstrandumTests.Semantics.Thread": [("QuodTests.Description.Thread", False)],
}


def self_test() -> list[str]:
    """The cases that the rules refuse and accept; a failure is a broken check."""
    failures: list[str] = []
    for label, modules, expected in CASES:
        if not any(expected in finding for finding in check_imports(modules)):
            failures.append(f"self-test: not refused: {label}")
    for finding in check_imports(ACCEPTED):
        failures.append(f"self-test: refused what the table allows: {finding}")
    header = (
        "module\n\npublic import Quod.Datum.Key\nmeta import Quod.Datum.Def\n"
        "public meta import Quod.Datum.Ty\nimport all Quod.Datum.Core\n\n"
        "/-!\nimport Quod.Not.An.Import\n-/\n\nnamespace A\nimport Quod.Too.Late\n")
    expected_header = [
        ("Quod.Datum.Key", False), ("Quod.Datum.Def", False), ("Quod.Datum.Ty", False),
        ("Quod.Datum.Core", True)]
    if imports_of(header) != expected_header:
        failures.append(f"self-test: the imports of a header are read as {imports_of(header)}")
    hidden = "module\n\nprelude\npublic import Init\nimport Quod.Datum.Def\n"
    if not is_prelude(hidden) or is_prelude(header) or len(imports_of(hidden)) != 2:
        failures.append("self-test: a header with `prelude` is read wrongly")
    graph: dict[str, list[Import]] = {
        STATEMENT: [("Demonstrandum.Semantics.Spec.Format", False)],
        "Demonstrandum.Semantics.Spec.Format": [
            ("Quod.Bytes.Natural", False), ("Quod.Store.Link", False)],
        "Quod.Bytes.Natural": [],
        "Quod.Store.Link": [("Quod.Description.Project", False)],
        "Quod.Description.Project": [],
    }
    reaches = check_statement(graph)
    if len(reaches) != 2 or not all("which is not read" in finding for finding in reaches):
        failures.append(f"self-test: the reach of the statement is read as {reaches}")
    libraries = {"Quod": "quod", "DemonstrandumTests": "demonstrandum"}
    placed = [
        "Quod.Datum.Key", "Quod.Store.Link", "QuodTests.Datum.Instance", "QuodTests.Store.Link",
        "QuodTests.Support.Expect", "Demonstrandum.Game", "DemonstrandumTests.Game.Laws",
        "DemonstrandumTests.Axioms"]
    misplaced = ["QuodTests.Expect", "DemonstrandumTests.Store.Link"]
    if check_tests(placed) or len(check_tests(placed + misplaced)) != 2:
        failures.append("self-test: the place of a test module is read wrongly")
    for path, refused in (
        ("quod/Quod/Datum/Key.lean", False), ("quod/Quod.lean", True),
        ("quod/Other/Key.lean", True), ("scripts/Probe.lean", True),
        ("demonstrandum/DemonstrandumTests/Axioms.lean", False),
        # A folder that this script lists and no library of the package file builds.
        ("library/QuodLibrary/Hash/Spec.lean", True),
    ):
        if (module_of(Path(path), libraries)[0] is None) != refused:
            failures.append(f"self-test: the source {path} is read wrongly")
    good = (
        'defaultTargets = ["Quod"]\n\n[[lean_lib]]\nname = "Quod"\nsrcDir = "quod"\n'
        'globs = ["Quod.+"]\n')
    # The keys of a library in another order, with a narrower glob.
    narrowed = (
        'defaultTargets = ["Quod"]\n\n[[lean_lib]]\nname = "Quod"\nglobs = ["Quod.Datum.+"]\n'
        'srcDir = "quod"\n')
    unreplayed = good.replace('defaultTargets = ["Quod"]', "defaultTargets = []")
    if check_package(good) != ({"Quod": "quod"}, []):
        failures.append(f"self-test: a package file is refused: {check_package(good)[1]}")
    for label, text in (
        ("a library that takes a part of its root", narrowed),
        ("a library that is no default target", unreplayed), ("no library", ""),
        ("a file that is not TOML", "[[lean_lib"),
    ):
        if not check_package(text)[1]:
            failures.append(f"self-test: not refused in the package file: {label}")
    return failures


def main() -> int:
    failures = self_test()
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    libraries, findings = check_package((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    modules: dict[str, list[Import]] = {}
    for path in lean_sources():
        module, refusal = module_of(path, libraries)
        if module is None:
            findings.append(refusal)
            continue
        text = path.read_text(encoding="utf-8")
        if is_prelude(text):
            findings.append(f"{module}: `prelude` in its header; no source of a library has it")
        modules[module] = imports_of(text)
    findings += check_imports(modules)
    findings += check_statement(modules)
    findings += check_tests(modules)
    if findings:
        print("\n".join(f"error: {finding}" for finding in findings), file=sys.stderr)
        return 1
    read = sorted(
        module for module in reached(modules, STATEMENT)
        if layer(module) not in ("toolchain", "requirement"))
    print(
        f"layers: {len(modules)} modules, every import within its layer's; the statement of "
        f"a goal reaches {len(read)} of them, all of what is read")
    return 0


if __name__ == "__main__":
    sys.exit(main())
