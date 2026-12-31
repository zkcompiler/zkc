#!/usr/bin/env python3
"""Check which module imports which, and that every Lean source is a module of a library.

The layers that the libraries are cut into, and the rules on what a module imports, are said and
stand in `layers.py`. This check reads the imports of every Lean source that git tracks or would
track, and of the audits what they ask for, and runs the rules on them. It builds nothing. Before it
reads the sources it runs its own cases, so a rule that stopped refusing fails the check.
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from pathlib import Path
import sys

from layers import (
    ALLOWED, AUDITS, INDEPENDENT_PROOFS, Modules, NATURAL, ONLY, PREFIXES, PROOF_IMPORTS,
    PUBLISHED_READ, PUBLISHED_SAID, PUBLISHED_WITH_PROOFS, READ, STATEMENT, STATEMENTS, THEOREMS,
    check_audit_command, check_coverage, check_header, check_imports, check_modules, check_openings,
    check_package, check_proof_imports, check_proofs, check_published_read, check_scheme_roots,
    check_shown, check_statement, check_table, check_tests, layer, module_of, publicly_read,
    published_roots, reached, without_proofs)
from sources import Import, ROOT, SOURCE_FOLDERS, header, lean_sources, tokenize

# What some modules import, by name alone where they import it in private and do not open it.
Graph = Mapping[str, Sequence[str | Import]]

# Modules, each with some that its layer never imports: a row of the table that takes one of them
# breaks the cut.
NEVER = {
    "Quod.Datum.Key": ("Quod.Bytes.Frame",),
    "Quod.Codec.Resolved": ("QuodTests.Support.Expect",),
    "Demonstrandum.Semantics.Spec.Eval": ("Mathlib.Data.Nat.Basic",),
    "Demonstrandum.Semantics.Exits": ("Demonstrandum.Probability",),
    "Demonstrandum.Text.Meaning": ("Demonstrandum.Semantics.Format",),
    STATEMENT: (
        "Demonstrandum.Semantics.Exits", "Demonstrandum.Statement.Published",
        "Demonstrandum.Statement.Rule", "Demonstrandum.Text.Meaning", "Demonstrandum.Theory.Route",
        "VCVio.OracleComp.QueryTracking.RandomOracle.Basic"),
    "Demonstrandum.Statement.Rule": ("Demonstrandum.Game",),
    "Demonstrandum.Statement.Published": (
        "Demonstrandum.Bridge.Goal.Route", "Demonstrandum.Publication",
        "Demonstrandum.Theory.Route"),
    "Demonstrandum.Theory.Route": ("Demonstrandum.Semantics.Spec.Eval",),
    "Demonstrandum.Theory.Line": ("Demonstrandum.Theory.Line.Route",),
    "Demonstrandum.Bridge.Goal.Route": (
        "Demonstrandum.Publication", "Demonstrandum.Source.Hearing",
        "Demonstrandum.Statement.Published", "QuodLibrary.Example.Spec"),
    "Demonstrandum.Publication": ("Demonstrandum.Theory.Route",),
    "Demonstrandum.Source.Hearing": (
        "Demonstrandum.Semantics.Exits", "Demonstrandum.Source.Law.Example"),
    "DemonstrandumTests.Statement.Import": ("QuodLibrary.Example.Spec",),
    "QuodLibrary.Example.Datum": (
        "Demonstrandum.Semantics.Spec.Eval", "QuodSchemesTests.Support.Example.Datum"),
    "QuodLibrary.Example.Wrapper": (
        "Demonstrandum.Bridge.Line.Address", "Quod.Codec.Resolved", "QuodLibrary.Example.Law"),
    "QuodLibrary.Example.Spec": (
        "Demonstrandum.Semantics.Types.Instantiate", "Quod.Codec.Resolved",
        "QuodLibrary.Example.Wrapper"),
    "QuodLibrary.Example.Law": (
        "Demonstrandum.Publication", "Demonstrandum.Statement.Published",
        "QuodSchemesTests.Support.Example.Datum"),
    "QuodSchemes.Example.Datum": (
        "QuodLibrary.Example.Spec", "QuodSchemesTests.Support.Example.Datum"),
    "QuodSchemes.Example.Spec": (
        "Demonstrandum.Game.Laws", "Demonstrandum.Publication", "Demonstrandum.Statement.Published",
        "Quod.Codec.Resolved", "QuodSchemes.Example.Sound"),
    "QuodSchemes.Record": ("QuodSchemes.Example.Datum",),
    "QuodSchemes.Record.OverLine": ("QuodSchemes.Example.Code",),
    "QuodSchemes.Example.Code": (
        "Demonstrandum.Text.Meaning", "DemonstrandumTests.Support.Unwritten",
        "QuodSchemesTests.Support.Example.Datum"),
    "QuodLibraryTests.Example.Law": ("Demonstrandum.Source.Hearing",),
    "QuodLibraryTests.Transport.Opening.Example": ("Demonstrandum.Source.Law.Example",),
    "QuodSchemesTests.Support.Example.Datum": (
        "Quod.Frontend.Parse", "QuodLibrary.Example.Datum", "QuodSchemes.Example.Datum"),
    "QuodSchemesTests.Example.Programs": (
        "Quod.Cli.Write", "Quod.Frontend.File", "QuodSchemesTests.Record.Said",
        "QuodSchemesTests.Support.Bound", "QuodSchemesTests.Support.Units", THEOREMS),
    "QuodSchemesTests.Example.Text": (
        "QuodSchemes.Example.Sound", "QuodSchemesTests.Example.Path"),
    "QuodSchemesTests.Example.Text.Meaning": ("QuodSchemesTests.Support.InstanceAsSaid",),
    "QuodSchemesTests.Example.Text.Printed": ("QuodSchemes.Example.Sound",),
    "QuodSchemesTests.Support.Example.Text": ("QuodSchemesTests.Support.RunCases",),
    "QuodSchemesTests.Support.WriteData": ("QuodSchemes.Example.Sound",),
    "QuodSchemesTests.Support.InstanceAsSaid": ("Quod.Frontend.File",),
    "QuodSchemesTests.Support.RunPath": ("QuodSchemesTests.Example.Programs",),
}

# Sources that a rule refuses, each with a part of what the check says of them.
REFUSED: tuple[tuple[str, Graph, str], ...] = (
    ("the meaning that is read imports a module of bytes that is not the writer of a natural",
     {"Demonstrandum.Semantics.Spec.Format": ["Quod.Bytes.Frame"]}, "Quod.Bytes.Natural alone"),
    ("the meaning that is read reaches the frame through a module of the datum",
     {"Demonstrandum.Semantics.Spec.Format": ["Quod.Datum.Key"],
      "Quod.Datum.Key": ["Quod.Bytes.Frame"]},
     "Demonstrandum.Semantics.Spec.Format (meaning, read) reaches Quod.Bytes.Frame"),
    ("the theory reaches code through the key",
     {"Demonstrandum.Theory.Route": ["Demonstrandum.Game"],
      "Demonstrandum.Game": ["Quod.Datum.Key"], "Quod.Datum.Key": ["Quod.Datum.Def"]},
     "Demonstrandum.Theory.Route (theory, definitions) reaches Quod.Datum.Def"),
    ("the theory imports code",
     {"Demonstrandum.Theory.Route": ["Quod.Datum.Def"]}, "Quod.Datum.Key alone"),
    ("a law of the meaning imports the frame",
     {"Demonstrandum.Semantics.Format": ["Quod.Bytes.Frame"]},
     "Quod.Bytes.Natural and Quod.Bytes.Natural.Laws alone"),
    ("a bridge imports the digest",
     {"Demonstrandum.Bridge.Goal.Route": ["Quod.Bytes.Digest"]},
     "Quod.Bytes.Natural and Quod.Bytes.Natural.Laws alone"),
    ("a module beside the games takes their layer by the start of its name",
     {"Demonstrandum.Gameplay": ["Quod.Datum.Key"]},
     "no layer of the table has a module of this name"),
    ("the meaning of a text imports what the reader does with the tree",
     {"Demonstrandum.Text.Meaning": ["Quod.Frontend.Value"]},
     "Demonstrandum.Text.Meaning (meaning of a text) reaches Quod.Frontend.Value"),
    ("the meaning of a text reaches the reader through the parser",
     {"Demonstrandum.Text.Meaning": ["Quod.Frontend.Parse"],
      "Quod.Frontend.Parse": ["Quod.Frontend.Unit"]},
     "Demonstrandum.Text.Meaning (meaning of a text) reaches Quod.Frontend.Unit"),
    ("what is said of the instance of a record reaches the command that writes the data of a text",
     {"QuodSchemesTests.Record.Said": ["QuodSchemesTests.Support.WriteData"],
      "QuodSchemesTests.Support.WriteData": ["Quod.Cli.Write"]},
     "of the layer 'command line' it reaches nothing"),
    ("what is said of the instance of a record reaches the printer through a test of the compiler",
     {"QuodSchemesTests.Support.InstanceAsSaid": ["QuodTests.Support.PrintedText"],
      "QuodTests.Support.PrintedText": ["Quod.Printer.Datum"]},
     "of the layer 'printer' it reaches nothing"),
    ("the tests of a unit reach what is published through those of the formal library",
     {"QuodLibraryTests.Example.Law": ["DemonstrandumTests.Statement.Model"],
      "DemonstrandumTests.Statement.Model": ["Demonstrandum.Statement.Published"]},
     "of the layer 'published' it reaches nothing"),
    ("the tests of a unit reach the passage through those of the formal library",
     {"QuodLibraryTests.Example.Law": ["DemonstrandumTests.Statement.Model"],
      "DemonstrandumTests.Statement.Model": ["Demonstrandum.Publication"]},
     "of the layer 'publication' it reaches nothing"),
    ("the tests of an opening reach what is published through those of the formal library",
     {"QuodLibraryTests.Transport.Opening.Example": ["DemonstrandumTests.Statement.Model"],
      "DemonstrandumTests.Statement.Model": ["Demonstrandum.Statement.Published"]},
     "of the layer 'published' it reaches nothing"),
    ("the tests of an opening reach the passage through those of the formal library",
     {"QuodLibraryTests.Transport.Opening.Example": ["DemonstrandumTests.Statement.Model"],
      "DemonstrandumTests.Statement.Model": ["Demonstrandum.Publication"]},
     "of the layer 'publication' it reaches nothing"),
    ("a wrapper reaches the frame",
     {"QuodLibrary.Example.Wrapper": ["QuodLibrary.Example.Datum"],
      "QuodLibrary.Example.Datum": ["Quod.Bytes.Frame"]},
     "QuodLibrary.Example.Wrapper (unit, wrapper) reaches Quod.Bytes.Frame"),
    ("a scheme statement reaches the frame",
     {"QuodSchemes.Example.Spec": ["QuodLibrary.Example.Spec"],
      "QuodLibrary.Example.Spec": ["Quod.Datum.Key"], "Quod.Datum.Key": ["Quod.Bytes.Frame"]},
     "QuodSchemes.Example.Spec (scheme, read) reaches Quod.Bytes.Frame"),
    ("a test of a scheme that is no text reaches the command line through a test of the compiler",
     {"QuodSchemesTests.Example.Programs": ["QuodTests.Support.PrintedText"],
      "QuodTests.Support.PrintedText": ["Quod.Cli.Data"]},
     "of the layer 'command line' it reaches nothing"),
    ("the text of a scheme imports another law of the meaning",
     {"QuodSchemesTests.Example.Text.Meaning": [
         "Demonstrandum.Semantics.Loops", "Demonstrandum.Semantics.Function"]},
     "Demonstrandum.Semantics.Loops and Demonstrandum.Semantics.Types.Size alone"),
    ("the text of a scheme reaches another law of the meaning through one that it may import",
     {"QuodSchemesTests.Example.Text.Meaning": ["Demonstrandum.Semantics.Loops"],
      "Demonstrandum.Semantics.Loops": ["Demonstrandum.Semantics.Exits"]},
     "QuodSchemesTests.Example.Text.Meaning (texts of the schemes) reaches "
     "Demonstrandum.Semantics.Exits"),
    ("the command from a text to its theorems imports the meaning of a text",
     {THEOREMS: ["Demonstrandum.Text.Meaning"]},
     "of the layer 'meaning of a text' it reaches nothing"),
    ("the command from a text to its theorems does not import a scheme's published theorems",
     {THEOREMS: ["QuodSchemes.Example.Published"], "QuodSchemes.Example.Published": [],
      "QuodSchemes.Other.Published": []},
     f"{THEOREMS} does not import QuodSchemes.Other.Published"),
    ("the command from a text to its theorems does not import a scheme's released theorems",
     {THEOREMS: ["QuodSchemes.Example.Published"], "QuodSchemes.Example.Published": [],
      "QuodSchemes.Example.Released": []},
     f"{THEOREMS} does not import QuodSchemes.Example.Released"),
    ("the command that writes the data of the schemes' texts imports a module of this data",
     {"QuodSchemesTests.Support.WriteData": ["QuodSchemes.Example.Datum"]},
     "QuodSchemesTests.Support.WriteData reaches QuodSchemes.Example.Datum"),
    ("the command that writes the data of the schemes' texts imports that of a text of the tests",
     {"QuodSchemesTests.Support.WriteData": ["QuodSchemesTests.Support.Example.Datum"]},
     "QuodSchemesTests.Support.WriteData reaches QuodSchemesTests.Support.Example.Datum"),
    ("a command that writes modules of data reaches one through what it shares with a test",
     {"QuodTests.Cli.WriteData": ["QuodTests.Support.Shared"],
      "QuodTests.Support.Shared": ["QuodTests.Cli.Example.Datum"]},
     "QuodTests.Cli.WriteData reaches QuodTests.Cli.Example.Datum"),
    ("a module opens another privately",
     {"Demonstrandum.Semantics.Branch": [Import("Demonstrandum.Semantics.Spec.Eval", opened=True)]},
     "opens Demonstrandum.Semantics.Spec.Eval privately"),
    ("a module that is listed for one opening opens another module",
     {"Quod.Bytes.Digest.Laws": [
         Import("Quod.Bytes.Digest", opened=True), Import("Quod.Bytes.Natural", opened=True)]},
     "opens Quod.Bytes.Natural privately"),
    ("a module opens one that opens another",
     {"Quod.Bytes.Frame": [Import("Quod.Bytes.Digest.Laws", opened=True)],
      "Quod.Bytes.Digest.Laws": [Import("Quod.Bytes.Digest", opened=True)]},
     "Quod.Bytes.Frame: opens Quod.Bytes.Digest privately"),
    ("a module that is listed for an opening has none",
     {"Quod.Bytes.Digest.Laws": ["Quod.Bytes.Digest"]},
     "Quod.Bytes.Digest.Laws: is listed as opening Quod.Bytes.Digest privately and does not"),
    ("a module that is listed with a law for a proof imports another law",
     {"Demonstrandum.Statement.Catalogue": [
         "Demonstrandum.Semantics.Function", "Demonstrandum.Semantics.Exits"]},
     "Demonstrandum.Statement.Catalogue (statements) imports Demonstrandum.Semantics.Exits"),
    ("a module that is listed with a law for a proof has no import of it",
     {"Demonstrandum.Statement.Catalogue": []},
     "is listed as importing Demonstrandum.Semantics.Function for a proof and does not"),
    ("a module that its audit does not import",
     {"Quod.Datum.Key": []}, "DemonstrandumTests.Axioms does not cover Quod.Datum.Key"),
    ("a specification that is part of no approved statement",
     {"QuodSchemes.Example.Spec": []}, "no import audit for this scheme statement"),
    ("a proof that does not reach its statement",
     {"QuodSchemes.OpenedEntry.Soundness": []},
     "QuodSchemes.OpenedEntry.Soundness does not reach QuodSchemes.OpenedEntry.Spec"),
    ("the statement of a goal reaches the theory",
     {STATEMENT: ["Demonstrandum.Theory.Route"]},
     f"{STATEMENT} reaches Demonstrandum.Theory.Route"),
    ("a test of no part of its library",
     {"QuodTests.Expect": []}, "a test lies under the name of a folder"),
    ("a published statement is read against a proof",
     {"QuodSchemes.Example.Published": [Import("Demonstrandum.Publication", public=True)],
      "Demonstrandum.Publication": []},
     "QuodSchemes.Example.Published imports Demonstrandum.Publication (publication) in public"),
    ("a layer of the table has no module", {}, "no module is of the layer 'bytes'"),
)


def given(graph: Graph) -> Modules:
    """What the modules of a case import."""
    return {module: [Import(one) if isinstance(one, str) else one for one in imports]
            for module, imports in graph.items()}


def table_test() -> Iterator[str]:
    """No row of the table takes what a layer never imports. Each name in the lists is of a layer of
    the table. The table is refused where it has more than the sources do."""
    for module, targets in NEVER.items():
        for target in targets:
            if not any("which its layer does not" in finding
                       for finding in check_imports({module: [Import(target)]})):
                yield f"the table lets {module} ({layer(module)}) import {target} ({layer(target)})"
    named = {one for pair in ONLY for one in pair} | READ | PUBLISHED_READ
    named |= {layer(f"{prefix}.Example.Part") for prefix, _ in PREFIXES}
    for name in sorted(named - ALLOWED.keys()):
        yield f"a list names the layer '{name}', which the table does not have"
    if {root for roots in AUDITS.values() for root in roots} != {
            library for library, _ in SOURCE_FOLDERS.values()}:
        yield "a library has no axiom audit"
    sources = given({"Quod.Bytes.Frame": [], "Quod.Datum.Key": ["Quod.Bytes.Frame", "Lean"]})
    for table, words in (
            ({"bytes": set(), "datum": {"bytes"}}, ""),
            ({"bytes": set(), "datum": {"bytes", "datum"}}, "out of the row of 'datum'"),
            ({"bytes": set(), "datum": {"bytes"}, "codec": set()}, "is of the layer 'codec'")):
        found = check_table(sources, table)
        if len(found) != bool(words) or not all(words in finding for finding in found):
            yield f"of the table {table} it is said {found}"


def imports_test() -> Iterator[str]:
    """What the rules on imports refuse, and what the lists of openings and of laws for a proof
    take."""
    for label, graph, words in REFUSED:
        if not any(words in finding for finding in check_modules(given(graph))):
            yield f"not refused: {label}"
    # `A` imports a law for a proof, and `B` imports `A`.
    law = "Demonstrandum.Semantics.Function"
    proving = {"A": frozenset({law})}
    made = given({"A": [law, Import("C", public=True)], "B": ["A"]})
    if check_proof_imports(made, proving):
        yield "a listed private import for a proof is refused"
    if reached(without_proofs(made, proving), "B") != {"A", "B", "C"}:
        yield "the import of a law for a proof is among what is read"
    for label, graph, row in (
            ("a public import", {"A": [Import(law, public=True)]}, {law}),
            ("no import", {"A": ["C"]}, {law}), ("no such module", {}, {law}),
            ("a row that names no law", {"A": [law]}, set())):
        if not check_proof_imports(given(graph), {"A": frozenset(row)}):
            yield f"a row of the imports for a proof is not refused: {label}"
    # What `B` imports with no opening, and what that opens, `A` does not see.
    openings = given({
        "A": [Import("B", opened=True)], "B": ["C"], "C": [Import("D", opened=True)]})
    if check_openings(openings, {"A": frozenset({"B"}), "C": frozenset({"D"})}):
        yield "the listed openings of some modules are refused"
    for label, graph, row in (
            ("a plain import", {"A": ["B"]}, {"B"}), ("no such module", {}, {"B"}),
            ("a module that opens none", {"A": []}, set()),
            ("no module and no opening", {}, set())):
        if not check_openings(given(graph), {"A": frozenset(row)}):
            yield f"a row of the private openings is not refused: {label}"


def sources_test() -> Iterator[str]:
    """What is asked of the text of a source: its header, the bodies that a module shows, and the
    command of an audit."""
    for text, takes in (("module\npublic import A\n", True), ("", False), ("import Init", False),
                        ("module\nprelude\npublic import Init\n", False)):
        if bool(check_header("Example", header(text)[0])) == takes:
            yield f"a header is {'refused' if takes else 'taken'}: {text!r}"
    shown = ("module\n\npublic import A\nimport B\n\n/-- `@[no_expose]` hides. -/\n"
             "@[expose] public section\n")
    if check_shown("A", tokenize(shown + "def a := 1\nprivate theorem b : 1 = 1 := rfl\nend\n")):
        yield "a module that shows its bodies is refused"
    for hiding in ("@[no_expose] def a := 1\n", "@[simp, no_expose] def a := 1\n",
                   "end\npublic def a := 1\n", "end\npublic section\ndef a := 1\n",
                   "end\n@[simp] public def a := 1\n"):
        if not check_shown("A", tokenize(shown + hiding)):
            yield f"a hidden body is not refused: {hiding.strip()}"
    audit = "DemonstrandumTests.Axioms"
    if check_audit_command(audit, tokenize("#rests_on_holes Demonstrandum Quod")):
        yield "an audit of both libraries is refused"
    both = "#rests_on_holes Quod Demonstrandum"
    for text in ("", f"-- {both}", f'"{both}"', f"{both}.Semantics", "#rests_on_holes Quod",
                 "#rests_on_holes QuodSchemes"):
        if not check_audit_command(audit, tokenize(text)):
            yield f"an incomplete audit is taken: {text!r}"


def statements_test() -> Iterator[str]:
    """What the statement of a goal reaches, that it is listed, and that its proofs are apart."""
    found = check_statement(given({
        STATEMENT: ["Demonstrandum.Semantics.Spec.Format"],
        "Demonstrandum.Semantics.Spec.Format": [NATURAL, "Quod.Codec.Key"],
        NATURAL: [], "Quod.Codec.Key": ["Quod.Bytes.Digest"], "Quod.Bytes.Digest": []}), STATEMENT)
    if len(found) != 2 or not all("which is not read" in finding for finding in found):
        yield f"the reach of the statement is read as {found}"
    root, unit = "QuodSchemes.Example.Spec", "QuodLibrary.Example.Spec"
    wrapper = "QuodLibrary.Example.Wrapper"
    approved: Graph = {root: [unit], unit: []}
    through: Graph = {root: [unit], unit: [wrapper], wrapper: [NATURAL], NATURAL: []}
    for label, graph, listed, takes in (
            ("a selected unit", approved, {unit}, True),
            ("a listed wrapper", through, {unit, wrapper}, True),
            ("a missing statement", {}, {unit}, False),
            ("an omitted unit", {root: [], unit: []}, {unit}, False),
            ("an extra unit", {**approved, unit: ["QuodLibrary.Other.Spec"]}, {unit}, False),
            ("unlisted data", {**approved, unit: ["QuodLibrary.Other.Datum"]}, {unit}, False),
            ("a part of a specification", {**approved, unit: ["QuodLibrary.Other.Spec.Part"]},
             {unit}, False),
            ("a proof through a unit", {**approved, unit: ["QuodLibrary.Example.Law"]}, {unit},
             False),
            ("an unlisted wrapper", through, {unit}, False),
            ("the codec through a wrapper", {**through, wrapper: ["Quod.Codec.Resolved"]},
             {unit, wrapper}, False)):
        if bool(check_statement(given(graph), root, frozenset(listed))) == takes:
            yield f"{'refused' if takes else 'not refused'} in a scheme statement: {label}"
    covered: Graph = {**approved, "QuodSchemesTests.Axioms": [root],
                      "QuodLibraryTests.Axioms": [unit]}
    if check_coverage(given(covered)) or not check_coverage(given(approved)):
        yield "missing axiom coverage is read wrongly"
    if not check_coverage(given({**covered, unit: ["Quod.Datum.Missing"]})):
        yield "a missing local import is accepted"
    child = root + ".Service"
    if check_scheme_roots([root, child], {root: frozenset({child})}):
        yield "a listed part of a specification is refused"
    if len(check_scheme_roots([root, child], {})) != 2:
        yield "an unlisted scheme specification or part is accepted"
    proofs = first, second = "Example.Soundness", "Example.Completeness"
    for label, graph, takes in (
            ("two that share a statement", {first: [root], second: [root]}, True),
            ("one that reaches no statement", {first: [], second: [root]}, False),
            ("one that imports the other", {first: [root], second: [first]}, False),
            ("one that reaches the other",
             {first: ["Shared"], "Shared": [second], second: [root]}, False)):
        if bool(check_proofs(given(graph), root, proofs)) == takes:
            yield f"of two proofs {label}: {'refused' if takes else 'not refused'}"


def package_test() -> Iterator[str]:
    """The places of the sources and of the tests, and what the package file is to say."""
    placed = [
        "Quod.Datum.Key", "Quod.Codec.Key", "QuodTests.Datum.Instance", "QuodTests.Codec.Key",
        "QuodTests.Support.Expect", "Demonstrandum.Game", "DemonstrandumTests.Game.Laws",
        "DemonstrandumTests.Axioms"]
    misplaced = ["QuodTests.Expect", "DemonstrandumTests.Codec.Key"]
    if check_tests(placed) or len(check_tests(placed + misplaced)) != 2:
        yield "the place of a test module is read wrongly"
    libraries = {"Quod": "quod", "DemonstrandumTests": "demonstrandum"}
    for path, refused in (
            ("quod/Quod/Datum/Key.lean", False), ("quod/Quod.lean", True),
            ("quod/Quod/Datum.Key.lean", True), ("quod/Quod/Datum.Key/Part.lean", True),
            ("quod/Other/Key.lean", True), ("scripts/Probe.lean", True),
            ("demonstrandum/DemonstrandumTests/Axioms.lean", False),
            # A folder that is listed and that no library of the package file builds.
            ("library/QuodLibrary/Hash/Spec.lean", True)):
        if (module_of(Path(path), libraries)[0] is None) != refused:
            yield f"the source {path} is read wrongly"
    good = (
        'defaultTargets = ["Quod"]\n\n[[lean_lib]]\nname = "Quod"\nsrcDir = "quod"\n'
        'globs = ["Quod.+"]\nrequiresModuleSystem = true\n')
    # The keys of a library in another order, with a narrower glob.
    narrowed = (
        'defaultTargets = ["Quod"]\n\n[[lean_lib]]\nname = "Quod"\nglobs = ["Quod.Datum.+"]\n'
        'srcDir = "quod"\nrequiresModuleSystem = true\n')
    if check_package(good) != ({"Quod": "quod"}, []):
        yield f"a package file is refused: {check_package(good)[1]}"
    for label, text in (
            ("a library that takes a part of its root", narrowed),
            ("a library with the module system disabled", good.replace("true", "false")),
            ("a repeated library", good + good[good.index("[[lean_lib]]"):]),
            ("a library that is no default target",
             good.replace('defaultTargets = ["Quod"]', "defaultTargets = []")),
            ("no library", ""), ("a file that is not TOML", "[[lean_lib")):
        if not check_package(text)[1]:
            yield f"not refused in the package file: {label}"


def published_test() -> Iterator[str]:
    """What `check_published_read` takes and what it refuses, on small graphs of public imports."""
    said = "QuodSchemes.Example.Published"
    goal, relation = "Demonstrandum.Statement.Published.Goal", "QuodSchemes.Example.Relation"
    passage = "Demonstrandum.Publication.Goal"
    listed = sorted(PUBLISHED_WITH_PROOFS)
    # Each generic module, the schemes that are listed with a proof, and a relation.
    around = {**dict.fromkeys([*PUBLISHED_SAID, relation], ()), **dict.fromkeys(listed, (passage,))}

    def refused(public: dict[str, tuple[str, ...]], but: tuple[str, ...] = ()) -> list[str]:
        """What is refused where these modules import these in public, and some others are not
        there."""
        whole = {module: targets for module, targets in {**around, **public}.items()
                 if module not in but}
        named = [target for targets in whole.values() for target in targets]
        return check_published_read({
            module: [Import(target, public=True) for target in whole.get(module, ())]
            for module in (*whole, *named)})

    if found := refused({said: (goal, relation)}):
        yield f"a published statement over its relation is refused: {found}"
    # A module of each layer that a published statement is not read against, by the table of the
    # layers, and a module of laws in a layer that it is read against. Then a proof of the theory
    # in a module of each name that is asked, and under one.
    proof = "Demonstrandum.Theory.Route"
    beside = [(f"a module of the layer '{layer(prefix + '.Example')}'", said, prefix + ".Example")
              for prefix, _ in PREFIXES if layer(prefix + ".Example") not in PUBLISHED_READ]
    for label, asked, target in (
            *beside,
            ("a law of the digest", said, "Quod.Bytes.Digest.Laws"),
            ("a law of a unit", said, "QuodLibrary.Example.Law"),
            ("a proof of the theory under a module `Published`", f"{said}.Part", proof),
            ("a proof of the theory in a module `Released`", "QuodSchemes.Example.Released", proof),
            *((f"the passage in {name}", name, passage) for name in PUBLISHED_SAID)):
        if not any(finding.startswith(f"{asked} imports {target} ")
                   for finding in refused({asked: (target,)})):
            yield f"not refused in a published statement: {label}"
    if not any(finding.startswith(f"{said} imports {proof} ")
               for finding in refused({said: (relation,), relation: (proof,)})):
        yield "not refused in a published statement: a proof through a module of the scheme"
    if not any(finding.startswith(f"{listed[0]} imports in public what")
               for finding in refused({listed[0]: (goal,)})):
        yield "a scheme that is listed without need is not refused"
    if not any(finding.startswith(f"{listed[0]} is listed")
               for finding in refused({}, but=(listed[0],))):
        yield "a listed scheme that is not there is not refused"


def self_test() -> list[str]:
    """What the rules do not refuse of their own cases, and what they refuse and are to take."""
    return [f"self-test: {failure}" for test in (
        table_test, imports_test, sources_test, statements_test, package_test, published_test)
        for failure in test()]


def main() -> int:
    if failures := self_test():
        print("\n".join(failures), file=sys.stderr)
        return 1
    libraries, findings = check_package((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    modules: Modules = {}
    for path in lean_sources():
        module, refusal = module_of(path, libraries)
        if module is None:
            findings.append(refusal)
            continue
        source = path.read_text(encoding="utf-8")
        words, modules[module] = header(source)
        findings += check_header(module, words)
        if module in AUDITS:
            findings += check_audit_command(module, tokenize(source))
        if module in PROOF_IMPORTS:
            findings += check_shown(module, tokenize(source))
    findings += check_modules(modules)
    if findings:
        print("\n".join(f"error: {finding}" for finding in findings), file=sys.stderr)
        return 1
    print(f"layers: {len(modules)} modules, imports and audit coverage checked")
    for root in STATEMENTS:
        read = reached(without_proofs(modules, PROOF_IMPORTS), root) & modules.keys()
        print(f"{root} reaches {len(read)} project modules, all in the permitted layers")
    for root in published_roots(modules):
        beside = ", proofs among them" if root in PUBLISHED_WITH_PROOFS else ""
        count = len(publicly_read(modules, root))
        print(f"{root} imports {count} project modules in public{beside}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
