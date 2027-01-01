"""The layers that the libraries are cut into, and the rules on which module imports which.

`check_layers.py` runs these rules on the sources. A layer imports the layers that its row of the
table names (`ALLOWED`) and no other, and each name in a row is of an import that a source has. So a
first import between two layers is refused until its layer is put in the row, and a name that no
import uses is refused until it is taken out; the refusal says which. The cut keeps what a statement
is read against small and apart from how it is proved:

- the data of code (`Quod.Datum`) imports no bytes, no digest, no linking and no description;
- the meaning of code imports no probability and none of the requirements;
- the meaning of a text (`Demonstrandum.Text`), beside which the tests put the code that the reader
  gives, imports the data, the meaning of code that is read and, of the reader, the parser with what
  the parser imports: it is said apart from what the reader does with the tree. No library imports
  it;
- what a goal states imports the data, the descriptions that its verifier and prover are
  generated from, the meaning that is read and the games, and nothing of the theory, the laws
  or the bridges;
- the rule by which an operation is asked of a hash, and what the hash answers
  (`Demonstrandum.Statement.Rule`), import the data, the canonical bytes of code and the meaning
  with its laws, and no game. They say how a program is run and not what a goal states, so no
  statement of a goal imports them;
- what is published of a scheme (`Demonstrandum.Statement.Published`) names a scheme's programs by
  digest, asks that the functions which its deployment names answer, and gives an instance its
  verdict, so it imports the canonical bytes and what a hash answers besides what a goal states, and
  nothing of the theory, the laws or the bridges. The rest of a scheme, its tests and those of the
  formal library import it; the statement of a goal, a bridge and a unit do not;
- the passage from the statement of a goal to what is published, and from the run of a game to the
  verdict of an instance (`Demonstrandum.Publication`), imports the bridges and what is published.
  The schemes, their tests and those of the formal library import it; what is published, a bridge
  and a unit do not;
- the tests of a unit reach neither of the two, through the tests of the formal library either: a
  unit is tried with no word of what is published;
- the theory imports the games and knows no code: of the data it reaches a key alone;
- the wrapper of a unit and the deployments that it makes lie in a module of their own, named
  `Wrapper` (the layer "unit, wrapper"): the goals of a scheme are stated at such a deployment, so
  a scheme's read layer imports it, and the unit's read layer does not. It imports what a statement
  does: of the bytes it reaches the writer of a natural alone, and it imports nothing of the codec,
  the laws, the theory or the bridges;
- the hearing and the acceptance of a description on its source (`Demonstrandum.Source`)
  import descriptions, the reading of code as a hearing and the theory, whose composition
  they are read as; of the other layers their laws, the schemes, which state their records through
  them, and the tests import them. Of the tests of the units those of an opening alone do
  (`QuodLibraryTests.Transport.Opening`), where the routes of a source around one are tried;
- the laws by which a description is followed and its soundness composed
  (`Demonstrandum.Source.Law`), and the same for values without their lengths
  (`Demonstrandum.Source.Unsized`), import the sources and what the formal library proves; the
  schemes and the tests import them, and no source does;
- no library imports its tests, and nothing but the tests imports a unit of the library or a scheme
  from outside the units and the schemes.

Beside the table:

- a module opens another privately (`import all`), itself or through a module that it opens, only
  where the list below says so, and the list says nothing beside;
- a module that a statement reads imports a law that only a proof in it is made with where another
  list says so, privately, and with every body that it says in public shown: Lean then refuses a
  type or a body that is written with the law, and the rules on what is read pass over the import.
  The list says nothing beside either;
- the generic statement and each approved scheme statement reach only the layers a
  reader must inspect. Of byte modules they may reach only the natural writer, and nothing of
  the codec;
- the approved statement reaches the generic statement and its chosen unit specifications;
- a published statement is read against what its module imports in public: the statement that a
  goal is published, the record of a scheme and the modules `Published` and `Released` of each
  scheme import in public, themselves or through a module, only the layers that a reader of the
  statement reads, and no law of the digest. A proof is imported in private. The schemes whose
  module imports its proofs in public are listed, and are refused on the list where they need no
  place there;
- the two proofs of the opened entry reach the same statement and neither imports the other;
- the axiom audits import every library module and invoke the check on the library roots;
- every Lean source lies under the root of a library of the package file, in that library's
  source folder, with a name below the root: a library takes the modules under its root, so a
  file elsewhere would be built by nothing and checked by nothing;
- the package file gives each library every module under its root and names every library as
  a default target, since the sandboxed check replays the default targets and no other;
- of the tests of the schemes the texts alone reach the frontend, the printer and the command line,
  through any number of imports: the module `Text` of a scheme or of a folder of `Support`, which
  compares what a text gives with its data, `Support.Units`, the units that these share, and
  `Support.WriteData`, the command that writes the data of a text. They import data and what a
  statement reads, and no proof. The module `Datum` of a folder of `Support` is the data of a text
  there, which the tests alone import;
- a command that writes the modules of data beside the texts below some roots reaches no module
  `Datum` of these roots, since it is run where one of them is damaged;
- the passage from what a text says of its code to the instance of its record
  (`Support.InstanceAsSaid`, and `Record.Said`, which uses it at each scheme that is published)
  imports both sides: the meaning of a text with the texts of the schemes, and the records with the
  schemes and their proofs. It reaches neither the printer nor the command line. No other test
  imports it, nor does a text;
- the command from a text to its theorems (`Support.Path`, which says what is proved of a text,
  `Support.Bound`, which gives the bound of a goal in numbers, `Support.RunPath`, which runs them,
  and the module `Path` of a scheme, which tests the first two at its text) imports what the texts
  do, what is published and the schemes with their proofs, and reaches nothing of the meaning of a
  text. It imports the published theorems of every scheme, since it finds no other, and nothing
  imports it. The commands that count the lines under these theorems (`Support.CountLines`) and the
  lines to read for them (`Support.CountLinesToRead`) take them from it, so they are of the same
  layer;
- a test module says by its place what it is of: it lies under the name of a folder or a
  module of the library that it tests, or under `Support`, which holds what tests share and
  is no test, or it is the test of what the libraries rest on.

A rule that one layer knows one module of another (the theory knows a key; the meaning knows
the bytes of a natural) is a rule on what a module reaches, through any number of imports, and
is checked so.

The rules read source text and build nothing. The libraries require the module system and take the
usual prelude. "The meaning imports none of the requirements" is the rule on what the meaning
writes: through the substrate it loads the free monad of the probability library.
"""

from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path
import tomllib

from sources import Import, ROOT, SOURCE_FOLDERS, Token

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
    ("Quod.Frontend", "frontend"),
    ("Quod.Printer", "printer"),
    ("Quod.Cli", "command line"),
    ("QuodTests", "tests of the compiler"),
    ("Demonstrandum.Substrate", "substrate"),
    ("Demonstrandum.Probability", "probability"),
    ("Demonstrandum.Game.Laws", "game laws"),
    ("Demonstrandum.Game", "games"),
    ("Demonstrandum.Semantics.Spec", "meaning, read"),
    ("Demonstrandum.Semantics", "meaning, laws"),
    ("Demonstrandum.Text", "meaning of a text"),
    ("Demonstrandum.Statement.Rule", "inputs of a hash"),
    ("Demonstrandum.Statement.Published", "published"),
    ("Demonstrandum.Statement", "statements"),
    ("Demonstrandum.Theory", "theory"),
    ("Demonstrandum.Bridge", "bridges"),
    ("Demonstrandum.Publication", "publication"),
    ("Demonstrandum.Source.Law", "sources, laws"),
    ("Demonstrandum.Source.Unsized", "sources, laws"),
    ("Demonstrandum.Source", "sources"),
    ("DemonstrandumTests", "tests of the formal library"),
    ("QuodLibraryTests.Transport.Opening", "tests of the units, openings"),
    ("QuodLibraryTests", "tests of the units"),
    ("QuodSchemesTests", "tests of the schemes"),
)

# The layer of the wrapper of a unit and the deployments that it makes.
WRAPPER = "unit, wrapper"
# The command from a text to its theorems imports what a text of a scheme does, and the theorems.
# Of the tests of the formal library it takes the list of what is published, to compare it with its
# own. The commands that count the lines under the theorems and the lines to read for them take the
# list of them from it.
COMMAND = "path"
COMMANDS = (
    ["Support", "Path"], ["Support", "Bound"], ["Support", "RunPath"], ["Support", "CountLines"],
    ["Support", "CountLinesToRead"])

# Layers that some rows have whole: of the data of code, its bytes and its descriptions; what a
# proof over code imports of the formal library; and the parts of a unit.
COMPILER = {"bytes", "datum", "description", "codec"}
FORMAL = {
    "requirement", "bytes", "datum", "meaning, laws", "statements", "theory, proofs", "bridges"}
UNIT = {"unit, data", WRAPPER, "unit, read", "unit"}

# What each layer imports, besides the toolchain. `requirement` is a module of a package that
# the manifest pins.
ALLOWED: dict[str, set[str]] = {
    "bytes": {"bytes"},
    "datum": {"datum"},
    "description": {"datum", "description"},
    "codec": {"bytes", "datum", "codec"},
    "frontend": {"datum", "description", "frontend"},
    "printer": {"datum", "description", "printer"},
    "command line": {"bytes", "datum", "frontend", "printer", "command line"},
    "tests of the compiler": COMPILER | {
        "frontend", "printer", "command line", "tests of the compiler"},
    "substrate": {"requirement"},
    "probability": {"requirement"},
    "games": {"requirement", "datum"},
    "game laws": {"games"},
    "meaning, read": {"bytes", "datum", "substrate", "meaning, read"},
    "meaning, laws": {"bytes", "datum", "description", "meaning, read", "meaning, laws"},
    "meaning of a text": {"datum", "frontend", "meaning, read"},
    "statements": {"datum", "description", "probability", "games", "meaning, read", "statements"},
    "inputs of a hash": {
        "bytes", "datum", "codec", "meaning, read", "meaning, laws", "inputs of a hash"},
    "published": {"codec", "statements", "inputs of a hash", "published"},
    "theory, definitions": {"requirement", "probability", "games", "theory, definitions"},
    "theory, proofs": {"requirement", "games", "theory, definitions", "theory, proofs"},
    "bridges": FORMAL | {
        "description", "substrate", "game laws", "meaning, read", "theory, definitions"},
    "publication": {"published", "bridges", "publication"},
    "sources": {"description", "theory, proofs", "bridges", "sources"},
    "sources, laws": {
        "description", "meaning, laws", "theory, proofs", "bridges", "sources", "sources, laws"},
    "tests of the formal library": COMPILER | FORMAL | {
        "frontend", "printer", "command line", "tests of the compiler", "substrate", "probability",
        "games", "game laws", "meaning, read", "meaning of a text", "inputs of a hash", "published",
        "theory, definitions", "publication", "sources", "sources, laws",
        "tests of the formal library"},
    "unit, data": {"datum", "description", "unit, data"},
    WRAPPER: {"datum", "meaning, read", "statements", "unit, data", WRAPPER},
    "unit, read": {"requirement", "meaning, read", "statements", "unit, data", "unit, read"},
    "unit": FORMAL | UNIT,
    "scheme, data": {"description"},
    "scheme, read": {
        "requirement", "datum", "statements", "unit, data", WRAPPER, "unit, read", "scheme, data"},
    "scheme of a record": {
        "requirement", "description", "meaning, laws", "published", "bridges", "publication",
        "sources", "sources, laws", "unit, data", "unit", "scheme of a record"},
    "scheme": FORMAL | UNIT | {
        "published", "publication", "sources", "sources, laws", "scheme of a record",
        "scheme, data", "scheme, read", "scheme"},
    "tests of the units": FORMAL | UNIT | {
        "meaning, read", "theory, definitions", "tests of the formal library",
        "tests of the units", "tests of the units, openings"},
    "tests of the units, openings": UNIT | {
        "datum", "description", "meaning, read", "meaning, laws", "statements", "theory, proofs",
        "bridges", "sources", "tests of the formal library", "tests of the units",
        "tests of the units, openings"},
    "tests of the schemes, data": {"description"},
    "tests of the schemes": COMPILER | {
        "requirement", "tests of the compiler", "meaning, read", "meaning, laws", "statements",
        "inputs of a hash", "published", "bridges", "publication", "sources", "sources, laws",
        "tests of the formal library", WRAPPER, "unit", "tests of the units",
        "tests of the units, openings", "scheme, data", "scheme, read", "scheme of a record",
        "scheme", "tests of the schemes, data", "tests of the schemes"},
    "texts of the schemes": {
        "description", "frontend", "command line", "tests of the compiler", "meaning of a text",
        "tests of the formal library", "unit, data", "scheme, data", "scheme, read",
        "tests of the schemes, data", "texts of the schemes"},
    "texts and instances": {
        "tests of the compiler", "meaning, laws", "meaning of a text", "scheme of a record",
        "scheme", "texts of the schemes", "texts and instances"},
    COMMAND: {
        "datum", "codec", "frontend", "command line", "tests of the compiler", "published",
        "publication", "tests of the formal library", WRAPPER, "unit", "scheme",
        "texts of the schemes", COMMAND},
}

# Of a layer, the modules that a module of the layer named before it reaches, through any
# number of imports: the games and the theory know a key and no code; the meaning that is read and
# the wrapper of a unit know one writer of bytes; the laws of the meaning and the bridges know it
# with its laws; the meaning of a text knows the parser and nothing that comes after it; the text of
# a scheme knows of the laws of the meaning those by which code and a text are compared at every
# static natural, of two loops and of sums and products of sizes, and of the tests of the formal
# library the tactics that compare the two by them, with the laws of a call; the tests of a unit
# know nothing of what is published; the tests of a scheme that are of no text know nothing of what
# reads and prints one; what is said of the instance of a record knows nothing of what prints the
# data of a text.
NATURAL = "Quod.Bytes.Natural"
PARSER = frozenset(f"Quod.Frontend.{name}" for name in (
    "Token", "Tree", "Tokens", "Refusal", "Text", "Parse"))
TACTICS = frozenset(f"DemonstrandumTests.Support.{name}" for name in (
    "TextLines", "TextCalls", "KernelCases", "KernelCases.Calls", "KernelCases.Computed",
    "KernelCases.Forms", "KernelCases.Numbers", "KernelCases.Sides", "KernelCases.Stops"))
ONLY: dict[tuple[str, str], frozenset[str]] = {
    (WRAPPER, "bytes"): frozenset({NATURAL}),
    ("games", "datum"): frozenset({"Quod.Datum.Key"}),
    ("game laws", "datum"): frozenset({"Quod.Datum.Key"}),
    ("theory, definitions", "datum"): frozenset({"Quod.Datum.Key"}),
    ("theory, proofs", "datum"): frozenset({"Quod.Datum.Key"}),
    ("meaning, read", "bytes"): frozenset({NATURAL}),
    ("scheme, read", "bytes"): frozenset({NATURAL}),
    ("meaning, laws", "bytes"): frozenset({NATURAL, NATURAL + ".Laws"}),
    ("bridges", "bytes"): frozenset({NATURAL, NATURAL + ".Laws"}),
    ("meaning of a text", "bytes"): frozenset({NATURAL}),
    ("meaning of a text", "frontend"): PARSER,
    ("texts of the schemes", "meaning, laws"): frozenset({
        "Demonstrandum.Semantics.Loops", "Demonstrandum.Semantics.Types.Size"}),
    ("texts of the schemes", "tests of the formal library"): TACTICS,
    (COMMAND, "meaning of a text"): frozenset(),
    ("texts and instances", "printer"): frozenset(),
    ("texts and instances", "command line"): frozenset(),
    ("tests of the units", "published"): frozenset(),
    ("tests of the units", "publication"): frozenset(),
    ("tests of the units, openings", "published"): frozenset(),
    ("tests of the units, openings", "publication"): frozenset(),
    ("tests of the schemes", "frontend"): frozenset(),
    ("tests of the schemes", "printer"): frozenset(),
    ("tests of the schemes", "command line"): frozenset(),
}

# The commands that write the modules of data beside texts, each with the roots of these modules.
WRITERS = {
    "QuodTests.Cli.WriteData": ("QuodTests",),
    "QuodSchemesTests.Support.WriteData": ("QuodSchemes", "QuodSchemesTests"),
}

# The modules that open another privately, each with what it opens. An opening shows the whole of a
# module, so a row stands for a module and for no declaration of it. It shows the whole of what that
# module opens too, so a row has both.
PRIVATE_OPENINGS: dict[str, frozenset[str]] = {
    "Quod.Bytes.Digest.Laws": frozenset({"Quod.Bytes.Digest"}),
}

# The modules that a statement reads, or that the text of a scheme reaches, and that import a law
# for a proof alone, each with the laws. A definition of such a module holds a proof, as a library
# does that its vocabulary is one with readers, or a theorem has one, as that a call of checked code
# gives a value of its type. The import is private, so no type and no body that another module sees
# is written with it, and the module hides no body (`check_shown`).
PROOF_IMPORTS: dict[str, frozenset[str]] = {
    "Demonstrandum.Statement.Catalogue": frozenset({"Demonstrandum.Semantics.Function"}),
    "DemonstrandumTests.Support.TextCalls": frozenset({
        "Demonstrandum.Semantics.Checked.Law", "Demonstrandum.Semantics.Checked.Reads",
        "Demonstrandum.Semantics.Checked.Safe", "Demonstrandum.Semantics.Least"}),
    "QuodLibrary.Digest.Spec.Supplied": frozenset({"QuodLibrary.Digest.Format"}),
    "QuodSchemes.OpenedEntry.Spec": frozenset({"Demonstrandum.Semantics.Function"}),
}

# An approved typed goal reads the generic games and its own inputs.
READ = frozenset({
    "datum", "description", "substrate", "probability", "games", "meaning, read", "statements",
    "unit, data", WRAPPER, "unit, read", "scheme, data", "scheme, read",
})
STATEMENT = "Demonstrandum.Statement.GoalStatement"
APPROVED = {
    "QuodSchemes.Schnorr.Spec": frozenset({
        STATEMENT, "Demonstrandum.Statement.Assembly.Goal", "QuodSchemes.Schnorr.Datum",
        "QuodLibrary.Arithmetic.Datum", "QuodLibrary.Arithmetic.Spec",
        "QuodLibrary.Group.Datum", "QuodLibrary.Group.Spec",
        "QuodLibrary.MessageHash.Datum", "QuodLibrary.MessageHash.Spec",
    }),
    "QuodSchemes.OpenedEntry.Spec": frozenset({
        STATEMENT, "Demonstrandum.Statement.Assembly.Goal", "QuodSchemes.OpenedEntry.Datum",
        "QuodLibrary.Arguments.Datum",
        "QuodLibrary.Transport.Datum", "QuodLibrary.Transport.Wrapper",
        "QuodLibrary.Transport.Spec", "QuodLibrary.Transport.Opening.Datum",
        "QuodLibrary.Transport.Opening.Wrapper",
        "QuodLibrary.Commitment.Datum", "QuodLibrary.Digest.Datum", "QuodLibrary.Digest.Spec",
        "QuodLibrary.Digest.Spec.Supplied", "QuodLibrary.HashTree.Datum",
        "QuodLibrary.HashTree.Prover.Datum", "QuodLibrary.HashTree.Spec",
    }),
}
STATEMENTS = {STATEMENT: frozenset(), **APPROVED}
# The last names of the modules of a scheme that have what is published of it. `Released` has it at
# the digests of a release, where `Published` has it at every size.
PUBLISHED_IN = ("Published", "Released")
# What is said in public of a published goal: the statement that a goal is published, the record of
# a scheme, and the modules of `PUBLISHED_IN`, which `published_roots` adds.
PUBLISHED_SAID = ("Demonstrandum.Statement.Published", "Demonstrandum.Statement.Published.Goal",
                  "QuodSchemes.Record")
# The layers that these import in public, themselves or through a module: nothing of the theory, of
# the sources, of the bridges, of the laws of the meaning or of the passage to what is published.
# The layers of the units and of the schemes are permitted whole, so a module of proofs there is
# taken unless its last name says that it is one of laws. A library outside the project is not
# asked.
PUBLISHED_READ = READ | frozenset({
    "bytes", "codec", "inputs of a hash", "published", "unit", "scheme", "scheme of a record",
})
# The last name of a module of laws. One in a permitted layer is refused all the same: a proof
# imports it, and no published statement does in public.
PUBLISHED_LAWS = frozenset({"Law", "Laws"})
# The schemes whose module `Published` imports its proofs in public: the passage to what is
# published, and an instance over an installation, which imports the theory and the bridges. So it
# is read against more than `PUBLISHED_READ`. A scheme is taken off this list once nothing of
# another layer is among what its module imports in public. The check refuses one that stands here
# without need.
PUBLISHED_WITH_PROOFS = frozenset({"QuodSchemes.OpenedEntry.Published"})
# Check independence wherever the two proofs are meant to stand separately.
INDEPENDENT_PROOFS = {
    "QuodSchemes.OpenedEntry.Spec": (
        "QuodSchemes.OpenedEntry.Soundness", "QuodSchemes.OpenedEntry.Prover"),
}
# The module that lists the published theorems for the command from a text to them.
THEOREMS = "QuodSchemesTests.Support.Path"
# The audits of what the libraries rest on, each with the roots of the libraries that it is of.
AUDITS = {
    "DemonstrandumTests.Axioms": ("Quod", "Demonstrandum"),
    "QuodLibraryTests.Axioms": ("QuodLibrary",),
    "QuodSchemesTests.Axioms": ("QuodSchemes",),
}

# What each module of the sources imports, by its name.
Modules = dict[str, list[Import]]


def layer(module: str) -> str:
    """The layer of a module by its name."""
    parts = module.split(".")
    if parts[0] in TOOLCHAIN:
        return "toolchain"
    if parts[0] in ("QuodLibrary", "QuodSchemes"):
        kind = "unit" if parts[0] == "QuodLibrary" else "scheme"
        if parts[:2] == ["QuodSchemes", "Record"]:
            return "scheme of a record"
        if kind == "unit" and len(parts) > 2 and parts[-1] == "Wrapper":
            return WRAPPER
        if "Spec" in parts[2:]:
            return f"{kind}, read"
        return f"{kind}, data" if parts[-1] == "Datum" else kind
    if parts[0] == "QuodSchemesTests":
        if parts[1:] in COMMANDS or parts[2:] == ["Path"]:
            return COMMAND
        if parts[1:] in (["Support", "InstanceAsSaid"], ["Record", "Said"]):
            return "texts and instances"
        shared = parts[1:2] == ["Support"]
        if shared and parts[-1] == "Datum":
            return "tests of the schemes, data"
        place = 3 if shared else 2
        if (parts[1:] in (["Support", "Units"], ["Support", "WriteData"])
                or parts[place:place + 1] == ["Text"]):
            return "texts of the schemes"
    for prefix, name in PREFIXES:
        if module == prefix or module.startswith(prefix + "."):
            if name == "theory":
                definition = len(parts) == 3 or parts[-1] == "Build"
                return "theory, definitions" if definition else "theory, proofs"
            return name
    return "requirement"


# --------------------------------------------------------------------------------- what is refused

def check_header(module: str, words: list[str]) -> list[str]:
    """The words before the imports of a source are those that the module system takes, as the
    package requires it."""
    if "module" not in words:
        return [f"{module}: the module system requires a leading 'module' command"]
    return [f"{module}: 'prelude' in its header"] if "prelude" in words else []


def check_imports(modules: Modules) -> list[str]:
    """What the table refuses, and what a module reaches of a layer that it knows in part."""
    findings: list[str] = []
    for module in sorted(modules):
        own = layer(module)
        if own not in ALLOWED:
            findings.append(f"{module}: no layer of the table has a module of this name")
            continue
        for target, *_ in modules[module]:
            other = layer(target)
            if other != "toolchain" and other not in ALLOWED[own]:
                findings.append(
                    f"{module} ({own}) imports {target} ({other}), which its layer does not: "
                    f"the row of '{own}' in the table has no '{other}'")
        rules = {other: only for (layer_, other), only in ONLY.items() if layer_ == own}
        if not rules:
            continue
        for target in sorted(reached(modules, module) - {module}):
            only = rules.get(layer(target))
            if only is not None and target not in only:
                known = f"{' and '.join(sorted(only))} alone" if only else "nothing"
                findings.append(
                    f"{module} ({own}) reaches {target}; of the layer '{layer(target)}' it "
                    f"reaches {known}")
    return findings


def check_table(modules: Modules, table: dict[str, set[str]]) -> list[str]:
    """Each layer of the table has a module, and each name in a row is of a layer that a module of
    the row's layer imports."""
    used = {(layer(module), layer(target)) for module in modules for target, *_ in modules[module]}
    layers = {layer(module) for module in modules}
    return [
        f"the table: no module is of the layer '{own}', so its row is to be taken out"
        for own in table if own not in layers
    ] + [
        f"the table: no module of '{own}' imports one of '{other}', so '{other}' is to be taken "
        f"out of the row of '{own}'"
        for own, row in table.items() if own in layers
        for other in sorted(row) if (own, other) not in used]


def reached(modules: Modules, start: str) -> set[str]:
    """The modules that `start` reaches through imports, itself among them."""
    seen = {start}
    stack = [start]
    while stack:
        for target, *_ in modules.get(stack.pop(), []):
            if target not in seen:
                seen.add(target)
                stack.append(target)
    return seen


def check_writers(modules: Modules) -> list[str]:
    """A command that writes modules of data is built where one of them is damaged."""
    return [
        f"{writer} reaches {module}, a module of data that it writes"
        for writer, roots in WRITERS.items() for module in sorted(reached(modules, writer))
        if module.split(".")[0] in roots and module.split(".")[-1] == "Datum"]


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


def check_statement(
        modules: Modules, root: str, required: frozenset[str] = frozenset()) -> list[str]:
    """Check the entire import closure, including the concrete unit specifications."""
    if root not in modules:
        return [f"{root}: the statement of a goal is not among the sources"]
    visible = reached(modules, root)
    findings = [
        f"{root}: the statement does not reach {name}"
        for name in sorted(required - (visible & modules.keys()))]
    for module in sorted(visible):
        own = layer(module)
        if own in ("unit, read", "unit, data", WRAPPER, "scheme, read", "scheme, data"):
            if module != root and module not in required:
                findings.append(f"{root} reaches an unlisted unit or scheme module {module}")
        if own in ("toolchain", "requirement") or own in READ or module == NATURAL:
            continue
        findings.append(f"{root} reaches {module} ({own}), which is not read")
    return findings


def check_scheme_roots(modules: Iterable[str], approved: dict[str, frozenset[str]]) -> list[str]:
    """Every scheme specification, including its parts, belongs to a checked closure."""
    audited = set(approved).union(*approved.values())
    return [
        f"{module}: no import audit for this scheme statement"
        for module in sorted(modules) if layer(module) == "scheme, read" and module not in audited]


def check_proofs(modules: Modules, statement: str, proofs: tuple[str, ...]) -> list[str]:
    """Each independent proof reaches the selected statement without using its peers."""
    findings = []
    for proof in proofs:
        visible = reached(modules, proof)
        if statement not in visible:
            findings.append(f"{proof} does not reach {statement}")
        for other in proofs:
            if other != proof and other in visible:
                findings.append(f"{proof} reaches {other} through its imports")
    return findings


def check_openings(modules: Modules, listed: dict[str, frozenset[str]]) -> list[str]:
    """The row of a module has what it opens privately, itself or through one that it opens."""
    private = {
        module: [one for one in imports if one.opened] for module, imports in modules.items()}
    findings: list[str] = []
    for module in sorted(private.keys() | listed.keys()):
        opened = reached(private, module) - {module}
        row = listed.get(module, frozenset())
        findings += [
            f"{module}: opens {target} privately and is not listed as doing so"
            for target in sorted(opened - row)]
        findings += [
            f"{module}: is listed as opening {target} privately and does not"
            for target in sorted(row - opened)]
        if module in listed and not row:
            findings.append(f"{module}: is listed as opening no module")
    return findings


def without_proofs(modules: Modules, listed: dict[str, frozenset[str]]) -> Modules:
    """What the modules import but for what is listed as imported for a proof alone."""
    return {
        module: [one for one in imports if one.module not in listed.get(module, frozenset())]
        for module, imports in modules.items()}


def check_proof_imports(modules: Modules, listed: dict[str, frozenset[str]]) -> list[str]:
    """The row of a module has what it imports for a proof alone, and none of it publicly."""
    findings: list[str] = []
    for module in sorted(listed):
        imports = modules.get(module, [])
        findings += [
            f"{module}: is listed as importing {target} for a proof and does not"
            for target in sorted(listed[module] - {one.module for one in imports})]
        findings += [
            f"{module}: imports {target} for a proof and publicly"
            for target in sorted(listed[module] & {one.module for one in imports if one.public})]
        if not listed[module]:
            findings.append(f"{module}: is listed as importing no module for a proof")
    return findings


def check_shown(module: str, tokens: list[Token]) -> list[str]:
    """A module shows every body that it says in public. Lean refuses a private import in a body
    that is shown, and takes it in one that is hidden."""
    texts = [token.text for token in tokens]
    findings = [
        f"{module}:{token.line}: imports a law for a proof and hides a body"
        for token in tokens if token.text == "no_expose"]
    findings += [
        f"{module}:{token.line}: imports a law for a proof and says something in public that need "
        "not show its body"
        for idx, token in enumerate(tokens)
        if token.text == "public" and texts[idx + 1:idx + 2] not in (["import"], ["meta"])
        and texts[max(idx - 4, 0):idx] != ["@", "[", "expose", "]"]]
    return findings


def check_coverage(modules: Modules) -> list[str]:
    """Each import of a module of the repository names a source, and each module of a library is
    directly visible to the axiom audit of the library."""
    local = {root for roots in SOURCE_FOLDERS.values() for root in roots}
    findings = [
        f"{source}: no source for local import {target}"
        for source, imports in modules.items() for target, *_ in imports
        if target.split(".")[0] in local and target not in modules]
    for audit, roots in AUDITS.items():
        covered = {one.module for one in modules.get(audit, [])}
        findings += [
            f"{audit} does not cover {module}"
            for module in sorted(modules)
            if module.split(".")[0] in roots and module not in covered]
    return findings


def check_theorems(modules: Modules) -> list[str]:
    """The command from a text to its theorems imports the published theorems of every scheme."""
    covered = {one.module for one in modules.get(THEOREMS, [])}
    return [
        f"{THEOREMS} does not import {module}, so it finds no theorem of it"
        for module in sorted(modules)
        if module.startswith("QuodSchemes.") and module.rsplit(".", 1)[-1] in PUBLISHED_IN
        and module not in covered]


def published_modules(modules: Iterable[str]) -> list[str]:
    """The modules that have what is published of a scheme: each that has a name of `PUBLISHED_IN`
    or lies under one. A published theorem in a module of another name is not found here."""
    return sorted(
        module for module in modules
        if module.startswith("QuodSchemes.") and set(PUBLISHED_IN) & set(module.split(".")[2:]))


def published_roots(modules: Iterable[str]) -> list[str]:
    """The modules that say a published goal in public: the generic ones, and those of the
    schemes."""
    return [*PUBLISHED_SAID, *published_modules(modules)]


def publicly_read(modules: Modules, root: str) -> set[str]:
    """The project modules that a module imports in public, itself or through a module."""
    public = {module: [one for one in imports if one.public] for module, imports in modules.items()}
    return (reached(public, root) - {root}) & modules.keys()


def check_published_read(modules: Modules) -> list[str]:
    """What a module of published statements imports in public is of the layers of `PUBLISHED_READ`
    and has no module of laws by its name (`PUBLISHED_LAWS`), so nothing of the theory, of the
    sources, of the bridges or of the passage to what is published stands among it. What a statement
    mentions is not asked here: Lean and the audit of the published theorems bound it. A scheme
    whose module imports its proofs in public is listed, and is refused on the list where it needs
    no place there."""
    findings: list[str] = []
    for root in published_roots(modules):
        if root not in modules:
            findings.append(f"{root} says what is published and is not among the sources")
            continue
        beside = sorted(
            f"{target} ({layer(target)})" for target in publicly_read(modules, root)
            if layer(target) not in PUBLISHED_READ
            or target.rsplit(".", 1)[-1] in PUBLISHED_LAWS)
        if root in PUBLISHED_WITH_PROOFS:
            if not beside:
                findings.append(
                    f"{root} imports in public what a published statement is read against and "
                    "nothing else, so it is to be taken off the list of schemes that import "
                    "proofs in public")
        else:
            findings += [
                f"{root} imports {target} in public, itself or through a module, and a published "
                "statement is not read against it" for target in beside]
    absent = sorted(PUBLISHED_WITH_PROOFS - set(published_roots(modules)))
    return findings + [
        f"{module} is listed as a scheme that imports proofs in public and is no module of what a "
        "scheme publishes" for module in absent]


def check_modules(modules: Modules) -> list[str]:
    """Every rule on what the sources import, with the lists of this module."""
    read = without_proofs(modules, PROOF_IMPORTS)
    findings = check_imports(read) + check_table(read, ALLOWED)
    findings += check_openings(modules, PRIVATE_OPENINGS)
    findings += check_proof_imports(modules, PROOF_IMPORTS)
    findings += check_writers(modules)
    findings += check_coverage(modules) + check_scheme_roots(modules, APPROVED)
    findings += check_theorems(modules)
    for statement, proofs in INDEPENDENT_PROOFS.items():
        findings += check_proofs(modules, statement, proofs)
    for root, required in STATEMENTS.items():
        findings += check_statement(read, root, required)
    return findings + check_published_read(modules) + check_tests(modules)


def check_audit_command(module: str, tokens: list[Token]) -> list[str]:
    """Imports alone do not make an audit run. Check the actual library roots."""
    missing = set(AUDITS[module])
    for i, token in enumerate(tokens):
        if token.kind != "CMD" or token.text != "#rests_on_holes":
            continue
        for j in range(i + 1, len(tokens)):
            name = tokens[j]
            if name.kind != "IDENT" or name.text not in AUDITS[module]:
                break
            # Asking about one submodule does not cover the library.
            if j + 1 < len(tokens) and tokens[j + 1].text == ".":
                break
            missing.discard(name.text)
    return [f"{module}: missing #rests_on_holes for {root}" for root in sorted(missing)]


# ---------------------------------------------------------------------- the modules of the package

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
    if any("." in part for part in parts[1:]):
        return None, f"{rel}: a module path must have one directory per name component"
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
        if name in libraries:
            findings.append(f"lakefile.toml: duplicate library {name}")
        libraries[name] = folder
        if library.get("requiresModuleSystem") is not True:
            findings.append(f"lakefile.toml: the library {name} must require the module system")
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
