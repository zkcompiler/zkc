#!/usr/bin/env python3
"""Check which module imports which, and that every Lean source is a module of a library.

The libraries are cut into layers, and a layer imports the layers that the table below names
and no other. The cut keeps what a statement is read against small and apart from how it is
proved:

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
- the theory imports the games and, of the data, a key alone: it knows no code;
- the wrapper of a unit and the deployments that it makes lie in a module of their own, named
  `Wrapper` (the layer "unit, wrapper"): the goals of a scheme are stated at such a deployment, so
  a scheme's read layer imports it, and the unit's read layer does not. It imports what a statement
  does: of the bytes it reaches the writer of a natural alone, and it imports nothing of the codec,
  the laws, the theory or the bridges;
- the rest of a unit of the library imports the canonical bytes of code (`Quod.Codec`) besides
  what the formal library imports;
- the hearing and the acceptance of a description on its source (`Demonstrandum.Source`)
  import descriptions, the reading of code as a hearing and the theory, whose composition
  they are read as; of the other layers their laws, the schemes, which state their records through
  them, and the tests import them. Of the tests of the units those of an opening alone do
  (`QuodLibraryTests.Transport.Opening`), where the routes of a source around one are tried;
- the laws by which a description is followed and its soundness composed
  (`Demonstrandum.Source.Law`), and the same for values without their lengths
  (`Demonstrandum.Source.Unsized`), import the sources and what the formal library imports; the
  schemes and the tests import them, and no source does;
- no library imports its tests, and nothing imports a unit of the library or a scheme but
  another of them.

Additional rules for imports and coverage

- a module opens another privately (`import all`), itself or through a module that it opens, only
  where the list below says so, and the list says nothing beside;
- a module that a statement reads imports a law that only a proof in it is made with where another
  list says so, privately, and with every body that it says in public shown: Lean then refuses a type
  or a body that is written with the law, and the rules on what is read pass over the import. The
  list says nothing beside either;
- the generic statement and each approved scheme statement reach only the layers a
  reader must inspect. Of byte modules they may reach only the natural writer, and nothing of
  the codec;
- the approved statement reaches the generic statement and its chosen unit specifications.
- a published statement is read against what its module imports in public: the statement that a
  goal is published, the record of a scheme and the modules `Published` and `Released` of each
  scheme import in public, themselves or through a module, only the layers that a reader of the
  statement reads, and no law of the digest. A proof is imported in private. The schemes whose
  module imports its proofs in public are listed, and are refused on the list where they need no
  place there.
- the two proofs of the opened entry reach the same statement and neither imports the other.
- the axiom audits import every library module and invoke the check on the library roots.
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

It reads source text and builds nothing. The libraries require the module system and take
the usual prelude. "The meaning imports none of the requirements" is the rule on what the meaning writes:
through the substrate it loads the free monad of the probability library. Before it reads the
tree it runs its own cases, so a rule that stopped refusing fails the check.
"""

from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path
import sys
import tomllib

from check_lean_hygiene import ROOT, Token, lean_sources, tokenize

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
    ("Demonstrandum.Construction", "constructions"),
    ("Demonstrandum.Bridge", "bridges"),
    ("Demonstrandum.Publication", "publication"),
    ("Demonstrandum.Source.Law", "sources, laws"),
    ("Demonstrandum.Source.Unsized", "sources, laws"),
    ("Demonstrandum.Source", "sources"),
    ("Demonstrandum.Derive", "metaprogram"),
    ("Demonstrandum.Gate", "gate"),
    ("DemonstrandumTests", "tests of the formal library"),
    ("QuodLibraryTests.Transport.Opening", "tests of the units, openings"),
    ("QuodLibraryTests", "tests of the units"),
    ("QuodSchemesTests", "tests of the schemes"),
)

COMPILER = frozenset({"bytes", "datum", "description", "codec"})
BASE = frozenset({"substrate", "probability", "games"})
FORMAL = COMPILER - {"codec"} | BASE | frozenset({
    "meaning, read", "meaning, laws", "statements", "theory, definitions", "theory, proofs",
    "constructions", "bridges", "game laws", "requirement",
})

# What each layer imports, besides the toolchain. `requirement` is a module of a package that
# the manifest pins.
ALLOWED: dict[str, frozenset[str]] = {
    "bytes": frozenset({"bytes"}),
    "datum": frozenset({"datum"}),
    "description": frozenset({"datum", "description"}),
    "codec": frozenset({"bytes", "datum", "description", "codec"}),
    "frontend": COMPILER | {"frontend"},
    "printer": COMPILER | {"printer"},
    "command line": COMPILER | {"frontend", "printer", "command line"},
    "tests of the compiler": COMPILER | {"frontend", "printer", "command line", "tests of the compiler"},
    "substrate": frozenset({"substrate", "requirement"}),
    "probability": frozenset({"substrate", "probability", "requirement"}),
    "games": frozenset({"datum", "substrate", "probability", "games", "requirement"}),
    "game laws": BASE | {"datum", "game laws", "requirement"},
    "meaning, read": frozenset({"datum", "bytes", "substrate", "meaning, read"}),
    "meaning, laws": frozenset({
        "datum", "description", "bytes", "substrate", "meaning, read", "meaning, laws"}),
    "meaning of a text": frozenset({"datum", "frontend", "meaning, read", "meaning of a text"}),
    "statements": frozenset({"datum", "description", "meaning, read", "statements"}) | BASE,
    "inputs of a hash": frozenset({
        "datum", "bytes", "codec", "meaning, read", "meaning, laws", "inputs of a hash"}),
    "published": frozenset({
        "datum", "bytes", "codec", "meaning, read", "statements", "inputs of a hash",
        "published"}) | BASE,
    "theory, definitions": frozenset({"datum", "theory, definitions", "requirement"}) | BASE,
    "theory, proofs": frozenset({
        "datum", "theory, definitions", "theory, proofs", "requirement"}) | BASE,
    "constructions": frozenset({
        "datum", "meaning, read", "statements", "theory, definitions", "constructions",
        "requirement"}) | BASE,
    "bridges": FORMAL,
    "publication": frozenset({"bridges", "published", "publication"}),
    "sources": frozenset({
        "description", "theory, definitions", "theory, proofs", "bridges", "sources"}),
    "sources, laws": FORMAL | {"sources", "sources, laws"},
    "metaprogram": COMPILER | frozenset({
        "substrate", "meaning, read", "meaning, laws", "metaprogram"}),
    "gate": COMPILER | BASE | {"meaning, read", "statements", "gate"},
    "tests of the formal library": FORMAL | {
        "codec", "frontend", "printer", "command line", "metaprogram", "gate", "inputs of a hash",
        "published", "publication", "sources", "sources, laws", "meaning of a text",
        "tests of the compiler", "tests of the formal library"},
    "unit, data": frozenset({"datum", "description", "unit, data"}),
    "unit, wrapper": frozenset({
        "datum", "meaning, read", "statements", "unit, data", "unit, wrapper",
        "requirement"}) | BASE,
    "unit, read": frozenset({
        "datum", "meaning, read", "statements", "unit, data", "unit, read",
        "requirement"}) | BASE,
    "unit": FORMAL | {"metaprogram", "unit, data", "unit, wrapper", "unit, read", "unit"},
    "scheme, data": frozenset({"datum", "description", "unit, data", "scheme, data"}),
    "scheme, read": frozenset({
        "datum", "description", "meaning, read", "statements", "unit, data", "unit, wrapper",
        "unit, read", "scheme, data", "scheme, read", "requirement"}) | BASE,
    "challenge": frozenset({
        "datum", "bytes", "meaning, read", "statements", "unit, data", "unit, read",
        "constructions", "requirement"}) | BASE,
    "scheme of a record": FORMAL | {
        "published", "publication", "sources", "sources, laws", "unit, data", "unit, wrapper",
        "unit, read", "unit", "scheme of a record"},
    "scheme": FORMAL | {
        "metaprogram", "published", "publication", "sources", "sources, laws", "unit, data",
        "unit, wrapper", "unit, read", "unit", "scheme of a record", "scheme, data",
        "scheme, read", "scheme"},
    "tests of the units": FORMAL | {
        "metaprogram", "unit, data", "unit, wrapper", "unit, read", "unit",
        "tests of the formal library", "tests of the units", "tests of the units, openings"},
    "tests of the units, openings": FORMAL | {
        "metaprogram", "sources", "unit, data", "unit, wrapper", "unit, read", "unit",
        "tests of the formal library", "tests of the units", "tests of the units, openings"},
    "tests of the schemes, data": frozenset({"datum", "description"}),
    "tests of the schemes": FORMAL | {
        "codec", "metaprogram", "inputs of a hash", "published", "publication", "sources",
        "sources, laws",
        "unit, data", "unit, wrapper", "unit, read", "unit", "scheme, data", "scheme, read",
        "challenge", "scheme of a record", "scheme", "tests of the compiler",
        "tests of the formal library",
        "tests of the units", "tests of the units, openings",
        "tests of the schemes, data",
        "tests of the schemes"},
    "texts of the schemes": frozenset({
        "datum", "description", "frontend", "command line", "meaning, read", "meaning, laws",
        "meaning of a text", "unit, data", "scheme, data", "scheme, read", "tests of the compiler",
        "tests of the schemes, data",
        "texts of the schemes"}),
    "texts and instances": frozenset({
        "meaning, laws", "meaning of a text", "scheme of a record", "scheme",
        "tests of the compiler", "tests of the schemes", "texts of the schemes",
        "texts and instances"}),
}

# The command from a text to its theorems imports what a text of a scheme does, and the theorems.
# Of the tests of the formal library it takes the list of what is published, to compare it with its
# own. The commands that count the lines under the theorems and the lines to read for them take the
# list of them from it.
COMMAND = "path"
COMMANDS = (
    ["Support", "Path"], ["Support", "Bound"], ["Support", "RunPath"], ["Support", "CountLines"],
    ["Support", "CountLinesToRead"])
ALLOWED[COMMAND] = (
    ALLOWED["texts of the schemes"] | ALLOWED["published"] | ALLOWED["scheme"]
    | {"tests of the formal library", COMMAND})

# The layer of the wrapper of a unit and the deployments that it makes.
WRAPPER = "unit, wrapper"

# Of a layer, the modules that a module of the layer named beside it reaches, through any
# number of imports: the games and the theory know a key and no code; the meaning that is read,
# the wrapper of a unit and a challenge know one writer of bytes; the laws of the meaning and the
# bridges know it with its laws; the meaning of a text knows the parser and nothing that comes after
# it; the text of a scheme knows of the laws of the meaning those by which code and a text are
# compared at every static natural, of two loops and of sums and products of sizes; the tests of a
# unit know nothing of what is published; the tests of a scheme that are of no text know nothing of
# what reads and prints one; what is said of the instance of a record knows nothing of what prints
# the data of a text.
NATURAL = "Quod.Bytes.Natural"
PARSER = frozenset(f"Quod.Frontend.{name}" for name in (
    "Token", "Tree", "Tokens", "Refusal", "Text", "Parse"))
ONLY: dict[tuple[str, str], frozenset[str]] = {
    (WRAPPER, "bytes"): frozenset({NATURAL}),
    ("games", "datum"): frozenset({"Quod.Datum.Key"}),
    ("game laws", "datum"): frozenset({"Quod.Datum.Key"}),
    ("theory, definitions", "datum"): frozenset({"Quod.Datum.Key"}),
    ("theory, proofs", "datum"): frozenset({"Quod.Datum.Key"}),
    ("meaning, read", "bytes"): frozenset({NATURAL}),
    ("scheme, read", "bytes"): frozenset({NATURAL}),
    ("challenge", "bytes"): frozenset({NATURAL}),
    ("meaning, laws", "bytes"): frozenset({NATURAL, NATURAL + ".Laws"}),
    ("bridges", "bytes"): frozenset({NATURAL, NATURAL + ".Laws"}),
    ("meaning of a text", "bytes"): frozenset({NATURAL}),
    ("meaning of a text", "frontend"): PARSER,
    ("texts of the schemes", "meaning, laws"): frozenset({
        "Demonstrandum.Semantics.Loops", "Demonstrandum.Semantics.Types.Size"}),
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

# The modules that a statement reads and that import a law for a proof alone, each with the laws. A
# definition of such a module holds a proof, as a library does that its vocabulary is one with
# readers. The import is private, so no type and no body that another module sees is written with it,
# and the module hides no body (`check_shown`).
PROOF_IMPORTS: dict[str, frozenset[str]] = {
    "Demonstrandum.Statement.Catalogue": frozenset({"Demonstrandum.Semantics.Function"}),
    "QuodLibrary.Digest.Spec.Supplied": frozenset({"QuodLibrary.Digest.Format"}),
    "QuodSchemes.OpenedEntry.Spec": frozenset({"Demonstrandum.Semantics.Function"}),
}

# An approved typed goal reads the generic games and its own inputs.
READ = frozenset({
    "datum", "description", "substrate", "probability", "games", "meaning, read", "statements",
    "unit, data", "unit, wrapper", "unit, read", "scheme, data", "scheme, read",
})
STATEMENT = "Demonstrandum.Statement.GoalStatement"
APPROVED = {
    "QuodSchemes.Schnorr.Spec": frozenset({
        STATEMENT, "Demonstrandum.Statement.Registry", "QuodSchemes.Schnorr.Datum",
        "QuodLibrary.Arithmetic.Datum", "QuodLibrary.Arithmetic.Spec",
        "QuodLibrary.Group.Datum", "QuodLibrary.Group.Spec",
        "QuodLibrary.MessageHash.Datum", "QuodLibrary.MessageHash.Spec",
    }),
    "QuodSchemes.OpenedEntry.Spec": frozenset({
        STATEMENT, "Demonstrandum.Statement.Registry", "QuodSchemes.OpenedEntry.Datum",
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
# Every other layer of the table, said once more: a layer is in one of the two lists, so one that is
# added to the table is put in one of them, and one that is permitted by mistake stands in both.
PUBLISHED_NOT_READ = frozenset({
    "bridges", "challenge", "command line", "constructions", "frontend", "game laws", "gate",
    "meaning of a text", "meaning, laws", "metaprogram", "path", "printer", "publication",
    "sources", "sources, laws", "tests of the compiler", "tests of the formal library",
    "tests of the schemes", "tests of the schemes, data", "tests of the units",
    "tests of the units, openings", "texts and instances", "texts of the schemes",
    "theory, definitions", "theory, proofs",
})
# The last name of a module of laws. One in a permitted layer is refused all the same: a proof
# imports it, and no published statement does in public.
PUBLISHED_LAWS = frozenset({"Law", "Laws"})
# The schemes whose module `Published` imports its proofs in public: the passage to what is
# published, and an instance over an installation, which imports the theory and the bridges. So it
# is read against more than `PUBLISHED_READ`. A scheme is taken off this list once nothing of
# another layer is among what its module imports in public. The script refuses one that stands here
# without need.
PUBLISHED_WITH_PROOFS = frozenset({"QuodSchemes.OpenedEntry.Published"})
# Check independence wherever the two proofs are meant to stand separately.
INDEPENDENT_PROOFS = {
    "QuodSchemes.OpenedEntry.Spec": (
        "QuodSchemes.OpenedEntry.Soundness", "QuodSchemes.OpenedEntry.Prover"),
}
# The module that lists the published theorems for the command from a text to them.
THEOREMS = "QuodSchemesTests.Support.Path"
AUDITS = {
    "DemonstrandumTests.Axioms": ("Quod", "Demonstrandum"),
    "QuodLibraryTests.Axioms": ("QuodLibrary",),
    "QuodSchemesTests.Axioms": ("QuodSchemes",),
}

Import = tuple[str, bool]  # the module imported, and whether it is opened privately


def layer(module: str) -> str:
    """The layer of a module by its name."""
    parts = module.split(".")
    if parts[0] in TOOLCHAIN:
        return "toolchain"
    for root, data, read, challenge, rest in (
        ("QuodLibrary", "unit, data", "unit, read", None, "unit"),
        ("QuodSchemes", "scheme, data", "scheme, read", "challenge", "scheme"),
    ):
        if parts[0] == root:
            if root == "QuodSchemes" and parts[1:2] == ["Record"]:
                return "scheme of a record"
            if challenge and "Challenge" in parts[2:]:
                return challenge
            if root == "QuodLibrary" and len(parts) > 2 and parts[-1] == "Wrapper":
                return WRAPPER
            if "Spec" in parts[2:]:
                return read
            if parts[-1] == "Datum":
                return data
            return rest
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


def check_header(module: str, tokens: list[Token]) -> list[str]:
    """Check the header against the module system required by the package."""
    if not tokens or tokens[0].text != "module":
        return [f"{module}: the module system requires a leading 'module' command"]
    if len(tokens) > 1 and tokens[1].text == "prelude":
        return [f"{module}: 'prelude' in its header"]
    return []


def imports_of(text: str) -> list[Import]:
    """The imports of a source, up to its first command."""
    return read_imports(tokenize(text))


def read_imports(tokens: list[Token]) -> list[Import]:
    """The imports of a source, in its order."""
    return [(name, opened) for name, opened, _ in read_header(tokens)]


def read_public(tokens: list[Token]) -> frozenset[str]:
    """What a source imports publicly, so that a module that imports the source sees it too."""
    return frozenset(name for name, _, public in read_header(tokens) if public)


def read_header(tokens: list[Token]) -> list[tuple[str, bool, bool]]:
    """Each import of a source, whether it is opened privately, and whether it is public."""
    found: list[tuple[str, bool, bool]] = []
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
        public = any(token.text == "public" for token in tokens[start:idx])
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
            found.append(("".join(parts), opened, public))
    return found


def check_imports(modules: dict[str, list[Import]]) -> list[str]:
    """What the table refuses."""
    findings: list[str] = []
    for module in sorted(modules):
        own = layer(module)
        allowed = ALLOWED.get(own)
        if allowed is None:
            findings.append(f"{module}: no layer of the table has a module of this name")
            continue
        for target, _ in modules[module]:
            other = layer(target)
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
                known = f"{' and '.join(sorted(only))} alone" if only else "nothing"
                findings.append(
                    f"{module} ({own}) reaches {target}; of the layer '{layer(target)}' it "
                    f"reaches {known}")
    return findings


def reached(modules: dict[str, list[Import]], start: str) -> set[str]:
    """The modules that `start` reaches through imports, itself among them."""
    seen = {start}
    stack = [start]
    while stack:
        current = stack.pop()
        for target, _ in modules.get(current, []):
            if target not in seen:
                seen.add(target)
                stack.append(target)
    return seen


def check_writers(modules: dict[str, list[Import]]) -> list[str]:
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
    modules: dict[str, list[Import]], root: str, required: frozenset[str] = frozenset(),
) -> list[str]:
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


def check_proofs(modules: dict[str, list[Import]], statement: str, proofs: tuple[str, ...]) -> list[str]:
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


def check_openings(
        modules: dict[str, list[Import]], listed: dict[str, frozenset[str]]) -> list[str]:
    """The row of a module has what it opens privately, itself or through one that it opens."""
    private = {
        module: [(target, opened) for target, opened in imports if opened]
        for module, imports in modules.items()}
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


def without_proofs(
        modules: dict[str, list[Import]], listed: dict[str, frozenset[str]]) -> dict[str, list[Import]]:
    """What the modules import but for what is listed as imported for a proof alone."""
    return {
        module: [entry for entry in imports if entry[0] not in listed.get(module, frozenset())]
        for module, imports in modules.items()}


def check_proof_imports(
        modules: dict[str, list[Import]], public: dict[str, frozenset[str]],
        listed: dict[str, frozenset[str]]) -> list[str]:
    """The row of a module has what it imports for a proof alone, and none of it publicly."""
    findings: list[str] = []
    for module in sorted(listed):
        imported = {target for target, _ in modules.get(module, [])}
        findings += [
            f"{module}: is listed as importing {target} for a proof and does not"
            for target in sorted(listed[module] - imported)]
        findings += [
            f"{module}: imports {target} for a proof and publicly"
            for target in sorted(listed[module] & public.get(module, frozenset()))]
        if not listed[module]:
            findings.append(f"{module}: is listed as importing no module for a proof")
    return findings


def check_shown(module: str, tokens: list[Token]) -> list[str]:
    """A module shows every body that it says in public. Lean refuses a private import in a body that
    is shown, and takes it in one that is hidden."""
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


def check_coverage(modules: dict[str, list[Import]]) -> list[str]:
    """Refuse stale local imports and gaps in the coverage of the axiom audits."""
    local = {root for roots in SOURCE_FOLDERS.values() for root in roots}
    findings = [
        f"{source}: no source for local import {target}"
        for source, imports in modules.items() for target, _ in imports
        if target.split(".")[0] in local and target not in modules]
    return findings + check_audits(modules)


def check_audits(modules: dict[str, list[Import]]) -> list[str]:
    """Each product module must be directly visible to its own axiom audit."""
    findings = []
    for audit, roots in AUDITS.items():
        covered = {name for name, _ in modules.get(audit, [])}
        for module in sorted(modules):
            if module.split(".")[0] in roots and module not in covered:
                findings.append(f"{audit} does not cover {module}")
    return findings


def check_theorems(modules: dict[str, list[Import]]) -> list[str]:
    """The command from a text to its theorems imports the published theorems of every scheme."""
    covered = {name for name, _ in modules.get(THEOREMS, [])}
    return [
        f"{THEOREMS} does not import {module}, so it finds no theorem of it"
        for module in sorted(modules)
        if module.startswith("QuodSchemes.") and module.rsplit(".", 1)[-1] in PUBLISHED_IN
        and module not in covered]


def published_roots(modules: Iterable[str]) -> list[str]:
    """The modules that say a published goal in public: the generic ones, and each module of a
    scheme that has a name of `PUBLISHED_IN` or lies under one. A published theorem in a module of
    another name is not found here."""
    return [*PUBLISHED_SAID, *sorted(
        module for module in modules
        if module.startswith("QuodSchemes.") and set(PUBLISHED_IN) & set(module.split(".")[2:]))]


def publicly_read(public: dict[str, frozenset[str]], root: str) -> set[str]:
    """The project modules that a module imports in public, itself or through a module."""
    graph: dict[str, list[Import]] = {
        module: [(target, False) for target in targets] for module, targets in public.items()}
    return (reached(graph, root) - {root}) & public.keys()


def check_published_read(
        modules: dict[str, list[Import]], public: dict[str, frozenset[str]]) -> list[str]:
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
            f"{target} ({layer(target)})" for target in publicly_read(public, root)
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


def check_modules(
        modules: dict[str, list[Import]], public: dict[str, frozenset[str]]) -> list[str]:
    """Every rule on what the sources import, with the lists of this script."""
    read = without_proofs(modules, PROOF_IMPORTS)
    findings = check_imports(read) + check_openings(modules, PRIVATE_OPENINGS)
    findings += check_proof_imports(modules, public, PROOF_IMPORTS)
    findings += check_writers(modules)
    findings += check_coverage(modules) + check_scheme_roots(modules, APPROVED)
    findings += check_theorems(modules)
    for statement, proofs in INDEPENDENT_PROOFS.items():
        findings += check_proofs(modules, statement, proofs)
    for root, required in STATEMENTS.items():
        findings += check_statement(read, root, required)
    findings += check_published_read(modules, public)
    return findings + check_tests(modules)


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
     {"Demonstrandum.Bridge.Goal.Route": [("Quod.Bytes.Digest", False)]},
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
    ("the meaning of a text imports what the reader does with the tree",
     {"Demonstrandum.Text.Meaning": [("Quod.Frontend.Value", False)]},
     "Demonstrandum.Text.Meaning (meaning of a text) reaches Quod.Frontend.Value"),
    ("the meaning of a text reaches the reader through the parser",
     {"Demonstrandum.Text.Meaning": [("Quod.Frontend.Parse", False)],
      "Quod.Frontend.Parse": [("Quod.Frontend.Unit", False)]},
     "Demonstrandum.Text.Meaning (meaning of a text) reaches Quod.Frontend.Unit"),
    ("the meaning of a text imports a law of the meaning of code",
     {"Demonstrandum.Text.Meaning": [("Demonstrandum.Semantics.Format", False)]},
     "which its layer does not"),
    ("a statement imports the meaning of a text",
     {"Demonstrandum.Statement.GoalStatement": [("Demonstrandum.Text.Meaning", False)]},
     "which its layer does not"),
    ("the test of a scheme's text imports what is said of the instance of its record",
     {"QuodSchemesTests.Example.Text.Meaning": [
         ("QuodSchemesTests.Support.InstanceAsSaid", False)]},
     "which its layer does not"),
    ("a test of a scheme that is of no text imports what its text says of its instance",
     {"QuodSchemesTests.Example.Soundness": [("QuodSchemesTests.Record.Said", False)]},
     "which its layer does not"),
    ("what is said of the instance of a record imports the reader of a text",
     {"QuodSchemesTests.Support.InstanceAsSaid": [("Quod.Frontend.File", False)]},
     "which its layer does not"),
    ("what is said of the instance of a record reaches the command that writes the data of a text",
     {"QuodSchemesTests.Record.Said": [("QuodSchemesTests.Support.WriteData", False)],
      "QuodSchemesTests.Support.WriteData": [("Quod.Cli.Write", False)]},
     "of the layer 'command line' it reaches nothing"),
    ("what is said of the instance of a record reaches the printer through a test of the compiler",
     {"QuodSchemesTests.Support.InstanceAsSaid": [("QuodTests.Support.PrintedText", False)],
      "QuodTests.Support.PrintedText": [("Quod.Printer.Datum", False)]},
     "of the layer 'printer' it reaches nothing"),
    ("a scheme imports the meaning of a text",
     {"QuodSchemes.Example.Sound": [("Demonstrandum.Text.Meaning", False)]},
     "which its layer does not"),
    ("a statement imports the theory",
     {"Demonstrandum.Statement.Model": [("Demonstrandum.Theory.Route", False)]},
     "which its layer does not"),
    ("a statement imports the rule of a hash's input",
     {"Demonstrandum.Statement.GoalStatement": [("Demonstrandum.Statement.Rule", False)]},
     "which its layer does not"),
    ("the rule of a hash's input imports a game",
     {"Demonstrandum.Statement.Rule": [("Demonstrandum.Game", False)]},
     "which its layer does not"),
    ("the statement of a goal imports what is published",
     {"Demonstrandum.Statement.GoalStatement": [("Demonstrandum.Statement.Published", False)]},
     "which its layer does not"),
    ("what is published imports the theory",
     {"Demonstrandum.Statement.Published": [("Demonstrandum.Theory.Route", False)]},
     "which its layer does not"),
    ("what is published imports a bridge",
     {"Demonstrandum.Statement.Published.Laws": [("Demonstrandum.Bridge.Goal.Route", False)]},
     "which its layer does not"),
    ("a bridge imports what is published",
     {"Demonstrandum.Bridge.Goal.Route": [("Demonstrandum.Statement.Published", False)]},
     "which its layer does not"),
    ("a unit imports what is published",
     {"QuodLibrary.Example.Law": [("Demonstrandum.Statement.Published", False)]},
     "which its layer does not"),
    ("an approved scheme statement imports what is published",
     {"QuodSchemes.Example.Spec": [("Demonstrandum.Statement.Published", False)]},
     "which its layer does not"),
    ("what is published imports the passage to it",
     {"Demonstrandum.Statement.Published.Laws": [("Demonstrandum.Publication", False)]},
     "which its layer does not"),
    ("a bridge imports the passage to what is published",
     {"Demonstrandum.Bridge.Goal.Route": [("Demonstrandum.Publication", False)]},
     "which its layer does not"),
    ("a unit imports the passage to what is published",
     {"QuodLibrary.Example.Law": [("Demonstrandum.Publication", False)]},
     "which its layer does not"),
    ("an approved scheme statement imports the passage to what is published",
     {"QuodSchemes.Example.Spec": [("Demonstrandum.Publication", False)]},
     "which its layer does not"),
    ("the tests of a unit reach what is published through those of the formal library",
     {"QuodLibraryTests.Example.Law": [("DemonstrandumTests.Statement.Model", False)],
      "DemonstrandumTests.Statement.Model": [("Demonstrandum.Statement.Published", False)]},
     "of the layer 'published' it reaches nothing"),
    ("the tests of a unit reach the passage through those of the formal library",
     {"QuodLibraryTests.Example.Law": [("DemonstrandumTests.Statement.Model", False)],
      "DemonstrandumTests.Statement.Model": [("Demonstrandum.Publication", False)]},
     "of the layer 'publication' it reaches nothing"),
    ("the tests of an opening reach what is published through those of the formal library",
     {"QuodLibraryTests.Transport.Opening.Example": [("DemonstrandumTests.Statement.Model", False)],
      "DemonstrandumTests.Statement.Model": [("Demonstrandum.Statement.Published", False)]},
     "of the layer 'published' it reaches nothing"),
    ("the tests of an opening reach the passage through those of the formal library",
     {"QuodLibraryTests.Transport.Opening.Example": [("DemonstrandumTests.Statement.Model", False)],
      "DemonstrandumTests.Statement.Model": [("Demonstrandum.Publication", False)]},
     "of the layer 'publication' it reaches nothing"),
    ("a test of a unit that is of no opening imports the source of a description",
     {"QuodLibraryTests.Example.Law": [("Demonstrandum.Source.Hearing", False)]},
     "which its layer does not"),
    ("a test of an opening imports a law of the sources",
     {"QuodLibraryTests.Transport.Opening.Example": [("Demonstrandum.Source.Law.Example", False)]},
     "which its layer does not"),
    ("the passage to what is published imports the theory",
     {"Demonstrandum.Publication": [("Demonstrandum.Theory.Route", False)]},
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
     {"Quod.Codec.Resolved": [("QuodTests.Support.Expect", False)]}, "which its layer does not"),
    ("the formal library imports a unit",
     {"Demonstrandum.Bridge.Goal.Route": [("QuodLibrary.Hash.Spec", False)]},
     "which its layer does not"),
    ("the data of a unit imports the meaning",
     {"QuodLibrary.Hash.Datum": [("Demonstrandum.Semantics.Spec.Eval", False)]},
     "which its layer does not"),
    ("a challenge imports a proof of its scheme",
     {"QuodSchemes.Schnorr.Release.Challenge": [("QuodSchemes.Schnorr.Sound", False)]},
     "which its layer does not"),
    ("a unit specification imports a law of the interpreter",
     {"QuodLibrary.Hash.Spec": [("Demonstrandum.Semantics.Types.Instantiate", False)]},
     "which its layer does not"),
    ("a formal test imports a unit specification",
     {"DemonstrandumTests.Statement.Import": [("QuodLibrary.Hash.Spec", False)]},
     "which its layer does not"),
    ("what holds of every record imports a scheme",
     {"QuodSchemes.Record.OverLine": [("QuodSchemes.Example.Code", False)]},
     "which its layer does not"),
    ("what holds of every record imports the data of a scheme",
     {"QuodSchemes.Record": [("QuodSchemes.Example.Datum", False)]},
     "which its layer does not"),
    ("a scheme imports a test interpretation",
     {"QuodSchemes.Example.Code": [("DemonstrandumTests.Support.Unwritten", False)]},
     "which its layer does not"),
    ("the data of a scheme imports an interpretation",
     {"QuodSchemes.Example.Datum": [("QuodLibrary.Hash.Spec", False)]},
     "which its layer does not"),
    ("an approved scheme statement imports a proof",
     {"QuodSchemes.Example.Spec": [("QuodSchemes.Example.Sound", False)]},
     "which its layer does not"),
    ("an approved scheme statement imports a game law",
     {"QuodSchemes.Example.Spec": [("Demonstrandum.Game.Laws", False)]},
     "which its layer does not"),
    ("a statement imports a probability construction directly",
     {"Demonstrandum.Statement.Ideal.RandomOracle": [
         ("VCVio.OracleComp.QueryTracking.RandomOracle.Basic", False)]},
     "which its layer does not"),
    ("a generated challenge imports the scheme data",
     {"QuodSchemes.Example.Release.Challenge": [("QuodSchemes.Example.Datum", False)]},
     "which its layer does not"),
    ("a scheme proof imports a generated challenge",
     {"QuodSchemes.Example.Sound": [("QuodSchemes.Example.Release.Challenge", False)]},
     "which its layer does not"),
    ("the source of a description imports a law of the meaning",
     {"Demonstrandum.Source.Hearing": [("Demonstrandum.Semantics.Exits", False)]},
     "which its layer does not"),
    ("the source of a description imports a law of the sources",
     {"Demonstrandum.Source.Hearing": [("Demonstrandum.Source.Law.Example", False)]},
     "which its layer does not"),
    ("a bridge imports the source of a description",
     {"Demonstrandum.Bridge.Program.Reading": [("Demonstrandum.Source.Hearing", False)]},
     "which its layer does not"),
    ("a module opens another privately",
     {"Demonstrandum.Semantics.Branch": [("Demonstrandum.Semantics.Spec.Eval", True)]},
     "opens Demonstrandum.Semantics.Spec.Eval privately"),
    ("a module that is listed for one opening opens another module",
     {"Quod.Bytes.Digest.Laws": [("Quod.Bytes.Digest", True), ("Quod.Bytes.Natural", True)]},
     "opens Quod.Bytes.Natural privately"),
    ("a module opens one that opens another",
     {"Quod.Bytes.Frame": [("Quod.Bytes.Digest.Laws", True)],
      "Quod.Bytes.Digest.Laws": [("Quod.Bytes.Digest", True)]},
     "Quod.Bytes.Frame: opens Quod.Bytes.Digest privately"),
    ("a module that is listed for an opening has none",
     {"Quod.Bytes.Digest.Laws": [("Quod.Bytes.Digest", False)]},
     "Quod.Bytes.Digest.Laws: is listed as opening Quod.Bytes.Digest privately and does not"),
    ("a module that is listed with a law for a proof imports another law",
     {"Demonstrandum.Statement.Catalogue": [
         ("Demonstrandum.Semantics.Function", False), ("Demonstrandum.Semantics.Exits", False)]},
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
     {STATEMENT: [("Demonstrandum.Theory.Route", False)]},
     f"{STATEMENT} reaches Demonstrandum.Theory.Route"),
    ("a test of no part of its library",
     {"QuodTests.Expect": []}, "a test lies under the name of a folder"),
    ("a unit specification imports the codec",
     {"QuodLibrary.Hash.Spec": [("Quod.Codec.Resolved", False)]}, "which its layer does not"),
    ("an approved scheme statement imports the codec",
     {"QuodSchemes.Example.Spec": [("Quod.Codec.Resolved", False)]},
     "which its layer does not"),
    ("a wrapper imports a bridge",
     {"QuodLibrary.Example.Wrapper": [("Demonstrandum.Bridge.Line.Address", False)]},
     "which its layer does not"),
    ("a wrapper imports the rest of its unit",
     {"QuodLibrary.Example.Wrapper": [("QuodLibrary.Example.Law", False)]},
     "which its layer does not"),
    ("a unit specification imports a wrapper",
     {"QuodLibrary.Example.Spec": [("QuodLibrary.Example.Wrapper", False)]},
     "which its layer does not"),
    ("a wrapper imports the codec",
     {"QuodLibrary.Example.Wrapper": [("Quod.Codec.Resolved", False)]},
     "which its layer does not"),
    ("a wrapper reaches the frame",
     {"QuodLibrary.Example.Wrapper": [("QuodLibrary.Example.Datum", False)],
      "QuodLibrary.Example.Datum": [("Quod.Bytes.Frame", False)]},
     "QuodLibrary.Example.Wrapper (unit, wrapper) reaches Quod.Bytes.Frame"),
    ("a test of a scheme that is no text imports the frontend",
     {"QuodSchemesTests.Example.Programs": [("Quod.Frontend.File", False)]},
     "which its layer does not"),
    ("a test of a scheme that is no text imports the units of the texts",
     {"QuodSchemesTests.Example.Programs": [("QuodSchemesTests.Support.Units", False)]},
     "which its layer does not"),
    ("a test of a scheme that is no text imports the command line",
     {"QuodSchemesTests.Example.Programs": [("Quod.Cli.Write", False)]},
     "which its layer does not"),
    ("a test of a scheme that is no text reaches the command line through a test of the compiler",
     {"QuodSchemesTests.Example.Programs": [("QuodTests.Support.PrintedText", False)],
      "QuodTests.Support.PrintedText": [("Quod.Cli.Data", False)]},
     "of the layer 'command line' it reaches nothing"),
    ("the command that writes the data of the schemes' texts imports a module of this data",
     {"QuodSchemesTests.Support.WriteData": [("QuodSchemes.Example.Datum", False)]},
     "QuodSchemesTests.Support.WriteData reaches QuodSchemes.Example.Datum"),
    ("the command that writes the data of the schemes' texts imports that of a text of the tests",
     {"QuodSchemesTests.Support.WriteData": [("QuodSchemesTests.Support.Example.Datum", False)]},
     "QuodSchemesTests.Support.WriteData reaches QuodSchemesTests.Support.Example.Datum"),
    ("a scheme imports the data of a text of the tests",
     {"QuodSchemes.Example.Code": [("QuodSchemesTests.Support.Example.Datum", False)]},
     "which its layer does not"),
    ("the data of a scheme imports that of a text of the tests",
     {"QuodSchemes.Example.Datum": [("QuodSchemesTests.Support.Example.Datum", False)]},
     "which its layer does not"),
    ("a unit imports the data of a text of the tests",
     {"QuodLibrary.Example.Law": [("QuodSchemesTests.Support.Example.Datum", False)]},
     "which its layer does not"),
    ("the data of a unit imports that of a text of the tests",
     {"QuodLibrary.Example.Datum": [("QuodSchemesTests.Support.Example.Datum", False)]},
     "which its layer does not"),
    ("the data of a text of the tests imports a scheme",
     {"QuodSchemesTests.Support.Example.Datum": [("QuodSchemes.Example.Datum", False)]},
     "which its layer does not"),
    ("the data of a text of the tests imports the data of a unit",
     {"QuodSchemesTests.Support.Example.Datum": [("QuodLibrary.Hash.Datum", False)]},
     "which its layer does not"),
    ("the data of a text of the tests imports the frontend",
     {"QuodSchemesTests.Support.Example.Datum": [("Quod.Frontend.Parse", False)]},
     "which its layer does not"),
    ("the text of a test imports a test that is no text",
     {"QuodSchemesTests.Support.Example.Text": [("QuodSchemesTests.Support.RunCases", False)]},
     "which its layer does not"),
    ("a command that writes modules of data reaches one through what it shares with a test",
     {"QuodTests.Cli.WriteData": [("QuodTests.Support.Shared", False)],
      "QuodTests.Support.Shared": [("QuodTests.Cli.Example.Datum", False)]},
     "QuodTests.Cli.WriteData reaches QuodTests.Cli.Example.Datum"),
    ("the command that writes the data of a scheme's text imports a proof",
     {"QuodSchemesTests.Support.WriteData": [("QuodSchemes.Example.Sound", False)]},
     "which its layer does not"),
    ("a test of a scheme imports the command from a text to its theorems",
     {"QuodSchemesTests.Example.Programs": [("QuodSchemesTests.Support.Path", False)]},
     "which its layer does not"),
    ("a test of a scheme imports the bound of a goal in numbers",
     {"QuodSchemesTests.Example.Programs": [("QuodSchemesTests.Support.Bound", False)]},
     "which its layer does not"),
    ("the command from a text to its theorems imports the meaning of a text",
     {THEOREMS: [("Demonstrandum.Text.Meaning", False)]},
     "of the layer 'meaning of a text' it reaches nothing"),
    ("the text of a scheme imports the command from a text to its theorems",
     {"QuodSchemesTests.Example.Text": [("QuodSchemesTests.Example.Path", False)]},
     "which its layer does not"),
    ("the command from a text to its theorems imports a test of a scheme",
     {"QuodSchemesTests.Support.RunPath": [("QuodSchemesTests.Example.Programs", False)]},
     "which its layer does not"),
    ("the command from a text to its theorems does not import a scheme's published theorems",
     {THEOREMS: [("QuodSchemes.Example.Published", False)], "QuodSchemes.Example.Published": [],
      "QuodSchemes.Other.Published": []},
     f"{THEOREMS} does not import QuodSchemes.Other.Published"),
    ("the command from a text to its theorems does not import a scheme's released theorems",
     {THEOREMS: [("QuodSchemes.Example.Published", False)], "QuodSchemes.Example.Published": [],
      "QuodSchemes.Example.Released": []},
     f"{THEOREMS} does not import QuodSchemes.Example.Released"),
    ("the text of a scheme imports a proof",
     {"QuodSchemesTests.Example.Text": [("QuodSchemes.Example.Sound", False)]},
     "which its layer does not"),
    ("the text of a scheme imports another law of the meaning",
     {"QuodSchemesTests.Example.Text.Meaning": [
         ("Demonstrandum.Semantics.Loops", False), ("Demonstrandum.Semantics.Function", False)]},
     "Demonstrandum.Semantics.Loops and Demonstrandum.Semantics.Types.Size alone"),
    ("the text of a scheme reaches another law of the meaning through one that it may import",
     {"QuodSchemesTests.Example.Text.Meaning": [("Demonstrandum.Semantics.Loops", False)],
      "Demonstrandum.Semantics.Loops": [("Demonstrandum.Semantics.Exits", False)]},
     "QuodSchemesTests.Example.Text.Meaning (texts of the schemes) reaches "
     "Demonstrandum.Semantics.Exits"),
    ("the printed data of a scheme's text imports a proof",
     {"QuodSchemesTests.Example.Text.Printed": [("QuodSchemes.Example.Sound", False)]},
     "which its layer does not"),
    ("a scheme statement reaches the frame",
     {"QuodSchemes.Example.Spec": [("QuodLibrary.Example.Spec", False)],
      "QuodLibrary.Example.Spec": [("Quod.Datum.Key", False)],
      "Quod.Datum.Key": [("Quod.Bytes.Frame", False)]},
     "QuodSchemes.Example.Spec (scheme, read) reaches Quod.Bytes.Frame"),
)

ACCEPTED: dict[str, list[Import]] = {
    "Quod.Codec.Key": [("Quod.Datum.Key", False), ("Quod.Bytes.Frame", False)],
    "Quod.Bytes.Digest.Laws": [("Quod.Bytes.Digest", True)],
    "Demonstrandum.Game": [("Quod.Datum.Key", False), ("VCVio.OracleComp.OracleComp", False)],
    "Demonstrandum.Game.Laws": [("Demonstrandum.Game", False)],
    "Demonstrandum.Semantics.Format": [("Quod.Bytes.Natural.Laws", False)],
    "Demonstrandum.Derive.Load": [("Quod.Codec.Key", False)],
    "Demonstrandum.Semantics.Spec.Format": [
        ("Quod.Bytes.Natural", False), ("Quod.Datum.Ground", False), ("Lean", False)],
    "Demonstrandum.Text.Meaning": [
        ("Quod.Frontend.Parse", False), ("Quod.Datum.Unit", False),
        ("Demonstrandum.Semantics.Spec.Format", False)],
    "DemonstrandumTests.Text.Meaning": [
        ("Demonstrandum.Text.Meaning", False), ("QuodTests.Support.SourceText", False)],
    "Demonstrandum.Statement.Catalogue": [
        ("Demonstrandum.Statement.Assembly", False), ("Demonstrandum.Semantics.Function", False)],
    "Demonstrandum.Statement.Published": [
        ("Quod.Codec.Instance", False), ("Demonstrandum.Statement.Registry", False),
        ("Demonstrandum.Statement.Rule.Answer", False)],
    "Demonstrandum.Statement.Published.Laws": [("Demonstrandum.Statement.Published", False)],
    "Demonstrandum.Publication": [
        ("Demonstrandum.Statement.Published", False),
        ("Demonstrandum.Bridge.World.Coverage", False)],
    "QuodSchemes.Example.Published": [
        ("Demonstrandum.Publication", False), ("Demonstrandum.Statement.Published", False),
        ("QuodSchemes.Example.Sound", False)],
    "Demonstrandum.Theory.Line.Route": [
        ("Demonstrandum.Theory.Line", False), ("Demonstrandum.Game", False)],
    "Demonstrandum.Construction.Fork": [
        ("Demonstrandum.Theory.Interaction", False), ("Demonstrandum.Statement.Model", False)],
    "Demonstrandum.Statement.Rule": [
        ("Quod.Codec.Key", False), ("Demonstrandum.Semantics.Spec.Format", False)],
    "Demonstrandum.Statement.Rule.Answer": [
        ("Demonstrandum.Statement.Rule", False), ("Quod.Bytes.Digest", False)],
    "QuodSchemes.Example.Spec": [
        ("QuodLibrary.Hash.Spec", False), ("QuodSchemes.Example.Datum", False),
        ("Demonstrandum.Statement.Registry", False)],
    "QuodSchemes.Example.Sound": [
        ("QuodSchemes.Example.Spec", False), ("Demonstrandum.Bridge.World.Services", False)],
    "QuodSchemes.Schnorr.Release.Challenge": [
        ("Demonstrandum.Statement.GoalStatement", False),
        ("Demonstrandum.Construction.Fork", False), ("QuodLibrary.Hash.Spec", False)],
    "DemonstrandumTests.Semantics.Thread": [("QuodTests.Description.Thread", False)],
    "Demonstrandum.Source.Hearing": [
        ("Demonstrandum.Source.Meaning", False), ("Demonstrandum.Bridge.Program.Reading", False)],
    "Demonstrandum.Source.Supported": [
        ("Demonstrandum.Source.Decides", False), ("Quod.Description.Typing", False)],
    "Demonstrandum.Source.Law.Example": [
        ("Demonstrandum.Source.Hearing", False), ("Demonstrandum.Semantics.Types.Size", False)],
    "DemonstrandumTests.Source.Decides": [("Demonstrandum.Source.Decides", False)],
    "QuodLibraryTests.Transport.Opening.Example": [
        ("Demonstrandum.Source.Hearing", False), ("QuodLibrary.Example.Law", False)],
    "QuodLibraryTests.Example.Law": [("QuodLibraryTests.Transport.Opening.Example", False)],
    "QuodSchemesTests.Support.ReaderCases": [("QuodTests.Codec.Forms", False)],
    "QuodSchemesTests.Support.Units": [
        ("Quod.Frontend.File", False), ("QuodLibrary.Example.Datum", False)],
    "QuodSchemesTests.Support.WriteData": [
        ("Quod.Cli.Write", False), ("QuodLibrary.Example.Datum", False)],
    "QuodSchemesTests.Example.Text": [
        ("QuodSchemesTests.Support.Units", False), ("QuodSchemes.Example.Datum", False),
        ("QuodSchemes.Example.Spec", False), ("QuodTests.Support.SourceText", False)],
    "QuodSchemesTests.Example.Text.Meaning": [
        ("Demonstrandum.Text.Meaning", False), ("Demonstrandum.Semantics.Spec.Format", False),
        ("Demonstrandum.Semantics.Loops", False), ("Demonstrandum.Semantics.Types.Size", False),
        ("QuodSchemesTests.Support.Units", False), ("QuodSchemes.Example.Datum", False)],
    "QuodSchemesTests.Example.Datum": [("QuodSchemes.Example.Datum", False)],
    "QuodSchemesTests.Support.Example.Datum": [("Quod.Description.Scheme", False)],
    "QuodSchemesTests.Support.InstanceAsSaid": [
        ("Demonstrandum.Text.Meaning", False), ("Demonstrandum.Semantics.Over.Meaning", False),
        ("QuodSchemes.Record", False)],
    "QuodSchemesTests.Record.Said": [
        ("QuodSchemesTests.Support.InstanceAsSaid", False),
        ("QuodSchemesTests.Example.Text.Meaning", False), ("QuodSchemes.Example.Sound", False)],
    "QuodSchemesTests.Support.Example.Text": [
        ("Demonstrandum.Text.Meaning", False), ("QuodSchemesTests.Support.Units", False),
        ("QuodSchemesTests.Support.Example.Datum", False)],
    "QuodSchemesTests.Support.ReleaseCases": [("QuodSchemesTests.Support.Example.Datum", False)],
    "QuodSchemesTests.Example.Text.Printed": [
        ("QuodSchemesTests.Example.Text", False), ("QuodTests.Support.PrintedText", False)],
    THEOREMS: [
        ("Quod.Frontend.File", False), ("QuodSchemes.Example.Published", False),
        ("Demonstrandum.Publication", False), ("QuodLibrary.Example.Law", False),
        ("DemonstrandumTests.Support.Example", False)],
    "QuodSchemesTests.Support.Bound": [("Demonstrandum.Statement.Published.Goal", False)],
    "QuodSchemesTests.Support.RunPath": [
        (THEOREMS, False), ("QuodSchemesTests.Support.Bound", False),
        ("Quod.Codec.Instance", False)],
    "QuodSchemesTests.Support.CountLines": [
        (THEOREMS, False), ("QuodSchemesTests.Support.WriteData", False)],
    "QuodSchemesTests.Support.CountLinesToRead": [
        ("QuodSchemesTests.Support.CountLines", False),
        ("DemonstrandumTests.Support.Example", False)],
    "QuodSchemesTests.Example.Path": [
        (THEOREMS, False), ("QuodTests.Support.SourceText", False)],
    "QuodLibrary.Example.Wrapper": [
        ("Demonstrandum.Statement.Deployment", False), ("QuodLibrary.Example.Datum", False)],
    "QuodLibrary.Example.Spec": [("QuodLibrary.Example.Datum", False)],
    "QuodSchemes.Other.Spec": [
        ("QuodLibrary.Example.Spec", False), ("QuodLibrary.Example.Wrapper", False)],
}


def published_self_test() -> list[str]:
    """What `check_published_read` takes and what it refuses, on small graphs of public imports."""
    said = "QuodSchemes.Example.Published"
    goal, relation = "Demonstrandum.Statement.Published.Goal", "QuodSchemes.Example.Relation"
    listed = sorted(PUBLISHED_WITH_PROOFS)
    generic = {module: frozenset() for module in (*PUBLISHED_SAID, relation)}
    over = {module: frozenset({"Demonstrandum.Publication.Goal"}) for module in listed}

    def refused(public: dict[str, frozenset[str]]) -> list[str]:
        whole = {**generic, **public}
        whole.update({target: frozenset() for targets in public.values()
                      for target in targets if target not in whole})
        return check_published_read({module: [] for module in whole}, whole)

    failures = []
    if PUBLISHED_READ & PUBLISHED_NOT_READ or PUBLISHED_READ | PUBLISHED_NOT_READ != set(ALLOWED):
        failures.append(
            "self-test: a layer of the table is not in exactly one of the lists of what a "
            "published statement is read against and what it is not: "
            f"{sorted((PUBLISHED_READ | PUBLISHED_NOT_READ) ^ set(ALLOWED))} "
            f"{sorted(PUBLISHED_READ & PUBLISHED_NOT_READ)}")
    if found := refused({**over, said: frozenset({goal, relation})}):
        failures.append(f"self-test: a published statement over its relation is refused: {found}")
    # A module of each layer that a published statement is not read against, by the table of the
    # layers, and a module of laws in a layer that it is read against. Then a proof of the theory
    # in a module of each name that is asked, and under one.
    proof = "Demonstrandum.Theory.Route"
    beside = [(f"a module of the layer {layer(prefix + '.Example')}", said, prefix + ".Example",
               None)
              for prefix, _ in PREFIXES if layer(prefix + ".Example") not in PUBLISHED_READ]
    for label, asked, target, through in (
            *beside,
            ("a law of the digest", said, "Quod.Bytes.Digest.Laws", None),
            ("a law of a unit", said, "QuodLibrary.Example.Law", None),
            ("a proof of the theory through a module of the scheme", said, proof, relation),
            ("a proof of the theory under a module `Published`", f"{said}.Part", proof, None),
            ("a proof of the theory in a module `Released`", "QuodSchemes.Example.Released",
             proof, None)):
        public = {**over, asked: frozenset({through or target})}
        if through:
            public[through] = frozenset({target})
        if not any(found.startswith(f"{asked} imports {target} ") for found in refused(public)):
            failures.append(f"self-test: not refused in a published statement: {label}")
    # Each generic module is asked, and the check is among those that are run on the sources.
    passage = "Demonstrandum.Publication.Goal"
    for name in ("Demonstrandum.Statement.Published", "Demonstrandum.Statement.Published.Goal",
                 "QuodSchemes.Record"):
        if not any(found.startswith(f"{name} imports {passage} ")
                   for found in refused({**over, name: frozenset({passage})})):
            failures.append(f"self-test: not asked what it imports in public: {name}")
    whole = {**generic, **over, said: frozenset({passage}), passage: frozenset()}
    if not any(found.startswith(f"{said} imports {passage} ")
               for found in check_modules({module: [] for module in whole}, whole)):
        failures.append("self-test: the rules on the sources do not ask the published statements")
    if not any(found.startswith(f"{listed[0]} imports in public what") for found in refused(
            {**over, listed[0]: frozenset({goal})})):
        failures.append("self-test: a scheme that is listed without need is not refused")
    if not any(found.startswith(f"{listed[0]} is listed") for found in refused(
            {module: targets for module, targets in over.items() if module != listed[0]})):
        failures.append("self-test: a listed scheme that is not there is not refused")
    return failures


def self_test() -> list[str]:
    """The cases that the rules refuse and accept; a failure is a broken check."""
    failures: list[str] = []
    for label, modules, expected in CASES:
        if not any(expected in finding for finding in check_modules(modules, {})):
            failures.append(f"self-test: not refused: {label}")
    for finding in (check_imports(without_proofs(ACCEPTED, PROOF_IMPORTS))
                    + check_openings(ACCEPTED, PRIVATE_OPENINGS) + check_writers(ACCEPTED)):
        failures.append(f"self-test: refused what the table allows: {finding}")
    # `A` imports a law for a proof, and `B` imports `A`.
    law = "Demonstrandum.Semantics.Function"
    proving = {"A": frozenset({law})}
    made: dict[str, list[Import]] = {"A": [(law, False), ("C", False)], "B": [("A", False)]}
    if check_proof_imports(made, {"A": frozenset({"C"})}, proving):
        failures.append("self-test: a listed private import for a proof is refused")
    if reached(without_proofs(made, proving), "B") != {"A", "B", "C"}:
        failures.append("self-test: the import of a law for a proof is among what is read")
    for label, bare, open_, row in (
        ("a public import", made, {law}, {law}), ("no import", {"A": [("C", False)]}, set(), {law}),
        ("no such module", {}, set(), {law}), ("a row that names no law", made, set(), set()),
    ):
        if not check_proof_imports(bare, {"A": frozenset(open_)}, {"A": frozenset(row)}):
            failures.append(f"self-test: a row of the imports for a proof is not refused: {label}")
    shown = "module\n\npublic import A\nimport B\n\n/-- `@[no_expose]` hides. -/\n@[expose] public section\n"
    if check_shown("A", tokenize(shown + "def a := 1\nprivate theorem b : 1 = 1 := rfl\nend\n")):
        failures.append("self-test: a module that shows its bodies is refused")
    for hiding in ("@[no_expose] def a := 1\n", "@[simp, no_expose] def a := 1\n",
                   "end\npublic def a := 1\n", "end\npublic section\ndef a := 1\n",
                   "end\n@[simp] public def a := 1\n"):
        if not check_shown("A", tokenize(shown + hiding)):
            failures.append(f"self-test: a hidden body is not refused: {hiding.strip()}")
    # What `B` imports with no opening, and what that opens, `A` does not see.
    openings = {"A": [("B", True)], "B": [("C", False)], "C": [("D", True)]}
    if check_openings(openings, {"A": frozenset({"B"}), "C": frozenset({"D"})}):
        failures.append("self-test: the listed openings of some modules are refused")
    for label, bare, row in (
        ("a plain import", {"A": [("B", False)]}, {"B"}), ("no such module", {}, {"B"}),
        ("a module that opens none", {"A": []}, set()), ("no module and no opening", {}, set()),
    ):
        if not check_openings(bare, {"A": frozenset(row)}):
            failures.append(f"self-test: a row of the private openings is not refused: {label}")
    # Lean takes one character after `/-` before it looks for the end of the comment.
    for source, words in (
        ("/-/- a -/ b", ["b"]), ("/-/ a -/ b", ["b"]), ('/--/ " -/ b -- "', ["b"]),
        ("/--/- a -/ c -/ b", ["b"]), ("/- /-/ a -/ c -/ b", ["b"]), ("/-!-/ b", ["b"]),
        ("/-", []),
    ):
        if [token.text for token in tokenize(source)] != words:
            failures.append(f"self-test: a comment is read wrongly: {source}")
    header = (
        "module\n\npublic import Quod.Datum.Key\nmeta import Quod.Datum.Def\n"
        "public meta import Quod.Datum.Ty\nimport all Quod.Datum.Core\n\n"
        "/-!\nimport Quod.Not.An.Import\n-/\n\nnamespace A\nimport Quod.Too.Late\n")
    expected_header = [
        ("Quod.Datum.Key", False), ("Quod.Datum.Def", False), ("Quod.Datum.Ty", False),
        ("Quod.Datum.Core", True)]
    if imports_of(header) != expected_header:
        failures.append(f"self-test: the imports of a header are read as {imports_of(header)}")
    if read_public(tokenize(header)) != {"Quod.Datum.Key", "Quod.Datum.Ty"}:
        failures.append("self-test: the public imports of a header are read wrongly")
    hidden = "module\n\nprelude\npublic import Init\nimport Quod.Datum.Def\n"
    if len(imports_of(hidden)) != 2 or check_header("Example", tokenize(header)):
        failures.append("self-test: a module header is read wrongly")
    for bad in ("", "import Init", hidden):
        if not check_header("Example", tokenize(bad)):
            failures.append("self-test: missing module or explicit prelude accepted")
    graph: dict[str, list[Import]] = {
        STATEMENT: [("Demonstrandum.Semantics.Spec.Format", False)],
        "Demonstrandum.Semantics.Spec.Format": [
            ("Quod.Bytes.Natural", False), ("Quod.Codec.Key", False)],
        "Quod.Bytes.Natural": [],
        "Quod.Codec.Key": [("Quod.Bytes.Digest", False)],
        "Quod.Bytes.Digest": [],
    }
    reaches = check_statement(graph, STATEMENT)
    if len(reaches) != 2 or not all("which is not read" in finding for finding in reaches):
        failures.append(f"self-test: the reach of the statement is read as {reaches}")
    root, unit = "QuodSchemes.Example.Spec", "QuodLibrary.Example.Spec"
    approved = {root: [(unit, False)], unit: []}
    required = frozenset({unit})
    if check_statement(approved, root, required):
        failures.append("self-test: a selected unit is refused")
    for label, candidate in (
        ("missing statement", {}),
        ("omitted unit", {root: [], unit: []}),
        ("extra unit", {**approved, unit: [("QuodLibrary.Other.Spec", False)]}),
        ("unlisted data", {**approved, unit: [("QuodLibrary.Other.Datum", False)]}),
        ("nested specification", {**approved, unit: [("QuodLibrary.Other.Spec.Part", False)]}),
        ("proof through a unit", {**approved, unit: [("QuodLibrary.Example.Law", False)]}),
    ):
        if not check_statement(candidate, root, required):
            failures.append(f"self-test: not refused in a scheme statement: {label}")
    wrapper = "QuodLibrary.Example.Wrapper"
    through = {
        root: [(unit, False)], unit: [(wrapper, False)],
        wrapper: [(NATURAL, False)], NATURAL: []}
    if check_statement(through, root, required | {wrapper}):
        failures.append("self-test: a listed wrapper is refused")
    for label, candidate, listed in (
        ("unlisted wrapper", through, required),
        ("codec through a wrapper",
         {**through, wrapper: [("Quod.Codec.Resolved", False)]}, required | {wrapper}),
    ):
        if not check_statement(candidate, root, listed):
            failures.append(f"self-test: not refused in a scheme statement: {label}")
    covered = {**approved, "QuodSchemesTests.Axioms": [(root, False)],
               "QuodLibraryTests.Axioms": [(unit, False)]}
    if check_coverage(covered) or not check_coverage(approved):
        failures.append("self-test: missing axiom coverage is read wrongly")
    if not check_coverage({**covered, unit: [("Quod.Datum.Missing", False)]}):
        failures.append("self-test: a missing local import is accepted")
    child = root + ".Service"
    if check_scheme_roots([root, child], {root: frozenset({child})}):
        failures.append("self-test: a listed part of a specification is refused")
    if len(check_scheme_roots([root, child], {})) != 2:
        failures.append("self-test: an unlisted scheme specification or part is accepted")
    proofs = ("Example.Soundness", "Example.Completeness")
    first, second = proofs
    independent = {first: [(root, False)], second: [(root, False)]}
    if check_proofs(independent, root, proofs):
        failures.append("self-test: independent proofs cannot share a statement")
    for bad in (
        {**independent, first: []},
        {**independent, second: [(first, False)]},
        {**independent, first: [("Shared", False)], "Shared": [(second, False)]},
    ):
        if not check_proofs(bad, root, proofs):
            failures.append("self-test: missing statement or dependent proofs accepted")
    audit = "DemonstrandumTests.Axioms"
    if check_audit_command(audit, tokenize("#rests_on_holes Demonstrandum Quod")):
        failures.append("self-test: audit of both libraries refused")
    for bad in ("", "-- #rests_on_holes Quod Demonstrandum", '"#rests_on_holes Quod Demonstrandum"',
                "#rests_on_holes Quod",
                "#rests_on_holes Quod Demonstrandum.Semantics", "#rests_on_holes QuodSchemes"):
        if not check_audit_command(audit, tokenize(bad)):
            failures.append("self-test: an incomplete audit is accepted")
    libraries = {"Quod": "quod", "DemonstrandumTests": "demonstrandum"}
    placed = [
        "Quod.Datum.Key", "Quod.Codec.Key", "QuodTests.Datum.Instance", "QuodTests.Codec.Key",
        "QuodTests.Support.Expect", "Demonstrandum.Game", "DemonstrandumTests.Game.Laws",
        "DemonstrandumTests.Axioms"]
    misplaced = ["QuodTests.Expect", "DemonstrandumTests.Codec.Key"]
    if check_tests(placed) or len(check_tests(placed + misplaced)) != 2:
        failures.append("self-test: the place of a test module is read wrongly")
    for path, refused in (
        ("quod/Quod/Datum/Key.lean", False), ("quod/Quod.lean", True),
        ("quod/Quod/Datum.Key.lean", True), ("quod/Quod/Datum.Key/Part.lean", True),
        ("quod/Other/Key.lean", True), ("scripts/Probe.lean", True),
        ("demonstrandum/DemonstrandumTests/Axioms.lean", False),
        # A folder that this script lists and no library of the package file builds.
        ("library/QuodLibrary/Hash/Spec.lean", True),
    ):
        if (module_of(Path(path), libraries)[0] is None) != refused:
            failures.append(f"self-test: the source {path} is read wrongly")
    good = (
        'defaultTargets = ["Quod"]\n\n[[lean_lib]]\nname = "Quod"\nsrcDir = "quod"\n'
        'globs = ["Quod.+"]\nrequiresModuleSystem = true\n')
    # The keys of a library in another order, with a narrower glob.
    narrowed = (
        'defaultTargets = ["Quod"]\n\n[[lean_lib]]\nname = "Quod"\nglobs = ["Quod.Datum.+"]\n'
        'srcDir = "quod"\nrequiresModuleSystem = true\n')
    unreplayed = good.replace('defaultTargets = ["Quod"]', "defaultTargets = []")
    if check_package(good) != ({"Quod": "quod"}, []):
        failures.append(f"self-test: a package file is refused: {check_package(good)[1]}")
    for label, text in (
        ("a library that takes a part of its root", narrowed),
        ("a library with the module system disabled", good.replace("true", "false")),
        ("a repeated library", good + good[good.index("[[lean_lib]]"):]),
        ("a library that is no default target", unreplayed), ("no library", ""),
        ("a file that is not TOML", "[[lean_lib"),
    ):
        if not check_package(text)[1]:
            failures.append(f"self-test: not refused in the package file: {label}")
    failures += published_self_test()
    return failures


def main() -> int:
    failures = self_test()
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    libraries, findings = check_package((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    modules: dict[str, list[Import]] = {}
    public: dict[str, frozenset[str]] = {}
    for path in lean_sources():
        module, refusal = module_of(path, libraries)
        if module is None:
            findings.append(refusal)
            continue
        tokens = tokenize(path.read_text(encoding="utf-8"))
        findings += check_header(module, tokens)
        modules[module] = read_imports(tokens)
        public[module] = read_public(tokens)
        if module in AUDITS:
            findings += check_audit_command(module, tokens)
        if module in PROOF_IMPORTS:
            findings += check_shown(module, tokens)
    findings += check_modules(modules, public)
    if findings:
        print("\n".join(f"error: {finding}" for finding in findings), file=sys.stderr)
        return 1
    print(f"layers: {len(modules)} modules, imports and audit coverage checked")
    for root in STATEMENTS:
        read = reached(without_proofs(modules, PROOF_IMPORTS), root) & modules.keys()
        print(f"{root} reaches {len(read)} project modules, all in the permitted layers")
    for root in published_roots(modules):
        beside = ", proofs among them" if root in PUBLISHED_WITH_PROOFS else ""
        count = len(publicly_read(public, root))
        print(f"{root} imports {count} project modules in public{beside}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
