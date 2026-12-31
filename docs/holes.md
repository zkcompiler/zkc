# Holes

The branch `next` is built top-down: the data types, the signatures that cross a part and the
statements that other parts use come first, and compile together, before the bodies behind
them are written. A body that is still open is a *hole*: a declaration whose body is `sorry`.
This page lists every hole. A list with no row says that no declared body is open. It does
not say that the rebuild is complete: a part with no declaration yet is not a hole, and a law
that is owed and not yet stated is named in the documentation of its module.

## The form of a hole

```lean
set_option warn.sorry false in
/-- What the declaration is.

HOLE(<name>): what is owed. -/
def <declaration> ... := sorry
```

The option covers that one declaration, the marker is in its documentation comment, and the
declaration starts in the first column. A definition that is a hole is not exposed
(`@[no_expose]`) where another module could otherwise unfold it, since any two uses of an
open body would then be equal by definition.

## What is checked

`just check` runs `scripts/check_holes.py`, which builds nothing. It refuses a hole of another form
and a difference between the holes of the sources and the table below. The text at its head has all
that it refuses.

So a new hole is a new row in a pull request, and a pull request that fills a hole removes
its row, its option and its marker.

The script reads the text of the sources, so it is a first layer and not a guarantee: a
way around the kernel that it does not name passes it. What the kernel accepted is known
only from a build, and the axiom audits report the axioms that the
elaborator recorded, which a declaration added with the kernel's check turned off does not
have. Such a declaration is refused by `just check-sandbox`, which replays every declaration
of the libraries and of their tests through the kernel; that check also refuses a hole, so it
passes only while the table below is empty. The continuous integration runs this source check
and builds no Lean, so a build, that test and the sandboxed check are run by whoever changes
the libraries.

## What a hole means for a theorem

A theorem that reaches a hole is not a result: Lean reports the axiom `sorryAx` among the
axioms of that theorem. A statement about code is published only when its axioms are the
three of the [contribution guide](../.github/CONTRIBUTING.md#change-requirements), so a hole
blocks exactly the statements that depend on it.

`DemonstrandumTests.Axioms` imports every module of `Quod` and `Demonstrandum`.
`QuodLibraryTests.Axioms` and `QuodSchemesTests.Axioms` do the same for the units
and schemes respectively. Each audit checks the exported theorems and definitions
of its modules regardless of namespace. It refuses axioms beyond the three above
and lists any declarations that depend on a hole. A pull request that fills a
hole changes that list.

An audit also reports what each hole states, with `#hole_statements`: a digest of the
statement, and a digest of the statement together with every declaration of this package that it
is stated over, through any chain of them. Each is SHA-256 of the terms written with every
numeral, string and name in full, and of each declaration's name, what it is and its universe
parameters in order: a definition with its body, a theorem with what it states and not its proof.
A pull request that restates a hole changes the first digest, and one that changes a declaration
under a hole's statement changes the second, so each has a line of the audit in its diff.

A hole that is stated over a definition whose body the audit does not see has no digest: the
command refuses it and names the definition. The audit then opens the module of the definition with
`import all`, and `scripts/check_layers.py` lists what it opens. So a change of the body of any
definition of this package that is under a hole's statement shows. Of an opaque definition no module
sees the body, so a hole that is stated over one is refused in every audit.

What a term names of the toolchain's `Init` and `Std`, or of `Batteries`, `Mathlib`, `Cslib`,
`PolyFun`, `ToMathlib` and `VCVio`, which are libraries of other packages, is in a digest by name
alone, so a change of what such a name stands for does not show. The toolchain file and the manifest
fix it. A hole that is stated over a declaration of a library that is neither among these nor of
this package, such as `Lean`, is refused.

A new name does show: where a declaration or a universe parameter is renamed the digest changes,
though the statement may say what it said. The digests say that a statement changed and not whether
it still says what is wanted: that is read at the declaration.

## The holes

The table is the one place that says which declarations are open, and what each owes; the
audits report which declarations rest on them.

| Marker | Declaration | Source | What is owed |
|---|---|---|---|

## Bodies that stand in

A definition whose body is a value that stands for a part not yet built is not a hole by the
form above, and the table does not list it. One such body makes statements false, not open:

| Declaration | Source | What stands in | What it makes false |
|---|---|---|---|
| `Demonstrandum.property` | `Demonstrandum/Statement/Template.lean` | no template for the keys of the two zero-knowledge properties and of strong unforgeability | the statement of a goal with one of those properties |

Parts that have no declaration yet are not holes and are not listed: [the page on the
architecture](architecture.md#what-has-no-code-yet) has them. Neither is a law that is owed and not
yet stated: the documentation of a module says what the module owes, in its paragraph `SKELETON`.
