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

`just check` runs `scripts/check_holes.py`, which builds nothing and refuses:

- a `sorry` outside a hole, and `sorryAx` or `admit` anywhere;
- the option `warn.sorry` set in any other way, or in a Lake file;
- a hole that holds no `sorry`, and a marker outside the comment of a hole;
- an `axiom`, and the option `debug.skipKernelTC`;
- what the kernel does not check, or what has no body: `opaque`, `partial`, `unsafe`,
  `implemented_by`, `extern` and `native_decide`;
- a hole that is a definition inside an exposed section without `@[no_expose]`;
- a difference between the holes of the sources and the table below;
- a module of a library that the test `DemonstrandumTests.Axioms` does not import.

So a new hole is a new row in a pull request, and a pull request that fills a hole removes
its row, its option and its marker.

## What a hole means for a theorem

A theorem that reaches a hole is not a result: Lean reports the axiom `sorryAx` among the
axioms of that theorem. A statement about code is published only when its axioms are the
three of the [contribution guide](../.github/CONTRIBUTING.md#change-requirements), so a hole
blocks exactly the statements that depend on it.

The test `DemonstrandumTests.Axioms` imports every module of the two libraries and computes
this for every theorem and every definition that a module publishes, whatever its
namespace: one that rests on an axiom other than the
three is refused, and the ones that rest on a hole are listed in the test. A pull request
that fills a hole changes that list.

## The holes

No hole is open now.

| Marker | Declaration | Source | What is owed |
|---|---|---|---|

Parts that have no declaration yet are not holes and are not listed: the canonical bytes of
definitions, descriptions, linked items and schemes; the derivation of readable definitions;
the gate of a release; the printer; the frontend. Neither is a law that is owed and not yet
stated, as the law that the meaning of checked code never ends with a fault, or the law
between the cost of code and what its meaning performs: the documentation of a module says
what the module owes, in its paragraph `SKELETON`.
