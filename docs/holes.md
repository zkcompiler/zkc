# Holes

The branch `next` is built top-down: the data types, the signatures that cross a part and the
statements that other parts use come first, and compile together, before the bodies behind
them are written. A body that is still open is a *hole*: a declaration whose body is `sorry`.
This page lists every hole. It is empty when the rebuild is complete.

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

| Marker | Declaration | Source | What is owed |
|---|---|---|---|
| `datum.check.definition` | `Def.check` | `quod/Quod/Datum/Check.lean` | the rules of a definition that the printer prints |
| `datum.check.package` | `Package.check` | `quod/Quod/Datum/Check.lean` | the rules of a package |
| `datum.check.description` | `Description.check` | `quod/Quod/Datum/Check.lean` | the rules of a description of an interaction |
| `datum.link.reach` | `Store.reach` | `quod/Quod/Datum/Link.lean` | everything that a linked item reaches |
| `datum.scheme.tag` | `Scheme.tag` | `quod/Quod/Datum/Scheme.lean` | the tag of a scheme |
| `semantics.core` | `coreFunction` | `demonstrandum/Demonstrandum/Semantics/Spec/Signature.lean` | the meaning of the core functions of the formats and of a coin from bytes (the two of a sequence are real) |
| `semantics.cost` | `cost` | `demonstrandum/Demonstrandum/Semantics/Spec/Eval.lean` | the cost of code |
| `semantics.instantiate` | `eval_instantiate` | `demonstrandum/Demonstrandum/Semantics/Instantiate.lean` | the proof of the law of instantiation |
| `security.games` | `property` | `demonstrandum/Demonstrandum/Security/Spec/GoalStatement.lean` | the game of each property |
| `security.reduction` | `solver` | `demonstrandum/Demonstrandum/Security/Spec/GoalStatement.lean` | the player that a reduction builds |
| `security.stateRestoration` | `RoundByRound.stateRestoration_of_errors` | `demonstrandum/Demonstrandum/Security/StateRestoration.lean` | the proof of the route from round by round to state restoration |
| `security.commitment` | `Package.committed_le` | `demonstrandum/Demonstrandum/Security/Commitment.lean` | the proof of the law of the commitment route |
| `security.line` | `Line.nonInteractive_le` | `demonstrandum/Demonstrandum/Security/Line.lean` | the proof of the law of the route of a line |
| `security.salt` | `RoundByRound.salted` | `demonstrandum/Demonstrandum/Security/Oracle.lean` | the round-by-round record at every salt from the one with no salt |

Parts that have no declaration yet are not holes and are not listed: the canonical bytes of
definitions, descriptions, linked items and schemes; the derivation of readable definitions;
the gate of a release; the printer; the frontend.
