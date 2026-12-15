# Proof assembly

A reader specifies the theorems to prove and the mathematical assumptions that
may be offered to an author. A library supplies an unordered catalog of Lean
declarations. The [resolver](../proofs/QuodProofs/Application.lean) builds a term
by matching conclusions and solving the resulting premises. It can use the same
rule more than once, build a record and then prove a property of that record,
or leave a mathematical premise to be filled later.

## Try it

Use a trusted checkout and trusted local Lean files. Building and assembling
execute code on the host. See the [development guide](development.md) for
prerequisites. Comparison needs `bwrap`. For a submission from someone else,
follow [independent verification](#independent-verification).

```bash
just test-proofs
examples=proofs/examples
just prove "$examples/equal-ratio.toml" "$examples/field-rules.toml"
just prove "$examples/split.toml" "$examples/split-rules.toml" --without associate
just prove "$examples/rounds.toml" "$examples/round-rules.toml"
```

| Reader and catalog | What the resolver has to do |
|---|---|
| [Registered goals](../proofs/examples/equal-ratio.toml) and [field rules](../proofs/examples/field-rules.toml) | Keep the [two original endpoints](selected-goals.md) and their different binder orders. Use a [uniqueness law](../schemes/QuodSchemes/EqualRatio/Algebra/UniqueChallenge.lean) in soundness and an [honest response law](../schemes/QuodSchemes/EqualRatio/Algebra/HonestResponse.lean) in completeness. |
| [Two fields](../proofs/examples/split.toml) and [split rules](../proofs/examples/split-rules.toml) | Derive the response law from [two independent inputs](../proofs/QuodProofsTests/Application/Response.lean) whose order in the reader differs from the order in the rule. Apply it once for the original completeness theorem and twice for a conjunction over independent fields. Withholding associativity leaves one request shared across all three uses. |
| [Rounds](../proofs/examples/rounds.toml) and [composition rules](../proofs/examples/round-rules.toml) | Assemble the [four interaction goals](../proofs/QuodProofsTests/Application/Rounds.lean) without any mathematical requests. The first two fix the backward maps and the error functions for a sequence and an iteration. The third requires one completeness record preserving every predicate on the messages of the original speaker. The last asks for a record and a bound on its own error. |

For the last goal the first round passes its output to a loop of `n` rounds.
The two challenge sizes `A` and `B` vary independently. The target specifies
the interaction, boundary relations and bound `1/A + n * (1/B)`. It leaves the
intermediate relation, backward maps and error function to the proof.
`Export.seq` and `Export.iterate` construct the record using
[the existing round evidence](../schemes/QuodSchemes/RepeatedRound/Protocol.lean).
The sequence and iteration bounds apply to this record at every claim and
path. The count and starting index are symbolic, including the empty loop.

These four theorems concern ideal interactions. The soundness goals explicitly
assume the interpretation's equality of bytes. A condition on the speaker's
messages gives no equality with a deployed prover. The equal-ratio goals reach
the registered model through the existing [soundness](../schemes/QuodSchemes/EqualRatio/Soundness/Rule.lean)
and [completeness](../schemes/QuodSchemes/EqualRatio/Completeness/Rule.lean)
proofs. The resolver does not yet infer a decomposition from a linked source
description, synthesize a new deployment argument or verify a native binary.

## Answer a mathematical request

In the same shell, keep the reader's demand and try withholding a library answer.

```bash
out=$(mktemp -d)
reader="$examples/equal-ratio.toml"
rules="$examples/field-rules.toml"
python3 scripts/proof_gate.py freeze "$reader" "$out/goals.demand"
just prove "$reader" "$rules" --without unique \
  --requests "$out/Questions.lean" --out "$out/partial.ndjson"
```

Completeness closes. Soundness now has a premise for uniqueness of a challenge.
The command checks both conclusions and writes the missing proposition as
`Requests.unique`, together with an equality by `rfl` to its public interface.
The [example answer](../proofs/QuodProofsTests/EqualRatio/Author.lean) uses
only field mathematics. It recovers the common multiplier from the difference
of two responses divided by the difference of the challenges.

```bash
just prove "$reader" "$rules" \
  --answer unique proofs/QuodProofsTests/EqualRatio/Author.lean \
    QuodProofsTests.EqualRatio.separate --out "$out/closed.ndjson"
python3 scripts/proof_gate.py verify "$out/goals.demand" "$out/closed.ndjson"
```

An answer file may also import the regenerated `ProofRequests` module directly.
For example, after `--without honest`, use `--answer honest FILE Answer.response`
with this file.

```lean
module
public import ProofRequests

public theorem Answer.response : Requests.honest := by
  intro F inst g x r c
  rw [add_mul, mul_assoc]
```

A file can declare several answers. Repeat `--answer KEY FILE THEOREM` and
give the fully qualified public names. Each selected theorem must be declared
by the specified module alone and have the requested type. A missing default
produces a request automatically. An invalid answer or a broken library build
stops assembly. A partial export proves implications and any already closed
goals. Only an export containing every closed goal passes `verify`.

Use new paths for outputs. The command stages all copies before publishing
by hard links, preserving existing files. It never edits the author's files.

## Add a reader or a library

Both files are version 1 TOML. Their values name Lean declarations and
modules. Use ordinary dotted identifiers and simple keys for inputs.

| File | Field | Meaning |
|---|---|---|
| Reader | `imports` | Modules defining the targets. The independent closed challenge reads only these and the reader helper with the Lean toolchain. |
| Reader | `targets` | A nonempty table from required theorem name to an exposed, closed `def` of type `Prop`. The [reader helper](../proofs/QuodProofs/Demand.lean) takes the definition body once, preserving its binders. Reserve the suffixes `.pending` and `.conditional` for generated declarations. |
| Reader | `math`, `inputs` | Optional mathematical modules and a table from input key to an exposed, closed proposition defined in those modules. Each proposition has one key. Use a mathematical interface that imports no proof of the target. |
| Catalog | `imports`, `rules` | Modules and the names of available constructors, definitions and theorems. The same set is offered at every target and premise. |
| Catalog | `answers` | Optional table from a mathematical proposition's qualified name to a pair of module and theorem names. A renamed input key still selects the same proof. |

The reader owns the meaning and admissibility of the mathematical interface.
The checker can verify the exact proposition. Deciding whether it is the
right mathematical abstraction for this application requires review.

### How the resolver chooses

1. Start with an empty local context. Introduce the permitted propositions as
   facts. A determined proposition can close by an assumption from this list
   or from the target itself. The reader can choose a finer interface by
   supplying the laws below an intermediate lemma, as in the split example.
2. Index rules by the written head of the conclusion after its binders.
   Introduce a function's binders before using a rule for its named result.
   For example, introduce `h : P` in `P → P ∧ P` so both children of
   `And.intro` can use it. A rule ending in a predicate parameter applied
   to arguments can match a function goal before introduction if at least
   one result binder remains. This lets a theorem propagate a predicate on
   messages without matching arbitrary goals by assigning a constant predicate.
3. Try each candidate in a separate Lean state. Commit only a unique match.
   Unification shares arguments across premises. Solve determined witnesses
   before properties of those witnesses. Use reducible transparency and allow
   the supplied record constructions and their projections to reduce.
4. Abstract only the offered facts that occur in the term, once each, in the
   reader's declaration order. The resulting function is checked in Lean.
   The trace prints applications, including multiple uses of the same rule.

This procedure deliberately has no global search for proofs. Ambiguity, a
cycle, an undetermined argument, an unsupported step or the depth limit of
128 stops resolution. A direct reference to a closed theorem, even after
eta expansion, cannot serve as the derived proof. A missing structural rule
never becomes a new assumption. A refusal concerns this catalog and procedure.
It does not establish that the goal is false or that the requested mathematical
laws are necessary.

## Independent verification

Keep the reader's trusted script, toolchain, frozen demand and its digest.
Run only `python3 scripts/proof_gate.py verify READER.demand SUBMISSION.ndjson`
on an untrusted submission. Version 1 of the demand stores the full list of
required roots in a JSON header line followed by the Lean challenge export.
The reader fixes that file. A solver-supplied demand could change the question.
Verification reads both exports as data and prints digests of the bytes checked.

Record the source revision alongside a frozen demand. A refactor can change
the name of a generated pattern matcher even when the enclosing definition
still returns the same value on every input. Comparison can then reject an
older submission. Keep the old demand. To diagnose a mismatch, compare the
unmodified library at the new revision against it, then compare the proposed
proofs against that library. Review any change to the definitions before
freezing a separate demand for the new revision.

The [assembler](../scripts/assemble_proofs.py) creates genuine implications
in a process that imports neither the registered answers nor the closed
theorems. A fresh process reconstructs the checked headers from the reader's
definitions. The printed requests must elaborate against the mathematical
imports alone and agree with those definitions by `rfl`. Before loading any
answer the assembler checks the conditional export. It checks again after
applying the answers. Each exported result must bring in its conditional theorem
through its dependencies. The conditional and pending names are distinct from
the closed names.

The [gate](../scripts/proof_gate.py) uses the pinned
[Lake comparator](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
Only the challenge uses temporary proof stubs. The solution is replayed with
the default Lean kernel. Comparison checks the types, the definitions they
depend on and the fixed axiom policy of `propext`, `Quot.sound` and
`Classical.choice`, with no definition holes. The result concerns the selected
roots and their dependencies. An unrelated [open proof](holes.md) elsewhere
in the project does not block it. Independent verification accepts any valid
proof of those roots. It gives no guarantee about a submitter's source files
or method of proof. See Lean's [validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

`just check` runs the build-free checks. `just test-proofs` builds the
[combined catalog tests](../proofs/QuodProofsTests/Application/Selection.lean),
including reversal, rule removal and changes to the bound and speaker.
`just check-proof-gate` runs the [export tests](../scripts/test_proof_gate.py).
The controls include exchanging two true theorems, weakening a referenced
definition and replacing pending laws with impossible premises. Each passes
standalone replay and fails independent comparison.
