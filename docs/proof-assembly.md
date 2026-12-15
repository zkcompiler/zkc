# Proof assembly

The [equal-ratio goals](selected-goals.md) are soundness at position zero and
completeness at position one. The field, its instances, the generated programs,
the typed random oracle and the error expressions are the same as for the
registered proofs. Each application has one mathematical input.

| Goal | Mathematical input | Where it enters |
|---|---|---|
| Soundness | [Uniqueness of the challenge](../schemes/QuodSchemes/EqualRatio/Algebra/UniqueChallenge.lean) for an unrelated claim at a fixed commitment | [The interaction bound](../schemes/QuodSchemes/EqualRatio/Protocol/Bound.lean) specializes the law to two passing transcripts. [The rule](../schemes/QuodSchemes/EqualRatio/Soundness/Rule.lean) carries the bound through state restoration. |
| Completeness | [The honest response equation](../schemes/QuodSchemes/EqualRatio/Algebra/HonestResponse.lean) at one base | [The rule](../schemes/QuodSchemes/EqualRatio/Completeness/Rule.lean) uses the same equation at both bases and carries the checks through the shared cache. |

Both inputs are [ordinary Lean propositions](../schemes/QuodSchemes/EqualRatio/Algebra.lean)
over arbitrary fields. These sufficient hypotheses need no sampler, finiteness
assumption or nonzero base. A request describes the proof route. Failing to solve
it says nothing about whether a different route could prove the goal.

## Try it

Use a trusted checkout and trusted local answer files for these commands. They
elaborate Lean code on the host. The [development guide](development.md) gives
the prerequisites. The comparisons need `bwrap`.

```bash
just test-proofs
just prove-equal-ratio
```

The second command freezes a demand, applies both library proofs and checks
the resulting theorems. To use the same reader's demand across several runs,
create a new output directory outside the repository. The following commands
use Bash.

```bash
out=$(mktemp -d)
python3 scripts/proof_gate.py freeze "$out/demand.ndjson"
just prove-equal-ratio --challenge "$out/demand.ndjson" \
  --without soundness --requests "$out/EqualRatioRequests.lean" \
  --out "$out/partial.ndjson"
```

This checks completeness and a **conditional** soundness theorem. There is
one request. The generated file defines `Requests.soundness` and contains no
proof placeholder. For two responses `z` and `w` at distinct challenges `c`
and `d`, the candidate common multiplier is `(z - w) / (c - d)`.
An [example answer](../proofs/QuodProofsTests/EqualRatio/Author.lean) proves
the law using only the field interface and Mathlib.

```bash
just prove-equal-ratio --challenge "$out/demand.ndjson" \
  --answer soundness proofs/QuodProofsTests/EqualRatio/Author.lean \
    QuodProofsTests.EqualRatio.separate --out "$out/closed.ndjson"
python3 scripts/proof_gate.py verify "$out/demand.ndjson" "$out/closed.ndjson"
```

A local answer can use the field interface as in the example, or
`public import EqualRatioRequests` and prove `Requests.soundness` directly.
Use a public theorem in a file with a `module` header. Give its full name.
The file must declare that theorem itself. Repeating `--answer` with the
same file and a different theorem lets one file answer both requests.

The assembler regenerates both field propositions for local proofs on every
run. A file that answers both questions still works when you select only one
of its answers and let the library solve the other. The report and `--requests`
file show only the pending propositions. You can repeat `--without` for
different goals. A successful partial run establishes the displayed
implications and any closed goals. `verify` always requires both closed goals.

The assembler reads the supplied files and keeps its generated modules in a
temporary directory. Use new paths for outputs. It finishes writing all
copies before publishing each by a hard link in its destination directory.
Existing files are never overwritten.

The reader fixes which goals exist. A goal with no library entry produces a
request automatically, and a local answer can fill it. `--without` deliberately
leaves a goal pending even when a library proof exists. A registered proof
that fails to build is an error. The assembler never hides such a failure by
turning it into an author request.

For example, after `--without completeness` this entire file is a valid answer
to the generated request. Supply it with `--answer completeness FILE Answer.response`.

```lean
module
public import EqualRatioRequests

public theorem Answer.response : Requests.completeness := by
  intro F inst g x r c
  rw [add_mul, mul_assoc]
```

## What is checked

1. The [reader](../scripts/proof_gate.py) fixes theorem names, full types,
   approved mathematical interfaces and the permitted axioms `propext`,
   `Quot.sound` and `Classical.choice`. The
   challenge imports only the scheme specification and field propositions.
   In the [Lake comparator](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
   convention, its temporary theorem headers have `sorry` bodies. The challenge
   is never imported as a proof. Submitting the challenge as a solution fails.
2. [Selection](../proofs/QuodProofs/EqualRatio.lean) applies the same two
   conditional rules as the registered theorems. An
   [application](../proofs/QuodProofs/Application.lean) of a rule `L → T`
   carries `L` and a function taking evidence of `L` to `T`. Its import closure
   excludes both library answers and the original closed theorems.
3. Before loading answers, the [assembler](../scripts/assemble_proofs.py)
   asks Lean to print the actual premise of each selected application.
   A separate module elaborates the field expressions. Each conditional
   theorem must consume that expression with `rfl` at its use site and have
   the independently required type `L → T`. This catches a rendering that
   changes the proposition even if both expressions happen to be true.
4. A local check requires the named theorem to have exactly one declaring
   module, the selected one, and to prove the corresponding field law.
   This avoids selecting a different proof by import order. The assembler
   applies the checked conditional theorem to the selected proof to obtain
   `T`. It exports one result per goal, the conditional theorem for a pending
   goal and the closed theorem otherwise. It checks both conditional theorems
   against the challenge even when all answers are supplied. In that case
   they have to occur in the dependencies of the exported results. Merely
   importing the rules beside independently proved results fails this check.
5. The reader compares the required theorem statements and the definitions
   reached from them, checks the allowed axioms and replays the submitted
   export with Lean's default kernel. The configuration has no definition
   holes. A partial theorem has its own name. A successful check concerns the
   selected roots in the export, including their dependencies. An unrelated
   [open proof](holes.md) elsewhere in the repository does not block it.

For an untrusted submission, freeze the challenge in a separate trusted checkout,
retain the challenge and its digest, and run only `verify` on the submitted export.
Use the reader's own script, pinned toolchain and challenge. Accepting a challenge
provided by the solver would also let the solver change the request. The printed
digests identify the bytes checked. A successful comparison certifies the
requested theorems. A solver may prove them by any valid route. Provenance of
an external source, the solver's choice of proof and correspondence to a native
binary are outside this check. See Lean's [validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

`just check` tests selection and output handling without building Lean.
`just check-proof-gate` exercises the [comparison controls](../scripts/test_proof_gate.py).
Three examples pass standalone kernel replay and fail comparison. They exchange
two true theorems, weaken the body of `statement`, or redefine both pending
field laws as `False` while retaining the conditional headers. The tests also
check the original imports, an extra premise under a closed name, a hidden
axiom, open proofs, a missing root, altered renderings, swapped files,
duplicate proof names and replacement of each library answer.
[Lean tests](../proofs/QuodProofsTests/EqualRatio/Pending.lean) exercise
the rendering and [the resumed application](../proofs/QuodProofsTests/EqualRatio/Resume.lean)
at different service and error selections.

This example fixes the rule choices and deployment. Computing rules for a
composed parent, compiling surface syntax, and verifying a native implementation
remain separate work.
