import Zkc.Tests.Core.Deployment.LineRetries
import Zkc.Tests.Core.Deployment.LineCarries
import Zkc.Core.Scheme.LinesComplete
import Zkc.Core.Run.Execute
import Zkc.Kernel.Normal

/-!
Completeness of a scheme on a run, at the fixtures.

`Lines.complete_on_run` has hypotheses about runs of the protocol under a scheme's lines. Each
is met here at a record of the fixtures, at the witness `7` and the statement `13` unless
said, in the world where the coins are derived and, for one, in the world that asks a
service. The runs are evaluated (`runProtocol`) and are
runs of the protocol by the evaluator's soundness; the wire of each run, as the prover has it,
is what the evaluation gives (`Lines.sent`), and the kernel finds it equal to a wire written
out. For the first two records that is the wire that the tests of the transport wrote by hand
(`schnorrSent`, `compactSent`, in `LineCarries.lean`), so that what those tests prove of a
hand-written wire is here proved of the wire of a run; the other wires are written out here.

- The Schnorr scheme, read as it comes (`schnorr_complete`): no retry, nothing recovered.
- The scheme with its challenge carried and its commitment recovered (`compact_complete`): the
  layout is read whole, so the theorem uses the order of what the proof holds and the
  recovery, which computes the commitment of this run (`compact_recovers`).
- The retried scheme (`retry_complete`): the protocol at the number `0` stops naming the prover
  with the reason `abort`, on a run whose wire, the commitment and the told challenge, crosses;
  at the number `1` it returns.

- The authored scheme (`authored_complete`): no transcript and so no line; the two roles
  compute the challenge themselves, and the wire has no told value.
- A scheme whose entry applies a callee of two blocks (`blocks_complete`): two rounds at the
  same sites under the two blocks' frames, so four messages at two slots and two coins at one,
  against a source whose nonce differs by the block, so that the two rounds differ.
- A retried scheme whose abort reads the public coin (`coin_abort_complete`), at the witness
  `10` and the statement `12`: the prover aborts where the challenge is `2`, which it is at
  the attempts `0` and `1`; the attempt `2` returns. The challenge `2` of the two aborted
  attempts apart, no two of the three nonces, the three commitments, the returning attempt's
  challenge and response, the witness and the statement are one number. The protocol is not
  complete for every challenge, and the theorem is of the run.
- The Schnorr scheme in the world that asks a service (`asked_complete`), where the service's
  answer makes another challenge than the one that the scheme derives.

A control (`other_recovery_is_not_the_runs`): a record whose recovery gives the statement's
point. The protocol under its lines returns, the theorem's hypothesis on the recovery
(`Lines.Recovers`) is false of that run, whose commitment is another point, every other
hypothesis of the theorem holds of that run (`other_recovery_meets_the_rest`), and the verifier
refuses the prover's proof (a native row).

Each conclusion is that the prover of the scheme, alone against the source, returns its part of
the run's result with a proof, and the verifier, alone on that proof, returns its part.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 16000

/-! ## A run of a protocol, read off an evaluation -/

section
variable {V : Vocabulary} {M : Model V} {source : Source M} {A α : Type}

/-- A result that the evaluator reaches is the result of a run of the protocol, with what is
read of its events and its result. -/
theorem grun_returned_of_run (p : Protocol M A) (limit : Nat)
    (read : List (Event M) → A → Option α) {a : α}
    (evaluated : (match runProtocol M source p limit with
      | some (events, .returned out) => read events out
      | _ => none) = some a) :
    ∃ events out, GRun M source p events (.returned out) ∧ read events out = some a := by
  cases ran : runProtocol M source p limit with
  | none => rw [ran] at evaluated; cases evaluated
  | some pair =>
      obtain ⟨events, e⟩ := pair
      rw [ran] at evaluated
      cases e with
      | returned out => exact ⟨events, out, runProtocol_sound M source limit p ran, evaluated⟩
      | stopped who why => cases evaluated

/-- A stop that the evaluator reaches is the stop of a run of the protocol, with what is read
of its events, of whom the stop names and of the stop. -/
theorem grun_stopped_of_run (p : Protocol M A) (limit : Nat)
    (read : List (Event M) → List Role → Stop → Option α) {a : α}
    (evaluated : (match runProtocol M source p limit with
      | some (events, .stopped who why) => read events who why
      | _ => none) = some a) :
    ∃ events who why, GRun M source p events (.stopped who why) ∧
      read events who why = some a := by
  cases ran : runProtocol M source p limit with
  | none => rw [ran] at evaluated; cases evaluated
  | some pair =>
      obtain ⟨events, e⟩ := pair
      rw [ran] at evaluated
      cases e with
      | returned out => cases evaluated
      | stopped who why =>
          exact ⟨events, who, why, runProtocol_sound M source limit p ran, evaluated⟩

end

/-! ## The Schnorr scheme, read as it comes -/

/-- The inputs of the Schnorr scheme's entry at the witness `7` and the statement `13`. -/
noncomputable def schnorrValues : HList (LVal deployModel) schnorrLines.entry.ins :=
  (schnorrInputs schnorrLines.entry.ins 7 13).get (by decide +kernel)

/-- The scheme declares no retry and no samples, and recovers nothing. -/
theorem schnorr_plain :
    schnorrLines.declaration.retry = none ∧ schnorrLines.declaration.samples.isEmpty = true ∧
      schnorrLines.recovered = [] :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- **The protocol under the Schnorr scheme's lines returns, and the prover's wire of that run
is `schnorrSent`**: the commitment `9`, the challenge `2` told at the prover's occurrence, the
response `8`. -/
theorem schnorr_run :
    ∃ events out,
      GRun deployModel (fixedNonceSource 5)
        (schnorrLines.protocolAt deployModel .derived schnorrValues 0) events (.returned out) ∧
        schnorrLines.sent events = schnorrSent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := fixedNonceSource 5)
      (schnorrLines.protocolAt deployModel .derived schnorrValues 0) 512
      (fun events _ => some (schnorrLines.sent events)) (a := schnorrSent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The Schnorr scheme is complete on that run**: every hypothesis of
`Lines.complete_on_run` is met at this record. -/
theorem schnorr_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (fixedNonceSource 5) schnorrLines.prover
        (schnorrLines.proves deployModel .derived
          (hideAll deployModel schnorrLines.prover schnorrValues)) recordP
        (.returned (hideAll deployModel schnorrLines.prover out, proof)) ∧
      Alone deployModel (fixedNonceSource 5) schnorrLines.verifier
        (schnorrLines.verifies deployModel .derived
          (hideAll deployModel schnorrLines.verifier schnorrValues) proof) recordV
        (.returned (hideAll deployModel schnorrLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := schnorr_run
  refine ⟨out, schnorrLines.complete_on_run deployModel .derived schnorrValues
    (fixedNonceSource 5) 0 schnorr_plain.2.1 schnorr_layout_lawful (by decide +kernel)
    (fun bound site declared => by rw [schnorr_plain.1] at declared; cases declared)
    (fun j before => absurd before (Nat.not_lt_zero j)) run ?_ ?_⟩
  · rw [wire]
    exact ⟨(by decide : (9 : Nat) < 23), (by decide : (2 : Nat) < 11),
      (by decide : (8 : Nat) < 11), trivial⟩
  · exact schnorrLines.recovers_of_none deployModel schnorr_plain.2.2 _ _

/-! ## The scheme with its challenge carried and its commitment recovered -/

/-- The inputs of that scheme's entry at the witness `7` and the statement `13`. -/
noncomputable def compactValues : HList (LVal deployModel) compactLines.entry.ins :=
  (schnorrInputs compactLines.entry.ins 7 13).get (by decide +kernel)

/-- The scheme declares no retry and no samples, and its statement at those inputs is the
point `13`. -/
theorem compact_plain :
    compactLines.declaration.retry = none ∧ compactLines.declaration.samples.isEmpty = true ∧
      statementValues deployModel compactLines.prover compactLines.prover compactLines.verifier
        (hideAll deployModel compactLines.prover compactValues) = [⟨dPoint, (13 : Nat)⟩] :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- **The protocol under that scheme's lines returns, and the prover's wire of that run is
`compactSent`**: the commitment `9`, the challenge `8`, the response `6`. -/
theorem compact_run :
    ∃ events out,
      GRun deployModel (fixedNonceSource 5)
        (compactLines.protocolAt deployModel .derived compactValues 0) events (.returned out) ∧
        compactLines.sent events = compactSent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := fixedNonceSource 5)
      (compactLines.protocolAt deployModel .derived compactValues 0) 512
      (fun events _ => some (compactLines.sent events)) (a := compactSent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The scheme whose layout is read whole is complete on that run**: the recovery computes
the commitment of the run from the statement and what the proof holds of the run's wire. -/
theorem compact_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (fixedNonceSource 5) compactLines.prover
        (compactLines.proves deployModel .derived
          (hideAll deployModel compactLines.prover compactValues)) recordP
        (.returned (hideAll deployModel compactLines.prover out, proof)) ∧
      Alone deployModel (fixedNonceSource 5) compactLines.verifier
        (compactLines.verifies deployModel .derived
          (hideAll deployModel compactLines.verifier compactValues) proof) recordV
        (.returned (hideAll deployModel compactLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := compact_run
  refine ⟨out, compactLines.complete_on_run deployModel .derived compactValues
    (fixedNonceSource 5) 0 compact_plain.2.1
    (toyLayout_lawful compactLines compact_over_the_fixtures.1 compact_over_the_fixtures.2)
    (by decide +kernel)
    (fun bound site declared => by rw [compact_plain.1] at declared; cases declared)
    (fun j before => absurd before (Nat.not_lt_zero j)) run ?_ ?_⟩
  · rw [wire]
    exact ⟨(by decide : (9 : Nat) < 23), (by decide : (8 : Nat) < 11),
      (by decide : (6 : Nat) < 11), trivial⟩
  · unfold Lines.Recovers
    rw [wire, compact_plain.2.2]
    exact compact_recovers

/-! ## The retried scheme -/

/-- The inputs of the retried scheme's entry at the witness `7` and the statement `13`. -/
noncomputable def retryValues : HList (LVal deployModel) retryLines.entry.ins :=
  (schnorrInputs retryLines.entry.ins 7 13).get (by decide +kernel)

/-- The retried scheme declares no samples and recovers nothing, and is over the fixtures'
program and layout. -/
theorem retry_plain :
    retryLines.declaration.samples.isEmpty = true ∧ retryLines.recovered = [] ∧
      retryLines.admitted = admittedSuite ∧ retryLines.layout.module = toyLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The prover's wire of the attempt that aborts, against the nonce `3`: the commitment `8`
and the challenge `9` told at the prover's occurrence. -/
def retryAborted : Transport.Wire deployModel :=
  [.message ⟨[], ⟨412⟩⟩ dPoint (8 : Nat),
    .told ((⟨[], ⟨413⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (9 : Nat)]

/-- The prover's wire of the attempt that returns, against the nonce `4`: the commitment `16`,
the challenge `5` and the response `4 + 5 · 7 = 6`. No value of the one attempt is a value of
the other, and nonce, challenge, response and witness are four numbers. -/
def retrySent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨412⟩⟩ dPoint (16 : Nat),
    .told ((⟨[], ⟨413⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (5 : Nat),
    .message ⟨[], ⟨420⟩⟩ dScalar (6 : Nat)]

/-- **The protocol under the retried scheme's lines, at the number `0`, stops naming the
prover with the reason `abort`**, and the prover's wire of that run is the commitment and the
told challenge. -/
theorem retry_first_run_aborts :
    ∃ events who why,
      GRun deployModel (noncesByAttempt [3, 4])
        (retryLines.protocolAt deployModel .derived retryValues 0) events (.stopped who why) ∧
        retryLines.prover ∈ who ∧ why.isAbort = true ∧ retryLines.sent events = retryAborted := by
  obtain ⟨events, who, why, run, read⟩ :=
    grun_stopped_of_run (source := noncesByAttempt [3, 4])
      (retryLines.protocolAt deployModel .derived retryValues 0) 512
      (fun events who why =>
        if retryLines.prover ∈ who ∧ why.isAbort = true then some (retryLines.sent events)
        else none)
      (a := retryAborted) (by kernel_rfl)
  by_cases named : retryLines.prover ∈ who ∧ why.isAbort = true
  · rw [ite_eq_left named] at read
    exact ⟨events, who, why, run, named.1, named.2, Option.some.inj read⟩
  · rw [ite_eq_right named] at read
    cases read

/-- **At the number `1` it returns**, and the prover's wire of that run has the response
too. -/
theorem retry_second_run_returns :
    ∃ events out,
      GRun deployModel (noncesByAttempt [3, 4])
        (retryLines.protocolAt deployModel .derived retryValues 1) events (.returned out) ∧
        retryLines.sent events = retrySent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := noncesByAttempt [3, 4])
      (retryLines.protocolAt deployModel .derived retryValues 1) 512
      (fun events _ => some (retryLines.sent events)) (a := retrySent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The retried scheme is complete on the run of its attempt `1`**: the attempt `0` aborts on
a run whose wire crosses, and the attempt `1` returns, against a source whose nonce differs by
the attempt. -/
theorem retry_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (noncesByAttempt [3, 4]) retryLines.prover
        (retryLines.proves deployModel .derived
          (hideAll deployModel retryLines.prover retryValues)) recordP
        (.returned (hideAll deployModel retryLines.prover out, proof)) ∧
      Alone deployModel (noncesByAttempt [3, 4]) retryLines.verifier
        (retryLines.verifies deployModel .derived
          (hideAll deployModel retryLines.verifier retryValues) proof) recordV
        (.returned (hideAll deployModel retryLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := retry_second_run_returns
  have commitment : (8 : Nat) < 23 := by decide
  have challenge : (9 : Nat) < 11 := by decide
  refine ⟨out, retryLines.complete_on_run deployModel .derived retryValues
    (noncesByAttempt [3, 4]) 1 retry_plain.1
    (toyLayout_lawful retryLines retry_plain.2.2.1 retry_plain.2.2.2) (by decide +kernel)
    (fun bound site declared => by
      rw [retry_declared] at declared
      cases declared
      exact retry_once)
    (fun j before => by
      obtain rfl : j = 0 := by omega
      obtain ⟨tried, who, why, stopped, named, aborted, first⟩ := retry_first_run_aborts
      exact ⟨tried, who, why, stopped, named, aborted, by
        rw [first]
        exact ⟨commitment, challenge, trivial⟩⟩)
    run ?_ ?_⟩
  · rw [wire]
    exact ⟨(by decide : (16 : Nat) < 23), (by decide : (5 : Nat) < 11),
      (by decide : (6 : Nat) < 11), trivial⟩
  · exact retryLines.recovers_of_none deployModel retry_plain.2.1 _ _

/-! ## The authored scheme -/

theorem authored_resolves : (linesOf authoredDecl).isSome = true := by decide +kernel

/-- The record of the authored scheme: a layout and no transcript, so no line. Both roles
compute the challenge from the statement and the commitment. -/
@[irreducible] noncomputable def authoredLines : Lines deployVocab :=
  (linesOf authoredDecl).get authored_resolves

/-- The inputs of the authored scheme's entry at the witness `7` and the statement `13`. -/
noncomputable def authoredValues : HList (LVal deployModel) authoredLines.entry.ins :=
  (schnorrInputs authoredLines.entry.ins 7 13).get (by decide +kernel)

/-- The authored scheme has no transcript, declares no retry and no samples, recovers nothing,
and is over the fixtures' program and layout. -/
theorem authored_plain :
    authoredLines.derived.isNone = true ∧ authoredLines.declaration.retry = none ∧
      authoredLines.declaration.samples.isEmpty = true ∧ authoredLines.recovered = [] ∧
      authoredLines.admitted = admittedSuite ∧
      authoredLines.layout.module = toyLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The prover's wire of the authored scheme's run: the commitment `9` and the response `4`,
and no told value. -/
def authoredSent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨612⟩⟩ dPoint (9 : Nat), .message ⟨[], ⟨620⟩⟩ dScalar (4 : Nat)]

/-- **The authored scheme's protocol returns**, with no line under it, and the prover's wire of
that run is its two messages. -/
theorem authored_run :
    ∃ events out,
      GRun deployModel (fixedNonceSource 5)
        (authoredLines.protocolAt deployModel .derived authoredValues 0) events
        (.returned out) ∧
        authoredLines.sent events = authoredSent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := fixedNonceSource 5)
      (authoredLines.protocolAt deployModel .derived authoredValues 0) 512
      (fun events _ => some (authoredLines.sent events)) (a := authoredSent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The authored scheme is complete on that run**: the theorem's path with no line. -/
theorem authored_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (fixedNonceSource 5) authoredLines.prover
        (authoredLines.proves deployModel .derived
          (hideAll deployModel authoredLines.prover authoredValues)) recordP
        (.returned (hideAll deployModel authoredLines.prover out, proof)) ∧
      Alone deployModel (fixedNonceSource 5) authoredLines.verifier
        (authoredLines.verifies deployModel .derived
          (hideAll deployModel authoredLines.verifier authoredValues) proof) recordV
        (.returned (hideAll deployModel authoredLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := authored_run
  refine ⟨out, authoredLines.complete_on_run deployModel .derived authoredValues
    (fixedNonceSource 5) 0 authored_plain.2.2.1
    (toyLayout_lawful authoredLines authored_plain.2.2.2.2.1 authored_plain.2.2.2.2.2)
    (by decide +kernel)
    (fun bound site declared => by rw [authored_plain.2.1] at declared; cases declared)
    (fun j before => absurd before (Nat.not_lt_zero j)) run ?_ ?_⟩
  · rw [wire]
    exact ⟨(by decide : (9 : Nat) < 23), (by decide : (4 : Nat) < 11), trivial⟩
  · exact authoredLines.recovers_of_none deployModel authored_plain.2.2.2.1 _ _

/-! ## Blocks under an application -/

theorem blocks_resolves : (linesOf blocksAppliedDecl).isSome = true := by decide +kernel

/-- The record of the scheme whose entry applies a callee of two blocks. -/
@[irreducible] noncomputable def blocksLines : Lines deployVocab :=
  (linesOf blocksAppliedDecl).get blocks_resolves

/-- Its inputs at the witness `4` and the statement `16`. -/
noncomputable def blocksValues : HList (LVal deployModel) blocksLines.entry.ins :=
  (schnorrInputs blocksLines.entry.ins 4 16).get (by decide +kernel)

theorem blocks_plain :
    blocksLines.declaration.retry = none ∧ blocksLines.declaration.samples.isEmpty = true ∧
      blocksLines.recovered = [] ∧ blocksLines.admitted = admittedSuite ∧
      blocksLines.layout.module = toyLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- An occurrence of the callee's round in a block: under the application and the block's
frame. -/
def inBlock (number key : Nat) : Occurrence :=
  ⟨[.application ⟨2730⟩, .iteration ⟨2700⟩ number], ⟨key⟩⟩

/-- The prover's wire of the run against a source whose nonce is `10` in the first block and
`6` in the second: the commitments `12` and `18`, the told challenges `9` and `8`, the
responses `10 + 9 · 4 = 2` and `6 + 8 · 4 = 5`, at the same sites under the two blocks' frames.
The two nonces, the two commitments, the two challenges, the two responses, the witness and
the statement are ten numbers, a point's and a scalar's among them. -/
def blocksSent : Transport.Wire deployModel :=
  [.message (inBlock 0 2712) dPoint (12 : Nat),
    .told ((inBlock 0 2713).under (.line Lines.tellsProver)) dScalar (9 : Nat),
    .message (inBlock 0 2716) dScalar (2 : Nat),
    .message (inBlock 1 2712) dPoint (18 : Nat),
    .told ((inBlock 1 2713).under (.line Lines.tellsProver)) dScalar (8 : Nat),
    .message (inBlock 1 2716) dScalar (5 : Nat)]

/-- **The protocol under that scheme's lines returns**, and the prover's wire of the run is the
two rounds, one a block. -/
theorem blocks_run :
    ∃ events out,
      GRun deployModel (noncesByBlock [10, 6])
        (blocksLines.protocolAt deployModel .derived blocksValues 0) events (.returned out) ∧
        blocksLines.sent events = blocksSent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := noncesByBlock [10, 6])
      (blocksLines.protocolAt deployModel .derived blocksValues 0) 1024
      (fun events _ => some (blocksLines.sent events)) (a := blocksSent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The scheme with blocks under an application is complete on that run**: two messages and
two coins are at one slot each, under different frames. -/
theorem blocks_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (noncesByBlock [10, 6]) blocksLines.prover
        (blocksLines.proves deployModel .derived
          (hideAll deployModel blocksLines.prover blocksValues)) recordP
        (.returned (hideAll deployModel blocksLines.prover out, proof)) ∧
      Alone deployModel (noncesByBlock [10, 6]) blocksLines.verifier
        (blocksLines.verifies deployModel .derived
          (hideAll deployModel blocksLines.verifier blocksValues) proof) recordV
        (.returned (hideAll deployModel blocksLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := blocks_run
  refine ⟨out, blocksLines.complete_on_run deployModel .derived blocksValues
    (noncesByBlock [10, 6]) 0 blocks_plain.2.1
    (toyLayout_lawful blocksLines blocks_plain.2.2.2.1 blocks_plain.2.2.2.2)
    (by decide +kernel)
    (fun bound site declared => by rw [blocks_plain.1] at declared; cases declared)
    (fun j before => absurd before (Nat.not_lt_zero j)) run ?_ ?_⟩
  · rw [wire]
    exact ⟨(by decide : (12 : Nat) < 23), (by decide : (9 : Nat) < 11),
      (by decide : (2 : Nat) < 11), (by decide : (18 : Nat) < 23),
      (by decide : (8 : Nat) < 11), (by decide : (5 : Nat) < 11), trivial⟩
  · exact blocksLines.recovers_of_none deployModel blocks_plain.2.2.1 _ _

/-! ## A retry whose abort reads the public coin -/

theorem coin_abort_resolves : (linesOf coinAbortDecl).isSome = true := by decide +kernel

/-- The record of the retried scheme whose prover aborts where the challenge is `2`. -/
@[irreducible] noncomputable def coinAbortLines : Lines deployVocab :=
  (linesOf coinAbortDecl).get coin_abort_resolves

/-- Its inputs at the witness `10` and the statement `12`, at which the prover aborts against
five of the eleven nonces and no commitment of the three attempts below is the statement. -/
noncomputable def coinAbortValues : HList (LVal deployModel) coinAbortLines.entry.ins :=
  (schnorrInputs coinAbortLines.entry.ins 10 12).get (by decide +kernel)

/-- The site of its retried attempt. -/
def coinAbortSite : Site := ⟨[], ⟨2809⟩⟩

theorem coin_abort_plain :
    coinAbortLines.declaration.retry = some (4, coinAbortSite) ∧
      coinAbortLines.declaration.samples.isEmpty = true ∧ coinAbortLines.recovered = [] ∧
      coinAbortLines.admitted = admittedSuite ∧
      coinAbortLines.layout.module = toyLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The entry's shape reaches the retried attempt at most once on a path. -/
theorem coin_abort_once : coinAbortLines.entry.shape.atMostOnce coinAbortSite [] = true := by
  decide +kernel

/-- The prover's wire of an attempt that aborts: its commitment and the challenge told at the
prover's occurrence. -/
def coinAbortTried (commitment challenge : Nat) : Transport.Wire deployModel :=
  [.message ⟨[], ⟨2812⟩⟩ dPoint commitment,
    .told ((⟨[], ⟨2813⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar challenge]

/-- A stop of the protocol at a number that names the prover with the reason `abort`, on a run
whose wire is the commitment and the told challenge `2`, read off an evaluation. -/
theorem coin_abort_run_aborts (j commitment : Nat) (fits : commitment < 23)
    (evaluated : ∃ events who why,
      GRun deployModel (noncesByAttempt [6, 5, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues j) events
        (.stopped who why) ∧
        (if coinAbortLines.prover ∈ who ∧ why.isAbort = true then
          some (coinAbortLines.sent events)
        else none) = some (coinAbortTried commitment 2)) :
    ∃ events who why,
      GRun deployModel (noncesByAttempt [6, 5, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues j) events
        (.stopped who why) ∧
        coinAbortLines.prover ∈ who ∧ why.isAbort = true ∧
        Lines.CrossesWire deployModel (coinAbortLines.sent events) := by
  obtain ⟨events, who, why, run, found⟩ := evaluated
  by_cases named : coinAbortLines.prover ∈ who ∧ why.isAbort = true
  · rw [ite_eq_left named] at found
    refine ⟨events, who, why, run, named.1, named.2, ?_⟩
    rw [Option.some.inj found]
    exact ⟨fits, (by decide : (2 : Nat) < 11), trivial⟩
  · rw [ite_eq_right named] at found
    cases found

/-- **At the numbers `0` and `1` the protocol stops naming the prover with the reason
`abort`**: the nonces `6` and `5` give the commitments `18` and `9`, and the challenge that the
line derives after each is `2`, which the prover's guard reads. -/
theorem coin_abort_first_runs (j : Nat) (before : j < 2) :
    ∃ events who why,
      GRun deployModel (noncesByAttempt [6, 5, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues j) events
        (.stopped who why) ∧
        coinAbortLines.prover ∈ who ∧ why.isAbort = true ∧
        Lines.CrossesWire deployModel (coinAbortLines.sent events) := by
  have which : j = 0 ∨ j = 1 := by omega
  rcases which with rfl | rfl
  · exact coin_abort_run_aborts 0 18 (by decide)
      (grun_stopped_of_run (source := noncesByAttempt [6, 5, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues 0) 512
        (fun events who why =>
          if coinAbortLines.prover ∈ who ∧ why.isAbort = true then
            some (coinAbortLines.sent events)
          else none)
        (a := coinAbortTried 18 2) (by kernel_rfl))
  · exact coin_abort_run_aborts 1 9 (by decide)
      (grun_stopped_of_run (source := noncesByAttempt [6, 5, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues 1) 512
        (fun events who why =>
          if coinAbortLines.prover ∈ who ∧ why.isAbort = true then
            some (coinAbortLines.sent events)
          else none)
        (a := coinAbortTried 9 2) (by kernel_rfl))

/-- The prover's wire of the attempt that returns: the nonce `4` gives the commitment `16`, the
challenge is `7`, and the response `4 + 7 · 10 = 8`. Nonce, commitment, challenge, response,
witness and statement are six numbers, none of them a nonce or a commitment of the two
attempts before. -/
def coinAbortSent : Transport.Wire deployModel :=
  coinAbortTried 16 7 ++ [.message ⟨[], ⟨2820⟩⟩ dScalar (8 : Nat)]

/-- **At the number `2` it returns.** -/
theorem coin_abort_third_run_returns :
    ∃ events out,
      GRun deployModel (noncesByAttempt [6, 5, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues 2) events
        (.returned out) ∧
        coinAbortLines.sent events = coinAbortSent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := noncesByAttempt [6, 5, 4])
      (coinAbortLines.protocolAt deployModel .derived coinAbortValues 2) 512
      (fun events _ => some (coinAbortLines.sent events)) (a := coinAbortSent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The scheme whose abort reads the public coin is complete on the run of its attempt
`2`.** The protocol is not complete for every value of its challenge: at the challenge `2` the
prover aborts. The theorem asks nothing of a challenge that the run does not have. -/
theorem coin_abort_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (noncesByAttempt [6, 5, 4]) coinAbortLines.prover
        (coinAbortLines.proves deployModel .derived
          (hideAll deployModel coinAbortLines.prover coinAbortValues)) recordP
        (.returned (hideAll deployModel coinAbortLines.prover out, proof)) ∧
      Alone deployModel (noncesByAttempt [6, 5, 4]) coinAbortLines.verifier
        (coinAbortLines.verifies deployModel .derived
          (hideAll deployModel coinAbortLines.verifier coinAbortValues) proof) recordV
        (.returned (hideAll deployModel coinAbortLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := coin_abort_third_run_returns
  refine ⟨out, coinAbortLines.complete_on_run deployModel .derived coinAbortValues
    (noncesByAttempt [6, 5, 4]) 2 coin_abort_plain.2.1
    (toyLayout_lawful coinAbortLines coin_abort_plain.2.2.2.1 coin_abort_plain.2.2.2.2)
    (by decide +kernel)
    (fun bound site declared => by
      rw [coin_abort_plain.1] at declared
      cases declared
      exact coin_abort_once)
    coin_abort_first_runs run ?_ ?_⟩
  · rw [wire]
    exact ⟨(by decide : (16 : Nat) < 23), (by decide : (7 : Nat) < 11),
      (by decide : (8 : Nat) < 11), trivial⟩
  · exact coinAbortLines.recovers_of_none deployModel coin_abort_plain.2.2.1 _ _

/-! ## The world that asks a service -/

/-- The prover's wire of the Schnorr scheme's run where the service answers the byte `3`: the
commitment `9`, the challenge `3`, the response `5 + 3 · 7 = 4`. Where the coins are derived
the challenge of this statement and commitment is `2` (`schnorrSent`): the two worlds give two
runs. -/
def askedSent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨12⟩⟩ dPoint (9 : Nat),
    .told ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (3 : Nat),
    .message ⟨[], ⟨16⟩⟩ dScalar (4 : Nat)]

/-- **In the world where the coins are a service's answers, the protocol under the Schnorr
scheme's lines returns**: the service answers the byte `3`, which the suite's decoder makes the
challenge `3`. The verifier's request and the prover's hearing of it are no flows, so the wire
has neither. -/
theorem asked_run :
    ∃ events out,
      GRun deployModel (challengedBy 3)
        (schnorrLines.protocolAt deployModel (.asked idealServiceKey) schnorrValues 0) events
        (.returned out) ∧
        schnorrLines.sent events = askedSent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := challengedBy 3)
      (schnorrLines.protocolAt deployModel (.asked idealServiceKey) schnorrValues 0) 512
      (fun events _ => some (schnorrLines.sent events)) (a := askedSent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The Schnorr scheme is complete on that run, in the asked world.** -/
theorem asked_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (challengedBy 3) schnorrLines.prover
        (schnorrLines.proves deployModel (.asked idealServiceKey)
          (hideAll deployModel schnorrLines.prover schnorrValues)) recordP
        (.returned (hideAll deployModel schnorrLines.prover out, proof)) ∧
      Alone deployModel (challengedBy 3) schnorrLines.verifier
        (schnorrLines.verifies deployModel (.asked idealServiceKey)
          (hideAll deployModel schnorrLines.verifier schnorrValues) proof) recordV
        (.returned (hideAll deployModel schnorrLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := asked_run
  refine ⟨out, schnorrLines.complete_on_run deployModel (.asked idealServiceKey) schnorrValues
    (challengedBy 3) 0 schnorr_plain.2.1 schnorr_layout_lawful (by decide +kernel)
    (fun bound site declared => by rw [schnorr_plain.1] at declared; cases declared)
    (fun j before => absurd before (Nat.not_lt_zero j)) run ?_
    (schnorrLines.recovers_of_none deployModel schnorr_plain.2.2 _ _)⟩
  rw [wire]
  exact ⟨(by decide : (9 : Nat) < 23), (by decide : (3 : Nat) < 11),
    (by decide : (4 : Nat) < 11), trivial⟩

/-! ## A control: a recovery that gives the statement's point -/

theorem other_recovery_resolves : (linesOf otherRecoveryDecl).isSome = true := by
  decide +kernel

/-- The record of the Schnorr scheme whose commitment is recovered by a definition that gives
the statement's point. -/
@[irreducible] noncomputable def otherRecoveryLines : Lines deployVocab :=
  (linesOf otherRecoveryDecl).get other_recovery_resolves

/-- Its inputs at the witness `7` and the statement `13`. -/
noncomputable def otherRecoveryValues :
    HList (LVal deployModel) otherRecoveryLines.entry.ins :=
  (schnorrInputs otherRecoveryLines.entry.ins 7 13).get (by decide +kernel)

/-- The prover's wire of its run against the nonce `1`: the commitment `2`, the challenge `10`,
the response `1 + 10 · 7 = 5`. Nonce, challenge, response and witness are four numbers, and
the commitment is not the statement's point. -/
def otherRecoverySent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨12⟩⟩ dPoint (2 : Nat),
    .told ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (10 : Nat),
    .message ⟨[], ⟨16⟩⟩ dScalar (5 : Nat)]

/-- The protocol under its lines returns: the recovery is no part of the protocol. -/
theorem other_recovery_run :
    ∃ events out,
      GRun deployModel (fixedNonceSource 1)
        (otherRecoveryLines.protocolAt deployModel .derived otherRecoveryValues 0) events
        (.returned out) ∧
        otherRecoveryLines.sent events = otherRecoverySent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := fixedNonceSource 1)
      (otherRecoveryLines.protocolAt deployModel .derived otherRecoveryValues 0) 512
      (fun events _ => some (otherRecoveryLines.sent events)) (a := otherRecoverySent)
      (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- The recovery of that record computes the statement's point `13` from the statement and
what the proof holds of the run's wire, where the run's commitment is `2`. -/
theorem other_recovery_computes :
    statementValues deployModel otherRecoveryLines.prover otherRecoveryLines.prover
        otherRecoveryLines.verifier
        (hideAll deployModel otherRecoveryLines.prover otherRecoveryValues) =
        [⟨dPoint, (13 : Nat)⟩] ∧
      (otherRecoveryLines.recovered.find (⟨[], ⟨12⟩⟩ : Occurrence).slot dPoint).map
        (fun recover => otherRecoveryLines.recoverMessage deployModel [⟨dPoint, (13 : Nat)⟩]
          ⟨[], Lines.heldOf otherRecoveryLines otherRecoverySent⟩ recover) =
        some (.ok (13 : Nat)) :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- **The recovery does not compute the commitment of the wire `otherRecoverySent`**: it gives
the statement's point `13`, and the wire's commitment is `2`. -/
theorem other_recovery_fails :
    ¬otherRecoveryLines.Recovers deployModel otherRecoveryValues otherRecoverySent := by
  intro recovers
  obtain ⟨statement, computed⟩ := other_recovery_computes
  unfold Lines.Recovers at recovers
  rw [statement] at recovers
  cases found : otherRecoveryLines.recovered.find (⟨[], ⟨12⟩⟩ : Occurrence).slot dPoint with
  | none => rw [found] at computed; cases computed
  | some recover =>
      rw [found] at computed
      have asked := recovers ⟨[], Lines.heldOf otherRecoveryLines otherRecoverySent⟩ rfl
        ⟨[], ⟨12⟩⟩ dPoint (2 : Nat) recover List.mem_cons_self found
      have other : otherRecoveryLines.recoverMessage deployModel [⟨dPoint, (13 : Nat)⟩]
          ⟨[], Lines.heldOf otherRecoveryLines otherRecoverySent⟩ recover = .ok (13 : Nat) :=
        Option.some.inj computed
      rw [other] at asked
      exact absurd (show (13 : Nat) = 2 from Except.ok.inj asked) (by decide)

/-- **The theorem's hypothesis on the recovery (`Lines.Recovers`) is false of that run**: the
recovery does not compute the run's commitment. So the theorem says nothing of this run, on
which the verifier refuses the prover's proof (the native row
`lines_other_recovery_refuses_its_own_proof`). It is of the run, not of the scheme: on a run
whose nonce is the witness the commitment is the statement's point, which this definition
gives. -/
theorem other_recovery_is_not_the_runs :
    ∃ events out,
      GRun deployModel (fixedNonceSource 1)
        (otherRecoveryLines.protocolAt deployModel .derived otherRecoveryValues 0) events
        (.returned out) ∧
      ¬otherRecoveryLines.Recovers deployModel otherRecoveryValues
        (otherRecoveryLines.sent events) := by
  obtain ⟨events, out, run, wire⟩ := other_recovery_run
  refine ⟨events, out, run, fun recovers => ?_⟩
  rw [wire] at recovers
  exact other_recovery_fails recovers

/-- **Every other hypothesis of the theorem holds of that run**: there is a run of the
protocol under the control's lines against its source at the number `0` that returns, at a
record that declares no samples and no retry, whose layout is lawful and whose number is below
its attempts, with nothing asked of a retried attempt or of an earlier number; the values of
the run's wire cross; and the recovery's condition fails of that wire. So the recovery's
condition is the one hypothesis of `Lines.complete_on_run` that fails. -/
theorem other_recovery_meets_the_rest :
    ∃ events out,
      GRun deployModel (fixedNonceSource 1)
        (otherRecoveryLines.protocolAt deployModel .derived otherRecoveryValues 0) events
        (.returned out) ∧
      otherRecoveryLines.declaration.samples.isEmpty = true ∧
      otherRecoveryLines.LayoutLawful deployModel ∧ 0 < otherRecoveryLines.attempts ∧
      (∀ bound site, otherRecoveryLines.declaration.retry = some (bound, site) →
        otherRecoveryLines.entry.shape.atMostOnce site [] = true) ∧
      (∀ j, j < 0 → ∃ events who why,
        GRun deployModel (fixedNonceSource 1)
          (otherRecoveryLines.protocolAt deployModel .derived otherRecoveryValues j) events
          (.stopped who why) ∧
          otherRecoveryLines.prover ∈ who ∧ why.isAbort = true ∧
          Lines.CrossesWire deployModel (otherRecoveryLines.sent events)) ∧
      Lines.CrossesWire deployModel (otherRecoveryLines.sent events) ∧
      ¬otherRecoveryLines.Recovers deployModel otherRecoveryValues
        (otherRecoveryLines.sent events) := by
  obtain ⟨events, out, run, wire⟩ := other_recovery_run
  have single : otherRecoveryLines.declaration.retry = none := by kernel_rfl
  refine ⟨events, out, run, by kernel_rfl,
    toyLayout_lawful otherRecoveryLines (by kernel_rfl) (by kernel_rfl), ?_, ?_,
    fun j before => absurd before (Nat.not_lt_zero j), ?_, ?_⟩
  · unfold Lines.attempts
    rw [single]
    exact Nat.zero_lt_one
  · intro bound site declared
    rw [single] at declared
    cases declared
  · rw [wire]
    exact ⟨(by decide : (2 : Nat) < 23), (by decide : (10 : Nat) < 11),
      (by decide : (5 : Nat) < 11), trivial⟩
  · rw [wire]
    exact other_recovery_fails

end Zkc.Core.Tests.Deployment
