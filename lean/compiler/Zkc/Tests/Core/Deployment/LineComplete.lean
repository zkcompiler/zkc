import Zkc.Tests.Core.Deployment.LineRetries
import Zkc.Tests.Core.Deployment.LineCarries
import Zkc.Core.Scheme.LinesComplete
import Zkc.Core.Run.Execute
import Zkc.Kernel.Normal

/-!
Completeness of a scheme on a run, at the fixtures.

`Lines.complete_on_run` has hypotheses about runs of the protocol under a scheme's lines. Each
is met here at a record of the fixtures, at the witness `7`, the statement `13` and the nonce
`5`, in the world where the coins are derived. The runs are evaluated (`runProtocol`) and are
runs of the protocol by the evaluator's soundness; the wire of each run, as the prover has it,
is what the evaluation gives (`Lines.sent`), and is the wire that the tests of the transport
wrote by hand (`schnorrSent`, `compactSent`), so that what those tests prove of a hand-written
wire is here proved of the wire of a run.

- The Schnorr scheme, read as it comes (`schnorr_complete`): no retry, nothing recovered.
- The scheme with its challenge carried and its commitment recovered (`compact_complete`): the
  layout is read whole, so the theorem uses the order of what the proof holds and the
  recovery, which computes the commitment of this run (`compact_recovers`).
- The retried scheme (`retry_complete`): the protocol at the number `0` stops naming the prover
  with the reason `abort`, on a run whose wire, the commitment and the told challenge, crosses;
  at the number `1` it returns.

- The authored scheme (`authored_complete`): no transcript and so no line; the two roles
  compute the challenge themselves, and the wire has no told value.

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
  · intro r _ at_ τ x recover _ found
    rw [schnorr_plain.2.2] at found
    cases found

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
  · rw [wire, compact_plain.2.2]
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

/-- The prover's wire of the attempt that aborts: the commitment `9` and the challenge `3`
told at the prover's occurrence. -/
def retryAborted : Transport.Wire deployModel :=
  [.message ⟨[], ⟨412⟩⟩ dPoint (9 : Nat),
    .told ((⟨[], ⟨413⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (3 : Nat)]

/-- The prover's wire of the attempt that returns: those, and the response `4`. -/
def retrySent : Transport.Wire deployModel :=
  retryAborted ++ [.message ⟨[], ⟨420⟩⟩ dScalar (4 : Nat)]

/-- **The protocol under the retried scheme's lines, at the number `0`, stops naming the
prover with the reason `abort`**, and the prover's wire of that run is the commitment and the
told challenge. -/
theorem retry_first_run_aborts :
    ∃ events who why,
      GRun deployModel (fixedNonceSource 5)
        (retryLines.protocolAt deployModel .derived retryValues 0) events (.stopped who why) ∧
        retryLines.prover ∈ who ∧ why.isAbort = true ∧ retryLines.sent events = retryAborted := by
  obtain ⟨events, who, why, run, read⟩ :=
    grun_stopped_of_run (source := fixedNonceSource 5)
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
      GRun deployModel (fixedNonceSource 5)
        (retryLines.protocolAt deployModel .derived retryValues 1) events (.returned out) ∧
        retryLines.sent events = retrySent := by
  obtain ⟨events, out, run, wire⟩ :=
    grun_returned_of_run (source := fixedNonceSource 5)
      (retryLines.protocolAt deployModel .derived retryValues 1) 512
      (fun events _ => some (retryLines.sent events)) (a := retrySent) (by kernel_rfl)
  exact ⟨events, out, run, Option.some.inj wire⟩

/-- **The retried scheme is complete on the run of its attempt `1`**: the attempt `0` aborts on
a run whose wire crosses, and the attempt `1` returns. -/
theorem retry_complete :
    ∃ out proof recordP recordV,
      Alone deployModel (fixedNonceSource 5) retryLines.prover
        (retryLines.proves deployModel .derived
          (hideAll deployModel retryLines.prover retryValues)) recordP
        (.returned (hideAll deployModel retryLines.prover out, proof)) ∧
      Alone deployModel (fixedNonceSource 5) retryLines.verifier
        (retryLines.verifies deployModel .derived
          (hideAll deployModel retryLines.verifier retryValues) proof) recordV
        (.returned (hideAll deployModel retryLines.verifier out)) := by
  obtain ⟨events, out, run, wire⟩ := retry_second_run_returns
  have commitment : (9 : Nat) < 23 := by decide
  have challenge : (3 : Nat) < 11 := by decide
  refine ⟨out, retryLines.complete_on_run deployModel .derived retryValues
    (fixedNonceSource 5) 1 retry_plain.1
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
    exact ⟨commitment, challenge, (by decide : (4 : Nat) < 11), trivial⟩
  · intro r _ at_ τ x recover _ found
    rw [retry_plain.2.1] at found
    cases found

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
  · intro r _ at_ τ x recover _ found
    rw [authored_plain.2.2.2.1] at found
    cases found

end Zkc.Core.Tests.Deployment
