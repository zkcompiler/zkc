import Zkc.Tests.Core.Deployment.LineHelpers
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Core.Scheme.LinesRetry
import Zkc.Core.Scheme.Proof.RetryCompleteness
import Zkc.Kernel.Normal

/-!
A scheme's lines above its retry, at the retried fixture.

The hypotheses of `Lines.provesOwn_returns` are met at the record of the retried Schnorr
scheme, at the witness `7`, the statement `13` and the nonce `5`, with the retry at the
attempt `1`: the record declares the retry; the prover's meaning begins the retried attempt
once with every abort inside its body; alone against the source, the prover's attempt at the
number `0` under the scheme's lines and the writer stops with the reason `abort`, and the
attempt at `1` returns. So the prover of the scheme with its retry returns, and its proof is
the proof of the attempt `1`, the bytes `[9, 6]` that the scheme's prover gives in the rows of
`Lines.lean` (`retried_prover_returns`).

Where each comes from. That every abort is the body's is the old layer's invariant of a typed
prover (`roleMeaning_abortsInside`), from the record's check of the functions and four
conditions on the entry's shape that are decided here; the resolution checks one of the four.
The two runs are evaluated (`runProcess`) and are runs alone by the evaluator's soundness.
That they are the prover's parts of runs of the protocol at those numbers is not shown: it is
the statement of completeness with a retry.

Not an instance: the tests' grind. Its prover's side asks a coin of its own that nobody hears
before a guarded coin, so it does not let attempts through (`grind_asks_a_coin`): under the
retry that coin is asked under the frame of the attempt, and over the prover's attempt at a
number it is not.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core LayerBuild

set_option maxRecDepth 16000

/-! ## How a run alone ends, read off an evaluation -/

section
variable {V : Vocabulary} {M : Model V} {source : Source M} {r : Role} {A G α : Type}

/-- A stop that the evaluator reaches is the stop of a run alone. -/
theorem alone_stopped_of_run (p : Process (RSig M) Stop (A × G)) (limit : Nat)
    (read : Stop → Option α) {a : α}
    (evaluated : (match (runProcess M source r p limit).1 with
      | .ended (.stopped why) => read why
      | _ => none) = some a) :
    ∃ record why, Alone M source r p record (.stopped why) ∧ read why = some a := by
  have sound := runProcess_sound M source r limit p
  generalize runProcess M source r p limit = out at evaluated sound
  obtain ⟨outcome, record⟩ := out
  cases outcome with
  | ended ending =>
      cases ending with
      | stopped why => exact ⟨record, why, sound, evaluated⟩
      | returned _ => cases evaluated
      | blocked _ => cases evaluated
  | limit => cases evaluated
  | failed _ => cases evaluated

/-- A result that the evaluator reaches is the result of a run alone. -/
theorem alone_returned_of_run (p : Process (RSig M) Stop (A × G)) (limit : Nat)
    (read : A × G → Option α) {a : α}
    (evaluated : (match (runProcess M source r p limit).1 with
      | .ended (.returned b) => read b
      | _ => none) = some a) :
    ∃ record b, Alone M source r p record (.returned b) ∧ read b = some a := by
  have sound := runProcess_sound M source r limit p
  generalize runProcess M source r p limit = out at evaluated sound
  obtain ⟨outcome, record⟩ := out
  cases outcome with
  | ended ending =>
      cases ending with
      | returned b => exact ⟨record, b, sound, evaluated⟩
      | stopped _ => cases evaluated
      | blocked _ => cases evaluated
  | limit => cases evaluated
  | failed _ => cases evaluated

end

/-! ## The retried fixture -/

theorem retry_resolves : (linesOf retryPlainDecl).isSome = true := by decide +kernel

/-- The record of the retried Schnorr scheme, whose samples are asked of the world. -/
@[irreducible] noncomputable def retryLines : Lines deployVocab :=
  (linesOf retryPlainDecl).get retry_resolves

/-- The site of the retried attempt. -/
def retrySite : Site := ⟨[], ⟨409⟩⟩

/-- The record declares the retry of that attempt, of four attempts. -/
theorem retry_declared : retryLines.declaration.retry = some (4, retrySite) := by kernel_rfl

/-- The prover's inputs at the witness `7` and the statement `13`. -/
noncomputable def retryIns : HList (RV deployModel retryLines.prover) retryLines.entry.ins :=
  hideAll deployModel retryLines.prover
    ((schnorrInputs retryLines.entry.ins 7 13).get (by decide +kernel))

/-- **The prover's meaning begins the retried attempt once, with every abort inside its
body**, at every input: the old layer's invariant of a typed prover, from the record's check
of the functions and four conditions on the entry's shape, decided here. -/
theorem retry_prover_abortsInside
    (ins : HList (RV deployModel retryLines.prover) retryLines.entry.ins) :
    Program.AbortsInside deployModel retrySite
      (roleMeaning deployModel retryLines.admitted.program retryLines.callee retryLines.prover
        [] ins) :=
  roleMeaning_abortsInside deployModel retryLines.admitted.program retryLines.callee
    retryLines.prover ins retrySite (runsAndBinds_functions retryLines.closed)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The prover's attempt at a number, under the scheme's own lines where the coins are derived,
and the writer. -/
noncomputable abbrev retryAttempt (j : Nat) :=
  retryLines.provesAt deployModel retryIns
    (retryLines.proverLines deployModel .derived retryIns) retrySite j

/-- The attempt at the number `0` stops with the reason `abort`. -/
theorem retry_first_attempt_aborts :
    ∃ record why,
      Alone deployModel (fixedNonceSource 5) retryLines.prover (retryAttempt 0) record
        (.stopped why) ∧ why.isAbort = true := by
  obtain ⟨record, why, alone, aborted⟩ :=
    alone_stopped_of_run (source := fixedNonceSource 5) (r := retryLines.prover)
      (retryAttempt 0) 512 (fun why => some why.isAbort) (a := true) (by decide +kernel)
  exact ⟨record, why, alone, Option.some.inj aborted⟩

/-- **The retried prover of the scheme returns, with the proof of its attempt `1`.** The
hypotheses of `Lines.provesOwn_returns` at this record: the retry is declared; every abort of
the prover's meaning is the body's; the attempt `0` under the lines and the writer aborts; the
attempt `1` returns, with the proof `[9, 6]`. -/
theorem retried_prover_returns :
    ∃ record b,
      Alone deployModel (fixedNonceSource 5) retryLines.prover
        (retryLines.provesUnder deployModel retryIns
          (retryLines.proverLines deployModel .derived retryIns)) record (.returned b) ∧
        unitsOf deployModel retryLines b.2 = some [9, 6] := by
  obtain ⟨record, b, returns, bytes⟩ :=
    alone_returned_of_run (source := fixedNonceSource 5) (r := retryLines.prover)
      (retryAttempt 1) 512 (fun b => unitsOf deployModel retryLines b.2) (a := [9, 6])
      (by decide +kernel)
  obtain ⟨record', alone⟩ :=
    retryLines.provesOwn_returns deployModel .derived retryIns retry_declared
      (retry_prover_abortsInside retryIns) (k := 1) (by decide)
      (fun j below => by
        obtain rfl : j = 0 := by omega
        exact retry_first_attempt_aborts)
      ⟨record, returns⟩
  exact ⟨record', b, alone, bytes⟩

/-- The proof above is the one that the scheme's prover gives in the rows that compare the
lines with the layers (`lines_retried`). -/
theorem retried_proof_is_the_rows :
    (linesOf retryPlainDecl).bind (fun L =>
      linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13) = some [9, 6] := by
  decide +kernel

/-! ## A line that is not above the retry in this sense -/

/-- **For every list of lines, the prover under them at a numbering of its attempts is a
projection of the protocol under them at the numbering**: the numbering is below the lines on
both sides, and nothing is asked of the lines (`MProj.atAttempts` on
`Lines.prover_projects`). So a list with a line that does not let attempts through, the grind
among them, has this statement, and what it lacks is the one of `Lines.provesUnder_returns`,
which is about the lines over the prover's attempt. -/
example (L : Lines deployVocab) (ls : List (Line deployModel L.prover L.verifier))
    (values : HList (LVal deployModel) L.entry.ins) (site : Site) (ν : Occurrence → Nat) :=
  MProj.atAttempts site ν (L.prover_projects deployModel ls values)

/-- **The grind's side of the prover does not let attempts through**, where it guards a site:
before the guarded coin it asks a coin of its own that nobody hears. -/
theorem grind_asks_a_coin {V : Vocabulary} {M : Model V} (guarded : Site → Bool)
    (nonceLaw : V.LawKey) (nonceTy : V.Ty) (key : Key) (verifier : Role) (law : V.LawKey)
    (at_ : Occurrence) (τ : V.Ty) (guards : guarded at_.site = true) :
    ¬ (Grind.onProver (M := M) guarded nonceLaw nonceTy key verifier).LetsAttemptsThrough := by
  intro through
  have asks := through.others (.hear (.coin law) verifier at_ τ) () rfl
  simp only [Grind.onProver, guards, and_self, ite_true] at asks
  exact nomatch asks.1

end Zkc.Core.Tests.Deployment
