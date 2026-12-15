module

public import QuodSchemes.RepeatedRound.Generated
public import QuodSchemes.RepeatedRound.Installation
public import QuodLibrary.Transport.Line
public import Demonstrandum.Bridge.Coins

/-!
# A round repeated: soundness over the line

The scheme's goal of soundness follows from `QuodLibrary.Transport.goal_of_line` at every table
of the line and every count of rounds, at the registry of deployments of the table's assembly
where it reads the deployment with the line's reader, with the record of the loop computed from
the record of one round (`QuodSchemes.RepeatedRound.Protocol.loopSound`). The record carries to
the interaction of the two programs because the hearer is the fold of the loop's hearer
(`QuodSchemes.RepeatedRound.Generated.hearing_same`), and the decision accepts no more than the
fold of the loop's decision: it performs nothing, so it ends at once, never with a fault (the
law of checked code, at the transcript that the hearer reaches, which reads at the hearer's
result) and never with a stop (`Demonstrandum.meaning_neverStops`); where it does not reject it
gives the fold's output (`decision_code`), which is given only where each round's decision
passes and the last claim is true.

The error is one half at every position: a round hears before it draws, so no block holds the
coins of two rounds; with as many blocks as rounds and the queries of the hash, the goal's error
is the queries and the rounds, each at one half. At the table of the scheme's assembly this is
the statement of the goal of soundness at every count (`sound_holds`).
-/

namespace QuodSchemes.RepeatedRound.Soundness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Generated

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] hearerCode decisionCode

@[expose] public section

/-! ## The record over the two programs -/

variable {I : Interpretation vocabulary}

/-- **The decision accepts no more than the loop**, at a transcript that the hearing reaches. -/
theorem accepts_fewer (count : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (result : Unit)
    (reached : (((loopInteraction noAnswers count).comap (encode I.carrier .bool)).hearing
      stated).advance path = some (.done transcript))
    (accepted : (valueInteraction I hearer decision [count] .bool).accepts stated transcript
      result) :
    ((loopInteraction noAnswers count).comap (encode I.carrier .bool)).accepts stated transcript
      result := by
  have readsTranscript : Reads I (hearer.signature.result.eval [count] [] []) transcript := by
    rw [← hearing_same] at reached
    exact Safe.done_of_advance (decode I.carrier)
      (meaning_safe I false hearer hearer_checked [count] _ hearer_shape.1.symm
        (hearer_reads count stated)) reached
  have readsBoth : ReadsAll I (groundAll [count] [] [] decision.signature.parameters)
      [encode I.carrier .bool stated, transcript] := by
    rw [decision_shape.2]
    exact (readsAll_cons I).mpr ⟨reads_encode I _ _, (readsAll_cons I).mpr ⟨readsTranscript, rfl⟩⟩
  have only : Effects.Only []
      (meaning I decision [count] [encode I.carrier .bool stated, transcript]) := by
    have bound := Effects.of_checked I false decision decision_checked [count]
      [encode I.carrier .bool stated, transcript]
    rwa [decision_keys] at bound
  obtain ⟨output, gives, -⟩ := answeredBy_of_not_reject noAnswers only
    (meaning_safe I false decision decision_checked [count] _ decision_shape.1.symm readsBoth)
    (meaning_neverStops I false decision decision_checked decision_stopFree [count] _
      decision_shape.1.symm readsBoth) accepted
  have folded : answeredBy I noAnswers
      (linkedDecision I repeatedLinked [count] (encode I.carrier .bool stated) transcript) =
        some output := by
    unfold Generated.decision at gives
    rw [meaning_restrict_of_linked decisionCode decisionCode_linked] at gives
    unfold answeredBy at gives ⊢
    rwa [decision_code decisionCode_projected (sizes := [count]) rfl] at gives
  obtain ⟨heard, rfl⟩ := reached_bound reached
  refine ⟨.bool true, ?_, (), rfl⟩
  show (rounds noAnswers count).accepts _ (unbound count (bound count heard)) _
  rw [unbound_bound]
  exact rounds_accepts_true noAnswers (repeated_accepts noAnswers folded)

/-- **The record of soundness of the scheme's two programs**, carried from the record of the
loop, which is computed from the record of one round. -/
noncomputable def sound [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    RoundByRound (valueInteraction I hearer decision [count] .bool)
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True)
      (Backward.unit _ _ _ _)
      (fun stated => roundsError noAnswers count (encode I.carrier .bool stated)) :=
  ((loopSound noAnswers count).comap (encode I.carrier .bool)).ofFewer
    (hearing_same count) (accepts_fewer count)

/-- The hearer has at most as many blocks as rounds. -/
theorem atMost (count : Nat) (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count] .bool).hearing stated).blocksAtMost count := by
  rw [hearing_same]
  exact Hearing.blocksAtMost_map (bound count) _ (rounds_blocks noAnswers count _)

/-- The error of the goal at every budget is at least what the record gives: the queries of
the hash and the rounds, each at one half. -/
theorem stated (count : Nat) (budget : Budget) :
    ∃ bound, errorAt [count] budget [] goal.error = some bound ∧
      ((budget queries + count : Nat) : ENNReal) * (1 ^ 1 * (1 / 2)) ≤ bound :=
  ⟨((budget queries : ENNReal) + (count : ENNReal) / 1) * ((1 : ENNReal) / 2),
    by simp [goal, errorAt, ratioTerms, NatExpr.eval?, queries], by simp⟩

/-! ## The goal -/

/-- **The goal of soundness of the repeated round**, at every table of the line with one slot
of one byte, whose charge is the class of the queries, at the registry of deployments of its
assembly, and at every count of rounds: a player that makes a false claim accepted makes at
most the queries of the hash and the rounds each win a guess of a fair coin. -/
theorem goalHolds (a : OracleTable vocabulary ByteArray (Seed 1 1))
    (found : vocabulary.operationInScope? (hash 1 1).key = some (hash 1 1))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier 1 1 ∈ a.library.units)
    (read : a.assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
      some (lineReader 1 1))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (each : SlotWithin (Fin 1 → Fin 256) (slotCoin a.model.interpretation 1) 1)
    (written : Function.Injective (writeValue a.model.interpretation.formats 0 .bool))
    (charged : a.charge = queries) (count : Nat) :
    GoalStatement a.assembly.deployments a.model (scheme count) ⟨0, Nat.zero_lt_two⟩ :=
  goal_of_line a found line installed supplied 1 le_rfl each (scheme count) ⟨0, Nat.zero_lt_two⟩
    rfl rfl rfl purpose 0 rfl read rfl rfl rfl (heard count) (decided count)
    (inputs count read) rfl written (only count) (total count) decision_keys valid
    (sound count) count (atMost count) (1 / 2)
    (fun stated path => roundsError_le noAnswers count _ path) (related count)
    (fun budget => by rw [charged]; exact stated count budget)

/-- A Boolean claim is written injectively: one byte, zero or one. -/
theorem written : Function.Injective (writeValue model.interpretation.formats 0 .bool) := by
  intro first second same
  cases first <;> cases second <;> first | rfl | simp [writeValue] at same

/-- **The statement of the goal of soundness of the repeated round** at every count of rounds,
at the scheme's assembly: a player that makes a false claim accepted makes at most the queries
of the hash and the rounds each win a guess of a fair coin. -/
theorem sound_holds (count : Nat) : statement request count ⟨0, Nat.zero_lt_two⟩ := by
  refine (statement_iff request count _).mpr ⟨rfl, covered_sound count, ?_⟩
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := sampling.uniform
  exact goalHolds table found rfl assembly_valid (List.mem_singleton_self _) read
    (slotCoin_within table.model.interpretation 1 plain) written rfl count
end

end QuodSchemes.RepeatedRound.Soundness
