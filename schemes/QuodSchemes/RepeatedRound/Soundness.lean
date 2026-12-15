module

public import QuodSchemes.RepeatedRound.Generated
public import QuodSchemes.RepeatedRound.Installation
public import QuodLibrary.Transport.Line
public import Demonstrandum.Bridge.Coins

/-!
# A round repeated: soundness over the line

The scheme's goal of soundness follows from `QuodLibrary.Transport.goal_of_line` at every table
of the line, every count of rounds and every top value of a challenge, at the registry of
deployments of the table's assembly where it reads the deployment with the line's reader, with
the export of the protocol computed from the record of one round through the protocol's blocks
(`QuodSchemes.RepeatedRound.Loop.repeatedEvidence`), read at acceptance. The record of a round
takes the law of the unit's equality of bytes, which the table's installation of the line gives
(`QuodLibrary.Transport.lineTable_installs`). The record carries to the interaction of the two
programs because the hearer is the fold of the protocol's hearer
(`QuodSchemes.RepeatedRound.Generated.hearing_same`), and the decision accepts no more than the
decision fold of the protocol: it performs nothing, so it ends at once, never with a fault (the
law of checked code, at the transcript that the hearer reaches, which reads at the hearer's
result) and never with a stop (`Demonstrandum.meaning_neverStops`); where it does not reject it
gives the fold's output (`decision_code`), so the protocol's exported interaction accepts.

The error is one in the size at every position
(`QuodSchemes.RepeatedRound.Loop.repeatedEvidence_error_le`): a round hears before it draws, so
no block holds the coins of two rounds; with as many blocks as rounds and the queries of the hash,
the
goal's error is the queries and the rounds, each at one in the size. At the table of the
scheme's assembly this is the statement of the goal of soundness at every count and every top
value that a slot of one byte holds (`sound_holds`). Where twice the queries and the rounds are
at most the size, the error is at most one half (`error_half`).
-/

namespace QuodSchemes.RepeatedRound.Soundness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Generated

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode publicHearing

@[expose] public section

/-! ## The record over the two programs -/

variable {I : Interpretation vocabulary}

/-- **The decision accepts no more than the protocol**, at a transcript that the hearing
reaches. -/
theorem accepts_fewer (count top : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (result : Unit)
    (reached : (((repeatedExport.interaction I (decode I.carrier) noAnswers
      [count, top]).acceptance.comap (encode I.carrier .bool)).hearing stated).advance path =
        some (.done transcript))
    (accepted : (valueInteraction I hearer decision [count, top] .bool).accepts stated transcript
      result) :
    ((repeatedExport.interaction I (decode I.carrier) noAnswers [count, top]).acceptance.comap
      (encode I.carrier .bool)).accepts stated transcript result := by
  have readsBoth := decision_reads (by rw [hearing_same]; exact reached)
  have only : Effects.Only []
      (meaning I decision [count, top] [encode I.carrier .bool stated, transcript]) := by
    have bound := Effects.of_checked I false decision decision_checked [count, top]
      [encode I.carrier .bool stated, transcript]
    rwa [decision_keys] at bound
  obtain ⟨output, gives, -⟩ := answeredBy_of_not_reject noAnswers only
    (meaning_safe I false decision decision_checked [count, top] _ decision_shape.1.symm
      readsBoth)
    (meaning_neverStops I false decision decision_checked decision_stopFree [count, top] _
      decision_shape.1.symm readsBoth) accepted
  rw [decision_answered] at gives
  exact ⟨output, gives⟩

/-- **The record of soundness of the scheme's two programs**, carried from the export of the
protocol, which is computed from the record of one round, where the interpretation applies the
unit's equality of bytes as its law. -/
noncomputable def sound [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (count top : Nat) :
    RoundByRound (valueInteraction I hearer decision [count, top] .bool)
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True)
      (Backward.unit _ _ _ _)
      (fun stated => (Loop.repeatedEvidence noAnswers same count top).error
        (encode I.carrier .bool stated)) :=
  (((Loop.repeatedEvidence noAnswers same count top).atAcceptance
      fun _ _ _ _ => ⟨(), trivial⟩).record.comap (encode I.carrier .bool)).ofInside
    (Interaction.inside_of_fewer (hearing_same count top) (accepts_fewer count top))

/-- The value of the goal's error at a budget: the queries of the hash and the rounds, each at
one in the size. -/
theorem errorAt_goal (count top : Nat) (budget : Budget) :
    errorAt [count, top] budget [] goal.error =
      some (((budget queries : ENNReal) + (count : ENNReal) / 1) *
        ((1 : ENNReal) / ((challengeSize top : Nat) : ENNReal))) := by
  rw [challengeSize_eq]
  simp [goal, sizeExpression, errorAt, ratioTerms, NatExpr.eval?, queries]

/-- The error of the goal at every budget is at least what the record gives: the queries of
the hash and the rounds, each at one in the size. -/
theorem stated (count top : Nat) (budget : Budget) :
    ∃ bound, errorAt [count, top] budget [] goal.error = some bound ∧
      ((budget queries + count : Nat) : ENNReal) *
        (1 ^ 1 * (1 / ((challengeSize top : Nat) : ENNReal))) ≤ bound :=
  ⟨_, errorAt_goal count top budget, by simp⟩

/-- **The range of the error of soundness**: at every count, top value and budget at which
twice the queries of the hash and the rounds are at most the size, the goal's error has a value
at most one half. At two rounds, one query and the top value 255 it is `3 / 256`. -/
theorem error_half (count top : Nat) (budget : Budget)
    (range : 2 * (budget queries + count) ≤ challengeSize top) :
    ∃ bound, errorAt [count, top] budget [] goal.error = some bound ∧ bound ≤ 1 / 2 := by
  refine ⟨_, errorAt_goal count top budget, ?_⟩
  have swap : ((budget queries : ENNReal) + (count : ENNReal)) *
      ((1 : ENNReal) / ((challengeSize top : Nat) : ENNReal)) =
      ((budget queries + count : Nat) : ENNReal) / ((challengeSize top : Nat) : ENNReal) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, Nat.cast_add]
  rw [div_one, swap, ENNReal.div_le_iff (by exact_mod_cast (challengeSize_pos top).ne')
    (ENNReal.natCast_ne_top _), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  have cross : (budget queries + count) * 2 ≤ challengeSize top := by omega
  exact_mod_cast cross

/-! ## The goal -/

/-- **The goal of soundness of the repeated round**, at every table of the line with one slot
of one byte, whose charge is the class of the queries, at the registry of deployments of its
assembly, and at every count of rounds and top value: a player that makes a false claim
accepted makes at most the queries of the hash and the rounds each win a guess of a uniform
challenge below the size. The law of the unit's equality of bytes is the installation's. -/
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
    (charged : a.charge = queries) (count top : Nat) :
    GoalStatement a.assembly.deployments a.model (scheme count top) ⟨0, Nat.zero_lt_two⟩ :=
  goal_of_line a found line installed supplied 1 le_rfl each (scheme count top)
    ⟨0, Nat.zero_lt_two⟩ rfl rfl rfl purpose 0 rfl read rfl rfl rfl (heard count top)
    (decided count top) (inputs count top read) rfl written (only count top) (total count top)
    decision_keys valid
    (sound (lineTable_installs a found line installed supplied).installation.functions.same
      count top)
    count (atMost count top) (1 / (challengeSize top : ENNReal))
    (fun stated path => Loop.repeatedEvidence_error_le noAnswers _ count top _ path)
    (related count top)
    (fun budget => by rw [charged]; exact stated count top budget)

/-- A Boolean claim is written injectively: one byte, zero or one. -/
theorem written : Function.Injective (writeValue model.interpretation.formats 0 .bool) := by
  intro first second same
  cases first <;> cases second <;> first | rfl | simp [writeValue] at same

/-- **The statement of the goal of soundness of the repeated round** at every count of rounds
and every top value whose bits fit the line's slot of one byte, at the scheme's assembly: a
player that makes a false claim accepted makes at most the queries of the hash and the rounds
each win a guess of a uniform challenge below the size. -/
theorem sound_holds (count : Nat) {top : Nat} (fits : (bitLength top + 7) / 8 ≤ 1) :
    statement request count top ⟨0, Nat.zero_lt_two⟩ := by
  refine (statement_iff request count fits _).mpr ⟨rfl, covered_sound count top, ?_⟩
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := sampling.uniform
  exact goalHolds table found rfl assembly_valid (List.mem_singleton_self _) read
    (slotCoin_within table.model.interpretation 1 plain) written rfl count top
end

end QuodSchemes.RepeatedRound.Soundness
