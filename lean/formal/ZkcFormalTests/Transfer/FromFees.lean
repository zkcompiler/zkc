import ZkcFormal.Transfer
import ZkcFormal.Transfer.FromFees
import ZkcFormalTests.Transfer.Instances

/-!
The transfer from a judgment by fees: the verifier of two private coins of one law
(`TwoPrivate.verifier`), over the standard model's own samplers.

The verifier is judged by fees within a budget of one quarter (the first coin pays nothing and
the second pays one quarter for the one value that makes the verifier return); the judgment
gives the round-by-round judgment (`roundByRound_of_fees`) with no error at a heard coin and a
quarter at a coin that nobody hears, and the transfer gives the bound of the judgment written
by hand (`TwoPrivate.sound`). No doom is written by hand.
-/


namespace ZkcFormalTests.Transfer.FromFees
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open ZkcFormal.Written.FiniteModel
open Toy hiding verifier stage1 stage2
open TwoPrivate hiding judgment ratio sound
open scoped ENNReal

/-- The standard model's samplers. -/
noncomputable abbrev standard : LawDraws M0 := StandardModel.draws data

/-- A quarter of a budget is a quarter of a probability. -/
theorem quarter : toProbability (1 / 4) = (1 / 4 : ℝ≥0∞) := by
  have := toProbability_natCast_div 1 4 (by decide)
  simpa using this

/-- **The judgment by fees**: within a budget of one quarter the verifier never returns. -/
theorem judged (ins : Unit) :
    (verifier ins).interpret (Fees.judgment standard fun _ => 1 / 4) (fun _ _ => False)
      (fun _ _ => True) (1 / 4) := by
  refine ⟨0, fun _ => False, zero_le, ⟨Or.inl ⟨rfl, fun _ h => h⟩, zero_le⟩, fun u₁ _ _ => ?_⟩
  refine ⟨1 / 4, fun u₂ => u₂ = u₁, by simp, ⟨Or.inr ⟨drawPosition 3, rfl, ?_⟩, le_rfl⟩,
    fun u₂ _ differ => ?_⟩
  · rw [quarter]
    exact position_eq_le u₁
  · simp only [stage2, differ, ite_false]
    trivial

/-- Each coin that the verifier asks has a sampler, and nobody hears it: its allowance of a
quarter is the error of a coin that nobody hears. -/
theorem within (ins : Unit) :
    CoinsWithin standard (fun _ => 1 / 4) (fun _ => 0) (fun _ => 1 / 4) (verifier ins) := by
  intro law hearers at_ operands payload τ asks
  cases asks with
  | here _ => exact ⟨⟨_, rfl⟩, by rw [quarter]; simp⟩
  | later _ _ u₁ rest =>
    cases rest with
    | here _ => exact ⟨⟨_, rfl⟩, by rw [quarter]; simp⟩
    | later _ _ u₂ rest =>
        by_cases h : u₂ = u₁ <;> simp only [stage2, h, ite_true, ite_false] at rest <;> cases rest

/-- **The round-by-round judgment, from the judgment by fees.** -/
noncomputable def judgment :
    RoundByRound M0 verifier standard (fun _ => True) (fun _ _ => False)
      (fun _ => 0) (fun _ => 1 / 4) :=
  roundByRound_of_fees verifier standard _ _ (fun _ => 1 / 4) _ _ (fun _ => 1 / 4)
    (fun ins _ => judged ins) (StandardModel.served data) (fun ins _ => within ins)

theorem ratio :
    (letI := SampleableType.ofFintype (Fin 4); HeardRatio dec0 standard (fun _ => 0) verifier) := by
  intro ins law hearers at_ operands payload τ someone asks
  cases asks with
  | here _ => exact absurd rfl someone
  | later _ _ u₁ rest =>
    cases rest with
    | here _ => exact absurd rfl someone
    | later _ _ u₂ rest =>
        by_cases h : u₂ = u₁ <;> simp only [stage2, h, ite_true, ite_false] at rest <;> cases rest

theorem uniform : UniformLaws standard := by
  intro law operands payload τ draw drawn
  obtain ⟨type⟩ := law
  cases operands with
  | cons _ _ => cases drawn
  | nil =>
    change StandardModel.uniformDraw data type τ = some draw at drawn
    unfold StandardModel.uniformDraw at drawn
    split at drawn
    · split at drawn
      · exact ⟨Fin (_ + 1), inferInstance, _, (Option.some.inj drawn).symm⟩
      · cases drawn
    · cases drawn

/-- **Soundness from the judgment by fees**: the verifier is sound with `1/4 + 1/4` at any
number of table queries, as from the judgment written by hand (`TwoPrivate.sound`). -/
theorem sound :
    Sound table0 standard verifier (fun _ => True) (fun _ => True) (fun _ _ => False)
      fun Q => (Q + 0 : ℕ) * 0 + (1 / 4 + (1 / 4 + 0)) :=
  transferByCoins M0 verifier (Fin 4) dec0 table0 standard (fun _ => True) (fun _ => True)
    (fun _ _ => False) (fun _ => 0) (fun _ => 1 / 4) (fun _ => 0) 0 (1 / 4 + (1 / 4 + 0)) 0
    table0_determines judgment ratio (fun _ => by simp) TwoPrivate.heard TwoPrivate.unheard
    uniform

end ZkcFormalTests.Transfer.FromFees
