import ZkcFormal.Transfer
import ZkcFormalTests.Transfer.Toy
import ZkcFormalTests.Transfer.Negative

/-!
The transfer at instances that meet all of its hypotheses together.

- `Toy`: a message, a heard coin and a private coin.
- `Mixed`: a private coin before a heard coin whose doom is by the private coin's value.
- `ReachZero`: a heard coin of reach 0, where the bound is above `1`.
- `TwoPrivate`: two private coins of one law, compared, and no heard coin (`k = 0`). The
  statement's game draws each fresh: the verifier returns with probability at most one half
  (`TwoPrivate.returns_at_most_half`), and a game that drew the two as one would return always.
-/


namespace ZkcFormalTests.Transfer
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open ZkcFormal.Written.FiniteModel
open scoped ENNReal

/-- The first instance is sound with `(Q + 1) / 4 + 1 / 4`. -/
theorem Toy.sound :
    Sound Toy.table0 Toy.draws Toy.verifier (fun _ => True) (fun _ => True) (fun _ _ => False)
      fun Q => (Q + 1 : ℕ) * (1 / 4) + 1 / 4 :=
  Toy.toy_sound_of_transferByCoins (transferByCoins _ _)

/-- The instance of a private coin before a heard coin is sound with `(Q + 1) / 4`. -/
theorem Mixed.sound :
    Sound Toy.table0 Toy.draws Mixed.verifier (fun _ => True) (fun _ => True)
      (fun _ _ => False) fun Q => (Q + 1 : ℕ) * (1 / 4) + 0 :=
  Mixed.sound_of_transferByCoins (transferByCoins _ _)

/-- The instance of a heard coin of reach 0 has the bound `(Q + 1) · 1`. -/
theorem ReachZero.sound :
    Sound ReachZero.tableZ ReachZero.drawsZ ReachZero.verifierZ (fun _ => True) (fun _ => True)
      (fun _ _ => False) fun Q => (Q + 1 : ℕ) * 1 + 0 :=
  ReachZero.sound_of_transferByCoins (transferByCoins _ _)

/-! ## Two private coins of one law -/

namespace TwoPrivate
open Toy

/-- After both coins: return when they are equal. -/
abbrev stage2 (u₁ u₂ : ℕ) : Program M0 Unit :=
  if u₂ = u₁ then .done () else .halt .undefined

/-- The second coin that nobody hears. -/
abbrev stage1 (u₁ : ℕ) : Program M0 Unit :=
  .call (.own (.coin law0) [] (occ 1) [] .nil (.fin 4)) fun u₂ => stage2 u₁ u₂

/-- **The verifier**: draw two coins of one law that nobody hears; return when they are
equal. -/
abbrev verifier (_ : Unit) : Program M0 Unit :=
  .call (.own (.coin law0) [] (occ 0) [] .nil (.fin 4)) fun u₁ => stage1 u₁

inductive Doomed : Unit → Program M0 Unit → Prop
  | start : Doomed () (verifier ())
  | drawn (u₁ : ℕ) : Doomed () (stage1 u₁)
  | halted : Doomed () (.halt .undefined)

/-- **The judgment**: each private coin leaves doom with probability at most `1/4`; the first
never does. -/
noncomputable def judgment :
    RoundByRound M0 verifier draws (fun _ => True) (fun _ _ => False)
      (fun _ => 0) (fun _ => 1 / 4) where
  doomed := Doomed
  start ins _ := by cases ins; exact .start
  kept ins op k d coin reply _ := by
    cases d with
    | start => simp [isCoin] at coin
    | drawn u₁ => simp [isCoin] at coin
  coin ins law hearers at_ operands payload τ k d := by
    cases d with
    | start =>
        refine ⟨_, rfl, ?_⟩
        refine le_trans (le_of_eq ?_) zero_le
        exact prEvent_eq_zero_of_forall_not _ _ fun u₁ escaped => escaped (.drawn u₁)
    | drawn u₁ =>
        refine ⟨_, rfl, ?_⟩
        simp only [ite_true]
        refine le_trans (prEvent_mono _ _ _ fun u₂ escaped => ?_) (position_eq_le u₁)
        by_contra differ
        apply escaped
        simp only [stage2, differ, ite_false]
        exact .halted
  ended ins out d := by cases d

theorem ratio :
    (letI := SampleableType.ofFintype (Fin 4); HeardRatio dec0 draws (fun _ => 0) verifier) := by
  intro ins law hearers at_ operands payload τ someone asks
  cases asks with
  | here _ => exact absurd rfl someone
  | later _ _ u₁ rest =>
    cases rest with
    | here _ => exact absurd rfl someone
    | later _ _ u₂ rest =>
        by_cases h : u₂ = u₁ <;> simp only [stage2, h, ite_true, ite_false] at rest <;> cases rest

theorem heard (ins : Unit) : HeardAtMost 0 (verifier ins) :=
  .other 0 _ rfl _ fun u₁ => .other 0 _ rfl _ fun u₂ => by
    by_cases h : u₂ = u₁ <;> simp only [stage2, h, ite_true, ite_false] <;>
      first | exact .done _ _ | exact .halt _ _

theorem unheard (ins : Unit) :
    UnheardWithin (fun _ => (1 / 4 : ℝ≥0∞)) (1 / 4 + (1 / 4 + 0)) (verifier ins) :=
  .unheard law0 (occ 0) [] .nil (.fin 4) _ fun u₁ =>
    .unheard law0 (occ 1) [] .nil (.fin 4) _ fun u₂ => by
      by_cases h : u₂ = u₁ <;> simp only [stage2, h, ite_true, ite_false]
      · exact .done ()
      · exact .halt .undefined

/-- **All hypotheses of the transfer hold of the instance together**, with no heard coin
(`k = 0`): it is sound with `1/4 + 1/4` at any number of table queries. -/
theorem sound :
    Sound table0 draws verifier (fun _ => True) (fun _ => True) (fun _ _ => False)
      fun Q => (Q + 0 : ℕ) * 0 + (1 / 4 + (1 / 4 + 0)) :=
  transferByCoins M0 verifier (Fin 4) dec0 table0 draws (fun _ => True) (fun _ => True)
    (fun _ _ => False) (fun _ => 0) (fun _ => 1 / 4) (fun _ => 0) 0 (1 / 4 + (1 / 4 + 0)) 0
    table0_determines judgment ratio (fun _ => by simp) heard unheard toy_uniform

/-- **Control: coins that nobody hears are fresh.** Against the adversary that gives nothing,
the verifier of two private coins of one law returns with probability at most `1/4 + 1/4`. A
game in which the two coins were one draw would return always. -/
theorem returns_at_most_half :
    Pr{let z ← randomOracleLoggedRun (game table0 draws verifier (pure ((), [])))}[
      Wins (fun _ => True) (fun _ => True) (fun _ _ => False) z.1.1] ≤ 1 / 4 + 1 / 4 := by
  have bound := sound 0 (pure ((), [])) trivial
  simpa using bound

end TwoPrivate

end ZkcFormalTests.Transfer

