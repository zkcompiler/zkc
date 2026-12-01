import Zkc.Frontend.Written.Charge
import Zkc.Frontend.Written.Statement
import ZkcFormal.FiniteService

/-! Static compile-time proof and encapsulation controls collected from the written-charge and
written-decisions checks so they are built once and replayed through the formal kernel audit. -/

namespace ZkcFormalTests.WrittenStaticControls

open Zkc.Frontend Zkc.Frontend.Written

-- Retaining the original emission equality rules out a mixed public certificate.
example (source _other : Written.AdmittedRoot) : Written.AdmittedRoot := by
  fail_if_success exact {source with emission := _other.emission, evidence := _other.evidence}
  exact source

example (a b : GoalClaims) (_g : {g // g ∈ b.goals}) : SubjectLayout a := by
  fail_if_success exact SubjectLayout.ofGoals a [_g]
  exact SubjectLayout.ofGoals a

example (a b : Statements) (_foreign : SubjectLayout b.claims) : String := by
  fail_if_success exact a.factsOf _foreign
  exact a.factsOf (SubjectLayout.ofGoals a.claims)

namespace RepeatedCoin
open Zkc.Core ZkcFormal.FiniteService ZkcFormal.ProbabilisticProcess ZkcFormal.Interactive OracleComp
open scoped ENNReal

private abbrev Coin : Sig := ⟨Unit, fun _ => Bool⟩

private def slots (reuse : Bool) : Slots Coin (Option Bool) where
  width _ _ := 1
  answer _ saved i :=
    let sampled := i.val == 0
    let reply := if reuse then saved.getD sampled else sampled
    (some reply, some reply)

private def agree : Process Coin Unit Bool :=
  .call () fun first => .call () fun second => .done (first == second)

private def yes (b : Bool) (_ : Option Bool) := b

example : prEvent (observed yes <$> run (service (slots true)) agree none) = 1 := by
  rw [finite_slots_probability, show (finite (slots true)).probability agree none yes = 1 by decide, embed_one]

example : prEvent (observed yes <$> run (service (slots false)) agree none) = (1/2 : ℝ≥0∞) := by
  rw [finite_slots_probability, show (finite (slots false)).probability agree none yes = slotWeight 1 by decide,
    embed_weight]
  norm_num

end RepeatedCoin

end ZkcFormalTests.WrittenStaticControls
