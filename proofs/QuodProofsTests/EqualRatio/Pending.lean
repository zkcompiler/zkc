module

import QuodProofs.EqualRatio

/-! Check the inputs and conclusions before either field proof is available. -/

namespace QuodProofsTests.EqualRatio

open QuodProofs.EqualRatio QuodSchemes.EqualRatio OracleSpec OracleComp

example : soundness.premise = UniqueChallenge := rfl
example : completeness.premise = HonestResponse := rfl

example : UniqueChallenge →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F],
      statement F request ⟨0, Nat.zero_lt_two⟩ :=
  soundness.finish

example : HonestResponse →
    ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F],
      statement F request ⟨1, Nat.one_lt_two⟩ :=
  completeness.finish

-- Even if both laws have proofs, their statements are not interchangeable.
example : True := by
  fail_if_success have : soundness.premise = HonestResponse := rfl
  fail_if_success have : completeness.premise = UniqueChallenge := rfl
  trivial

-- A printer that accidentally replaces a base by the witness on the right has to fail at the site.
private def changedResponse : Prop :=
  ∀ {F : Type} [Field F] (g x r c : F), (r + c * x) * g = r * g + c * (x * x)

example : HonestResponse →
    ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F],
      statement F request ⟨1, Nat.one_lt_two⟩ := by
  fail_if_success have := completeness.present changedResponse rfl
  exact completeness.present HonestResponse rfl

end QuodProofsTests.EqualRatio
