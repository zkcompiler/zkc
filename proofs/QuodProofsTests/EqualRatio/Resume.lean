module

import QuodProofs.EqualRatio
import QuodProofsTests.EqualRatio.Author
import QuodSchemes.EqualRatio.Algebra.HonestResponse

/-! Use one independent proof and one library proof. No library proof of uniqueness is imported. -/

namespace QuodProofsTests.EqualRatio

open QuodProofs.EqualRatio QuodSchemes.EqualRatio OracleSpec OracleComp

example (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] :
    statement F request ⟨0, Nat.zero_lt_two⟩ :=
  soundness.finish separate F

example (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F] :
    statement F request ⟨1, Nat.one_lt_two⟩ :=
  completeness.finish honest_response F

example : True := by
  fail_if_success have := soundness.finish honest_response
  trivial

-- A different service selection or denominator changes what is owed, even at the
-- same goal index and with exactly the same verifier and mathematical input.
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

private def missingService : Prop :=
  statement F { request with services := [] } ⟨0, Nat.zero_lt_two⟩

private def differentDenominator : Prop :=
  (assembly F).statement request (scheme (Fintype.card F + 1)) ⟨0, Nat.zero_lt_two⟩

example : statement F request ⟨0, Nat.zero_lt_two⟩ := by
  have checked := soundness.finish separate F
  fail_if_success have : missingService F := checked
  fail_if_success have : differentDenominator F := checked
  exact checked

end QuodProofsTests.EqualRatio
