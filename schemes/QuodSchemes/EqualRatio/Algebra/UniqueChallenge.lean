module

public import QuodSchemes.EqualRatio.Algebra
import Mathlib.Tactic.LinearCombination

namespace QuodSchemes.EqualRatio

/-- Distinct challenges would give a common multiplier by division of differences. -/
public theorem unique_challenge : UniqueChallenge := by
  intro F inst g h u v a b c d z w unrelated first second
  by_contra different
  apply unrelated
  have nonzero : c - d ≠ 0 := sub_ne_zero.mpr different
  refine ⟨(z - w) / (c - d), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff nonzero]
    linear_combination second.1 - first.1
  · rw [div_mul_eq_mul_div, eq_div_iff nonzero]
    linear_combination second.2 - first.2

end QuodSchemes.EqualRatio
