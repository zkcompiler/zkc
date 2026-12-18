module

public import QuodSchemes.EqualRatio.Algebra
import Mathlib.Tactic.Ring

/-! An independent answer. Only field algebra is in scope. -/

namespace QuodProofsTests.EqualRatio

public theorem separate : QuodSchemes.EqualRatio.UniqueChallenge := by
  intro F inst g h u v a b c d z w unrelated first second
  by_contra different
  apply unrelated
  have solve (base value k : F) (p : z * base = k + c * value)
      (q : w * base = k + d * value) : value = (z - w) / (c - d) * base := by
    rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr different), sub_mul, p, q]
    ring
  exact ⟨(z - w) / (c - d), solve g u a first.1 second.1, solve h v b first.2 second.2⟩

end QuodProofsTests.EqualRatio
