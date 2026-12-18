module

public import Mathlib.Algebra.Field.Basic

/-!
# Algebra used by the two equal-ratio proofs

These are propositions over an arbitrary field. Each can be proved without importing a
protocol or choosing a finite field, a sampler or an implementation of equality.
-/

namespace QuodSchemes.EqualRatio

@[expose] public section

/-- For an unrelated claim, two responses to the same commitment can pass only at
the same challenge. The bases may be zero. -/
def UniqueChallenge : Prop :=
  ∀ {F : Type} [_field : Field F] (g h u v a b c d z w : F),
    (¬ ∃ x, u = x * g ∧ v = x * h) →
    z * g = a + c * u ∧ z * h = b + c * v →
    w * g = a + d * u ∧ w * h = b + d * v → c = d

/-- The honest response passes the check at one base. The verifier uses this twice. -/
def HonestResponse : Prop :=
  ∀ {F : Type} [_field : Field F] (g x r c : F), (r + c * x) * g = r * g + c * (x * g)

end

end QuodSchemes.EqualRatio
