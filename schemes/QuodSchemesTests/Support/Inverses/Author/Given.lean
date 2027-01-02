module

public import QuodSchemesTests.Support.Inverses.Author.Relations
public import QuodSchemesTests.Support.Inverses.SpokenRecords
import Mathlib.Data.Set.Card

/-!
# What an author gives for the scheme of two inverses

All that is not printed of `inverses.quod` is here: that the relation of the text is the one in a
reader's words, that one coin alone passes where one of the two elements has no inverse, and that
with the inverses the answers of the prover are right at every coin.
-/

namespace QuodSchemesTests.Support.Inverses.Author

open QuodLibrary.Arithmetic QuodSchemesTests.Support.InversesRules

public section

section

variable {F : Type} [Field F] [DecidableEq F]

/-- The check of the text says two equations. -/
theorem taken_iff (values factors : F × F × Unit) (element : F) :
    taken values factors element = true ↔
      values.1 * factors.1 = element ∧ values.2.1 * factors.2.1 = element := by
  rw [taken, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- The relation of the text is the one in a reader's words. -/
theorem inverse_iff (values inverses : F × F × Unit) :
    Inverse values inverses = true ↔ Nonzero.Related values inverses := by
  rw [Inverse, taken_iff, Nat.cast_one, Nonzero.Related]

/-- **One coin at the most.** Where the two have no inverses one of them is zero, and so is its
product with any factor. The sum of what was said and of the coin is zero at one coin alone. -/
theorem one_coin (values : F × F × Unit) (shift : F)
    (none : ¬ ∃ inverses, Inverse values inverses = true) :
    {coin : F | ∃ answers, taken values answers (shift + coin) = true ∧ True}.ncard ≤ 1 := by
  refine le_of_le_of_eq (Set.ncard_le_ncard (t := {-shift}) ?_ (Set.finite_singleton _))
    (Set.ncard_singleton _)
  rintro coin ⟨answers, right, -⟩
  obtain ⟨first, second⟩ := (taken_iff values answers _).mp right
  refine eq_neg_of_add_eq_zero_right (by_contra fun nonzero => none ?_)
  have one : values.1 ≠ 0 := fun zero => nonzero (by rw [← first, zero, zero_mul])
  have other : values.2.1 ≠ 0 := fun zero => nonzero (by rw [← second, zero, zero_mul])
  exact ⟨(values.1⁻¹, values.2.1⁻¹, ()),
    (inverse_iff values _).mpr ⟨mul_inv_cancel₀ one, mul_inv_cancel₀ other⟩⟩

/-- What the inverses take the two elements to goes through a product. -/
theorem taken_product (values inverses : F × F × Unit) (related : Nonzero.Related values inverses)
    (element : F) :
    taken values (inverses.1 * element, inverses.2.1 * element, ()) element = true := by
  rw [taken_iff, ← mul_assoc, ← mul_assoc, related.1, related.2, one_mul]
  exact ⟨rfl, rfl⟩

end

/-- `Nonzero`, with a chance of one over the size of the field at the coin. -/
noncomputable def Nonzero.soundness : Nonzero.Soundness Primes.p25519 Nonzero.Related 1 where
  same := inverse_iff
  unrelated := ⟨(0, 0, ()), fun inverses held => zero_ne_one ((zero_mul _).symm.trans held.1)⟩
  proof answers := Divides.sound_few answers one_coin

/-- `Nonzero`: with the inverses the check is true, whatever both sides draw. -/
theorem Nonzero.completeness : Nonzero.Completeness Primes.p25519 Nonzero.Related where
  same := inverse_iff
  related := ⟨(1, 1, ()), (1, 1, ()), mul_one 1, mul_one 1⟩
  proof answers values inverses related := Divides.Passes.spoken answers fun own coin =>
    taken_product values inverses ((inverse_iff values inverses).mp related) (own + coin)

end

end QuodSchemesTests.Support.Inverses.Author
