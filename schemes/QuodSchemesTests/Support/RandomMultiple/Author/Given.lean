module

public import QuodSchemesTests.Support.RandomMultiple.Author.Relations
public import QuodSchemesTests.Support.RandomMultiple.SpokenRecords

/-!
# What an author gives for the scheme of random multiples

All that is not printed of `random_multiple.quod` is here: that the relation of the text is the one
in a reader's words, that a loop keeps an element at zero, and that at one coin alone an element
that is not zero has a multiple that is.
-/

namespace QuodSchemesTests.Support.RandomMultiple.Author

open QuodLibrary.Arithmetic QuodSchemesTests.Support.RandomMultipleRules

public section

/-- The check of the text says that the element is zero. -/
theorem is_zero_iff {F : Type} [Field F] [DecidableEq F] (value : F) :
    is_zero value = true ↔ value = 0 := by
  rw [is_zero, Nat.cast_zero, decide_eq_true_iff]

/-- An element that is not zero has a multiple that is zero at one coin. -/
theorem one_coin {F : Type} [Field F] [DecidableEq F] (claim message : F) (nonzero : claim ≠ 0) :
    {coin : F | Multiple.check claim message = true ∧ message * coin = 0}.ncard ≤ 1 :=
  le_of_le_of_eq (Set.ncard_le_ncard (fun _ ⟨said, zero⟩ => (mul_eq_zero.mp zero).resolve_left
    (of_decide_eq_true said ▸ nonzero)) (Set.finite_singleton 0)) (Set.ncard_singleton 0)

/-- `Line`, with a chance of one over the size of the field at each coin. -/
noncomputable def Line.soundness (n : Nat) :
    Line.Soundness Primes.p25519 n (Line.Related n) 1 where
  same claim _ := is_zero_iff claim
  unrelated := ⟨1, fun _ => one_ne_zero⟩
  proof {_ _ I _ _ _ _} answers := (Multiples.sound answers n (kept := fun _ state => state = 0)
    (fun _ _ => Multiple.sound_few answers one_coin)
    fun last => (is_zero_iff (F := Element I) last).mp).change
      (fun claim => (is_zero_iff (F := Element I) claim).mpr) fun _ held => held

/-- `Line`: at zero each check is true, whatever the coins are. -/
theorem Line.completeness (n : Nat) : Line.Completeness Primes.p25519 n (Line.Related n) where
  same claim _ := is_zero_iff claim
  related := ⟨0, (), rfl⟩
  proof answers claim related := Multiples.Passes.spoken answers
    ⟨fun _ state => state = 0, (is_zero_iff claim).mp related,
      fun _ _ _ zero => ⟨decide_eq_true rfl, mul_eq_zero_of_left zero⟩,
      fun last => (is_zero_iff last).mpr⟩

end

end QuodSchemesTests.Support.RandomMultiple.Author
