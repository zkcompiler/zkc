module

public import QuodSchemes.SumCheck.Author.Completeness
public import QuodSchemes.SumCheck.Author.Soundness
public import QuodSchemes.SumCheck.SpokenRecords

/-!
# What the records of sum-check are given

For each record of the text that its relation is the one in a reader's words, that some claim has a
witness and some has none, evidence of its protocol, and that its provers pass. The published
statements take these by their names.
-/

namespace QuodSchemes.SumCheck.Author

open QuodLibrary.Arithmetic QuodSchemes.SumCheckRules

public section

/-- `Table`, with a chance of the degree over the size of the field at each coin. A table of zeros
with one more than its sum has no witness. -/
noncomputable def Table.soundness (d n : Nat) :
    Table.Soundness Primes.p25519 d n (Table.Related d n) d where
  same := adds_iff d n
  unrelated := ⟨(fun _ _ => 0, (∑ _row : Fin (2 ^ n), ∏ _column : Fin d, 0) + 1, ()),
    fun _ same => one_ne_zero (add_eq_left.mp same)⟩
  proof answers := sumEvidence answers d n

/-- `Table`: a table of zeros with its sum has a witness. -/
theorem Table.completeness (d n : Nat) :
    Table.Completeness Primes.p25519 d n (Table.Related d n) where
  same := adds_iff d n
  related := ⟨(fun _ _ => 0, ∑ _row : Fin (2 ^ n), ∏ _column : Fin d, 0, ()), (), rfl⟩
  proof answers claim related := (sum_passes d n claim related).spoken answers

/-- `Tree`, with a chance of three over the size of the field at each coin. Inputs of ones with the
output zero have no witness. -/
noncomputable def Tree.soundness (n : Nat) :
    Tree.Soundness Primes.p25519 n (Tree.Related n) 3 where
  same := multiplies_iff n
  unrelated := ⟨(fun _ => 1, 0, ()), fun _ same =>
    one_ne_zero (Finset.prod_const_one.symm.trans same)⟩
  proof answers := productEvidence answers n

/-- `Tree`: ones with their product have a witness. -/
theorem Tree.completeness (n : Nat) : Tree.Completeness Primes.p25519 n (Tree.Related n) where
  same := multiplies_iff n
  related := ⟨(fun _ => 1, ∏ _input : Fin (2 ^ n), 1, ()), (), rfl⟩
  proof answers claim related := (product_passes n claim related).spoken answers

end

end QuodSchemes.SumCheck.Author
