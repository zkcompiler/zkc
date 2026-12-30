module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# The polynomial of a round of sum-check

A table of rows is summed over all its variables, one variable a round. The sum over the variables
that are left is a polynomial in the next one (`polynomialAt`). Its values at zero and at one add to
the sum before the round, and its value at a coin is the sum after it. Two polynomials of degree at
most `d` that differ agree at no more than `d` points, so a message that is another polynomial has
the value of this one at few coins (`table_round_few`).

A natural stands at every place: at a row, in a message and at a coordinate of a point. The columns
are those of a finite set of any type. Nothing here knows of a text.
-/

namespace QuodSchemes.SumCheck.Author

open Polynomial Finset

@[expose] public section

variable {F : Type*} [CommRing F]

/-- The polynomial with the first `count` of these coefficients, the constant one first. -/
noncomputable def ofCoefficients (count : Nat) (message : Nat → F) : F[X] :=
  ∑ i ∈ range count, C (message i) * X ^ i

theorem eval_ofCoefficients (count : Nat) (message : Nat → F) (r : F) :
    (ofCoefficients count message).eval r = ∑ i ∈ range count, message i * r ^ i := by
  simp [ofCoefficients, eval_finsetSum]

theorem natDegree_ofCoefficients_le (d : Nat) (message : Nat → F) :
    (ofCoefficients (d + 1) message).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i inside =>
    (natDegree_C_mul_X_pow_le (message i) i).trans (Nat.lt_succ_iff.mp (mem_range.mp inside))

/-- The sum of the values at zero and at one: the constant coefficient, and all of them. -/
theorem ofCoefficients_ends (d : Nat) (message : Nat → F) :
    (ofCoefficients (d + 1) message).eval 0 + (ofCoefficients (d + 1) message).eval 1 =
      message 0 + ∑ i ∈ range (d + 1), message i := by
  rw [eval_ofCoefficients, eval_ofCoefficients, sum_range_succ']
  simp

/-- **Two polynomials of degree at most `d` that differ agree at no more than `d` points.** -/
theorem card_agree_le [IsDomain F] [Fintype F] [DecidableEq F] {p q : F[X]} {d : Nat}
    (small : p.natDegree ≤ d) (smallOther : q.natDegree ≤ d) (differ : p ≠ q) :
    (univ.filter fun r => p.eval r = q.eval r).card ≤ d := by
  have nonzero : p - q ≠ 0 := sub_ne_zero.mpr differ
  have inside : (univ.filter fun r => p.eval r = q.eval r) ⊆ (p - q).roots.toFinset := by
    intro r agrees
    rw [Multiset.mem_toFinset, mem_roots nonzero, IsRoot, eval_sub, sub_eq_zero]
    exact (mem_filter.mp agrees).2
  calc (univ.filter fun r => p.eval r = q.eval r).card
      ≤ (p - q).roots.toFinset.card := card_le_card inside
    _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ d := (natDegree_sub_le p q).trans (max_le small smallOther)

/-- **One round, of any polynomial.** Where the claimed value is not the sum of the values of `g`
at zero and at one, a message that passes the check has the value of `g` at no more than `d`
coins. -/
theorem round_few_of [IsDomain F] [Fintype F] [DecidableEq F] {d : Nat} (g : F[X])
    (small : g.natDegree ≤ d) (message : Nat → F) (value : F)
    (bad : value ≠ g.eval 0 + g.eval 1)
    (passes : message 0 + ∑ i ∈ range (d + 1), message i = value) :
    (univ.filter fun r => ∑ i ∈ range (d + 1), message i * r ^ i = g.eval r).card ≤ d := by
  have differ : ofCoefficients (d + 1) message ≠ g := by
    intro same
    exact bad (by rw [← passes, ← ofCoefficients_ends, same])
  simpa only [eval_ofCoefficients] using
    card_agree_le (natDegree_ofCoefficients_le d message) small differ

/-! ## The polynomial of a table in its next variable -/

variable {K : Type*}

/-- A sum over twice as many places, two by two. -/
theorem sum_range_pairs {M : Type*} [AddCommMonoid M] (f : Nat → M) :
    ∀ m, ∑ j ∈ range (m * 2), f j = ∑ j ∈ range m, (f (j * 2) + f (j * 2 + 1))
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, sum_range_pairs f m, sum_range_succ,
      add_assoc]

/-- The product of `m` pairs of rows, summed over all variables but the next: a polynomial in
it. -/
noncomputable def roundPolynomial (columns : Finset K) (m : Nat) (rows : Nat → K → F) : F[X] :=
  ∑ j ∈ range m, ∏ k ∈ columns,
    (C (rows (j * 2 + 1) k - rows (j * 2) k) * X + C (rows (j * 2) k))

theorem natDegree_roundPolynomial_le (columns : Finset K) (m : Nat) (rows : Nat → K → F) :
    (roundPolynomial columns m rows).natDegree ≤ columns.card :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_prod_le _ _).trans
      ((sum_le_card_nsmul _ _ 1 fun _ _ => natDegree_linear_le).trans (by simp))

/-- Its value at a coin is the sum of the rows between the two of each pair. -/
theorem eval_roundPolynomial (columns : Finset K) (m : Nat) (rows : Nat → K → F) (r : F) :
    (roundPolynomial columns m rows).eval r = ∑ j ∈ range m, ∏ k ∈ columns,
      (rows (j * 2) k + r * (rows (j * 2 + 1) k - rows (j * 2) k)) := by
  simp only [roundPolynomial, eval_finsetSum, eval_prod, eval_add, eval_mul, eval_C, eval_X]
  exact sum_congr rfl fun j _ => prod_congr rfl fun k _ => by ring

/-- Its values at zero and at one add to the sum of the products of all the rows. -/
theorem roundPolynomial_ends (columns : Finset K) (m : Nat) (rows : Nat → K → F) :
    (roundPolynomial columns m rows).eval 0 + (roundPolynomial columns m rows).eval 1 =
      ∑ j ∈ range (m * 2), ∏ k ∈ columns, rows j k := by
  rw [eval_roundPolynomial, eval_roundPolynomial, sum_range_pairs, sum_add_distrib]
  simp

/-! ## A table of `2 ^ n` rows, through all its rounds -/

/-- A table after `done` of its variables are at the coordinates of a point. -/
def folded (table : Nat → K → F) (point : Nat → F) : Nat → Nat → K → F
  | 0 => table
  | done + 1 => fun row column => folded table point done (row * 2) column + point done *
      (folded table point done (row * 2 + 1) column - folded table point done (row * 2) column)

/-- The table after `done` variables reads the first `done` coordinates alone. -/
theorem folded_congr (table : Nat → K → F) {point other : Nat → F} :
    ∀ done, (∀ place, place < done → point place = other place) →
      folded table point done = folded table other done
  | 0, _ => rfl
  | done + 1, same => by
    funext row column
    simp only [folded]
    rw [folded_congr table done fun place below => same place (Nat.lt_succ_of_lt below),
      same done (Nat.lt_succ_self done)]

/-- The sum of the products of the rows that are left after `done` of `n` variables. -/
def sumAt (columns : Finset K) (table : Nat → K → F) (point : Nat → F) (n done : Nat) : F :=
  ∑ row ∈ range (2 ^ (n - done)), ∏ column ∈ columns, folded table point done row column

/-- The polynomial of the round after `done` of `n` variables. -/
noncomputable def polynomialAt (columns : Finset K) (table : Nat → K → F) (point : Nat → F)
    (n done : Nat) : F[X] :=
  roundPolynomial columns (2 ^ (n - done - 1)) (folded table point done)

/-- Its values at zero and at one add to the sum of the rows that are left. -/
theorem polynomialAt_ends (columns : Finset K) (table : Nat → K → F) (point : Nat → F)
    {n done : Nat} (below : done < n) :
    (polynomialAt columns table point n done).eval 0 +
        (polynomialAt columns table point n done).eval 1 = sumAt columns table point n done := by
  rw [polynomialAt, roundPolynomial_ends, sumAt, ← pow_succ,
    Nat.sub_one_add_one (Nat.sub_ne_zero_of_lt below)]

/-- Its value at a coin is the sum after one more variable, at the point with the coin. -/
theorem eval_polynomialAt (columns : Finset K) (table : Nat → K → F) (point : Nat → F)
    (n done : Nat) (r : F) :
    (polynomialAt columns table point n done).eval r =
      sumAt columns table (Function.update point done r) n (done + 1) := by
  have before : folded table (Function.update point done r) done = folded table point done :=
    folded_congr table done fun place below => Function.update_of_ne (Nat.ne_of_lt below) r point
  rw [polynomialAt, eval_roundPolynomial, sumAt, ← Nat.sub_sub]
  simp only [folded, before, Function.update_self]

/-- **One round of the table.** After `done` of `n` variables, where the claimed value is not the
sum of the rows that are left, a message that passes the check gives the sum after one more
variable for no more than `d` coins. -/
theorem table_round_few [IsDomain F] [Fintype F] [DecidableEq F] {d : Nat} (columns : Finset K)
    (size : columns.card ≤ d) (table : Nat → K → F) (point : Nat → F) {n done : Nat}
    (below : done < n) (message : Nat → F) (value : F)
    (bad : value ≠ sumAt columns table point n done)
    (passes : message 0 + ∑ i ∈ range (d + 1), message i = value) :
    (univ.filter fun r => ∑ i ∈ range (d + 1), message i * r ^ i =
      sumAt columns table (Function.update point done r) n (done + 1)).card ≤ d := by
  simpa only [eval_polynomialAt] using
    round_few_of (polynomialAt columns table point n done)
      ((natDegree_roundPolynomial_le columns _ _).trans size) message value
      (by rwa [polynomialAt_ends columns table point below]) passes

/-- **A message that is the polynomial of the round** passes the check where the claim is the sum
of the rows that are left, and its value at every coin is the sum after one more variable. -/
theorem table_round_honest {d : Nat} (columns : Finset K) (table : Nat → K → F) (point : Nat → F)
    {n done : Nat} (below : done < n) (message : Nat → F)
    (honest : ofCoefficients (d + 1) message = polynomialAt columns table point n done) :
    message 0 + ∑ i ∈ range (d + 1), message i = sumAt columns table point n done ∧
      ∀ r, ∑ i ∈ range (d + 1), message i * r ^ i =
        sumAt columns table (Function.update point done r) n (done + 1) :=
  ⟨by rw [← ofCoefficients_ends, honest, polynomialAt_ends columns table point below],
    fun r => by rw [← eval_ofCoefficients, honest, eval_polynomialAt]⟩

/-- Before the first round the sum is that of the products of the rows. -/
theorem sumAt_zero (columns : Finset K) (table : Nat → K → F) (point : Nat → F) (n : Nat) :
    sumAt columns table point n 0 = ∑ row ∈ range (2 ^ n), ∏ column ∈ columns, table row column :=
  rfl

/-- After the last round one row is left, and the sum is its product. -/
theorem sumAt_last (columns : Finset K) (table : Nat → K → F) (point : Nat → F) (n : Nat) :
    sumAt columns table point n n = ∏ column ∈ columns, folded table point n 0 column := by
  simp [sumAt]

end

end QuodSchemes.SumCheck.Author
