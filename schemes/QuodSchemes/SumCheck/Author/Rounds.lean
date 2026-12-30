module

public import QuodSchemes.SumCheck.Author.Relations
public import QuodSchemes.SumCheck.Author.RoundPolynomial
public import QuodSchemes.SumCheck.Decisions

/-!
# The functions of sum-check over a field

What the functions of the text are in mathematics: sums, products and the polynomial of a round.
Between two rounds a claim is true where its value is the sum of the rows that are left (`Kept`). A
round takes a false claim to a true one at few coins, whatever is said (`few_coins`), and an honest
one takes a true claim to a true one at every coin (`honest_round`). No interpretation and no
description stands here.
-/

namespace QuodSchemes.SumCheck.Author

open Demonstrandum.Unsized QuodSchemes.SumCheckRules Polynomial
open QuodLibrary.Arithmetic (nth)
open Finset (range)

@[expose] public section

/-! ## Loops of a text as sums and products -/

/-- A loop is a sequence of states as far as it goes on as the sequence does. -/
theorem stateAt_within {σ : Type} {step : Nat → σ → σ} {first : σ} (states : Nat → σ) (m : Nat)
    (start : states 0 = first)
    (next : ∀ done, done < m → states (done + 1) = step done (states done)) :
    ∀ count, count ≤ m → stateAt step first count = states count
  | 0, _ => start.symm
  | count + 1, within =>
    (congrArg (step count) (stateAt_within states m start next count
      (Nat.le_of_succ_le within))).trans (next count within).symm

/-- A loop is a sequence of states that begins as it does and goes on as it does. -/
theorem stateAt_eq {σ : Type} {step : Nat → σ → σ} {first : σ} (states : Nat → σ)
    (start : states 0 = first) (next : ∀ done, states (done + 1) = step done (states done))
    (count : Nat) : stateAt step first count = states count :=
  stateAt_within states count start (fun done _ => next done) count le_rfl

/-- A loop that adds is a sum. -/
theorem stateAt_add {F : Type} [AddCommMonoid F] (f : Nat → F) (first : F) :
    ∀ count, stateAt (fun i sum => sum + f i) first count = first + ∑ i ∈ range count, f i :=
  stateAt_eq _ (by simp) fun done => by rw [Finset.sum_range_succ, add_assoc]

/-- A loop that multiplies is a product. -/
theorem stateAt_mul {F : Type} [CommMonoid F] (f : Nat → F) (first : F) :
    ∀ count, stateAt (fun i product => product * f i) first count =
      first * ∏ i ∈ range count, f i :=
  stateAt_eq _ (by simp) fun done => by rw [Finset.prod_range_succ, mul_assoc]

/-! ## The functions of the verifier -/

section

variable {F : Type} [Field F] (d n : Nat)

theorem ends_eq (p : Nat → F) : ends d p = p 0 + ∑ i ∈ range (d + 1), p i :=
  stateAt_add p (p 0) (d + 1)

theorem value_eq (p : Nat → F) (r : F) : value d p r = ∑ i ∈ range (d + 1), p i * r ^ i :=
  congrArg Prod.fst (stateAt_eq (fun count => (∑ i ∈ range count, p i * r ^ i, r ^ count, ()))
    (by simp) (fun done => by simp [Finset.sum_range_succ, pow_succ]) (d + 1))

theorem total_eq (m : Nat) (table : Nat → Nat → F) :
    total d m table = ∑ row ∈ range m, ∏ column ∈ range d, table row column := by
  rw [total, stateAt_add]
  simp [stateAt_mul]

theorem product_eq (table : Nat → Nat → F) (point : Nat → F) :
    product d n table point = ∏ column ∈ range d, folded table point n 0 column := by
  have rows : ∀ done, stateAt (fun i s => fixed d (2 ^ (n - i - 1)) (fun j k => s (j * 2 + k))
      (point i)) table done = folded table point done := stateAt_eq _ rfl fun _ => rfl
  rw [product, stateAt_mul, rows]
  simp

/-- **The relation of the text is the one in a reader's words.** -/
theorem adds_iff [DecidableEq F] (claim : (Fin (2 ^ n) → Fin d → F) × F × Unit) (known : Unit) :
    Adds d n (nth fun j => nth (claim.1 j), claim.2.1, ()) known = true ↔
      Table.Related d n claim known := by
  rw [Adds, decide_eq_true_iff, total_eq, Finset.sum_range, eq_comm, Table.Related]
  refine Eq.congr_right (Finset.sum_congr rfl fun row _ => ?_)
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl fun column _ => by simp [nth]

/-! ## A claim between two rounds -/

variable (table : Nat → Nat → F)

/-- **A claim after a number of rounds is true** where its value is the sum of the products of the
rows that are left when the variables before are at the coordinates of its point. -/
def Kept (round : Nat) (claim : (Fin round → F) × F × Unit) : Prop :=
  claim.2.1 = sumAt (range d) table (nth claim.1) n round

/-- A table after one more variable, at the point of the next claim. -/
theorem folded_next {round : Nat} (point : Fin round → F) (coin : F) :
    folded table (nth fun j : Fin (round + 1) => if j < round then nth point j else coin)
        (round + 1) =
      folded table (Function.update (nth point) round coin) (round + 1) :=
  folded_congr table (round + 1) fun place below => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp below with before | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt before)]
      simp [nth, before, Nat.lt_succ_of_lt before]
    · simp [nth]

/-- The sum after one more variable, at the point of the next claim. -/
theorem sumAt_next {round : Nat} (point : Fin round → F) (coin : F) :
    sumAt (range d) table (nth fun j : Fin (round + 1) => if j < round then nth point j else coin)
        n (round + 1) =
      sumAt (range d) table (Function.update (nth point) round coin) n (round + 1) := by
  rw [sumAt, sumAt, folded_next]

/-- **Few coins take a false claim to a true one**, whatever polynomial is said. -/
theorem few_coins [DecidableEq F] [Finite F] {round : Nat} (below : round < n) (m : Nat)
    (claim : (Fin round → F) × F × Unit) (message : Fin (d + 1) → F)
    (invalid : ¬ Kept d n table round claim) :
    {coin : F | Round.check d round m (nth claim.1, claim.2.1, ()) (nth message) = true ∧
      Kept d n table (round + 1) (fun j => if j < round then nth claim.1 j else coin,
        value d (nth message) coin, ())}.ncard ≤ d := by
  let _ : Fintype F := .ofFinite F
  by_cases passes : Round.check d round m (nth claim.1, claim.2.1, ()) (nth message) = true
  · refine le_trans ?_ (table_round_few (range d) (Finset.card_range d).le table (nth claim.1)
      below (nth message) claim.2.1 invalid ((ends_eq d _).symm.trans (of_decide_eq_true passes)))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun coin held => ?_) (Set.toFinite _)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (value_eq d _ coin).symm.trans (held.2.trans (sumAt_next d n table claim.1 coin))
  · simp [passes]

end

/-! ## The functions of the prover -/

section

variable {F : Type} [CommRing F]

/-- The polynomial of a sum of sequences of coefficients. -/
theorem ofCoefficients_sum {ι : Type} (count : Nat) (rows : Finset ι) (f : ι → Nat → F) :
    ofCoefficients count (fun k => ∑ i ∈ rows, f i k) = ∑ i ∈ rows, ofCoefficients count (f i) := by
  simp only [ofCoefficients, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- **`times` multiplies by a linear polynomial.** -/
theorem times_eq (k : Nat) (p : Nat → F) (low slope : F) :
    ofCoefficients (k + 2) (times k p low slope) =
      ofCoefficients (k + 1) p * (C slope * X + C low) := by
  have kept : ∑ j ∈ range (k + 2), C ((if j < k + 1 then p j else ((0 : Nat) : F)) * low) * X ^ j =
      ∑ j ∈ range (k + 1), C (p j) * X ^ j * C low := by
    rw [Finset.sum_range_succ]
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.cast_zero, zero_mul, map_zero, add_zero]
    refine Finset.sum_congr rfl fun j inside => ?_
    simp only [Finset.mem_range.mp inside, ↓reduceIte, map_mul]
    ring
  have moved : ∑ j ∈ range (k + 2),
      C ((if j < 1 then ((0 : Nat) : F) else p (j - 1)) * slope) * X ^ j =
        ∑ j ∈ range (k + 1), C (p j) * X ^ j * (C slope * X) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_lt_one, ↓reduceIte, Nat.cast_zero, zero_mul, map_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_one_iff, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_mul,
      pow_succ]
    ring
  rw [ofCoefficients, ofCoefficients, mul_add, Finset.sum_mul, Finset.sum_mul, ← kept, ← moved,
    add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [times, map_add, add_mul]
  exact add_comm _ _

/-- **The loop over the columns of a pair of rows** gives the product of their linear
polynomials. -/
theorem factors_eq (low slope : Nat → F) : ∀ d,
    ofCoefficients (d + 1) (stateAt (fun j t => times j t (low j) (slope j))
      (fun _ => ((1 : Nat) : F)) d) = ∏ k ∈ range d, (C (slope k) * X + C (low k))
  | 0 => by simp [ofCoefficients, stateAt]
  | d + 1 => by
    rw [Finset.prod_range_succ, ← factors_eq low slope d, ← times_eq]
    rfl

/-- **The message of a round**: the sum over the pairs of rows of the products of their linear
polynomials. -/
theorem summed_eq (d m : Nat) (pairs : Nat → Nat → Nat → F) :
    ofCoefficients (d + 1) (summed d m pairs) =
      ∑ j ∈ range m, ∏ k ∈ range d, (C (pairs j 1 k - pairs j 0 k) * X + C (pairs j 0 k)) := by
  have sum : summed d m pairs = fun k => ∑ i ∈ range m,
      stateAt (fun j t => times j t (pairs i 0 j) (pairs i 1 j - pairs i 0 j))
        (fun _ => ((1 : Nat) : F)) d k := by
    funext k
    have added := congrFun (stateAt_add (fun i => stateAt (fun j t =>
      times j t (pairs i 0 j) (pairs i 1 j - pairs i 0 j)) (fun _ => ((1 : Nat) : F)) d)
        (repeated (d + 1) ((0 : Nat) : F)) m) k
    rw [Pi.add_apply, Finset.sum_apply] at added
    exact added.trans (by simp [repeated])
  rw [sum, ofCoefficients_sum]
  exact Finset.sum_congr rfl fun i _ => factors_eq _ _ d

/-- **The rows that the prover keeps after a round** are the table with one variable more at the
coin. -/
theorem fixed_folded (d : Nat) (table : Nat → Nat → F) (point : Nat → F) (done : Nat) (coin : F)
    (m : Nat) : fixed d m (fun j half => folded table point done (j * 2 + half)) coin =
      folded table (Function.update point done coin) (done + 1) := by
  have before : folded table (Function.update point done coin) done = folded table point done :=
    folded_congr table done fun place below =>
      Function.update_of_ne (Nat.ne_of_lt below) coin point
  funext j k
  simp only [fixed, folded, before, Function.update_self, Nat.add_zero]

end

/-- **An honest round.** Where the claim after some rounds is true and the prover holds the table
with the variables before at the point, the message that the text computes passes the check. At
every coin the next claim is true, and the rows that the prover keeps are the table with one
variable more at the point of that claim. -/
theorem honest_round {F : Type} [Field F] [DecidableEq F] (d n : Nat) (table : Nat → Nat → F)
    {round : Nat} (below : round < n) (m : Nat) (claim : (Fin round → F) × F × Unit)
    (valid : Kept d n table round claim) (coin : F) :
    Round.check d round m (nth claim.1, claim.2.1, ()) (summed d (2 ^ (n - round - 1))
        fun j half => folded table (nth claim.1) round (j * 2 + half)) = true ∧
      Kept d n table (round + 1) (fun j => if j < round then nth claim.1 j else coin,
        value d (summed d (2 ^ (n - round - 1))
          fun j half => folded table (nth claim.1) round (j * 2 + half)) coin, ()) ∧
      fixed d (2 ^ (n - round - 1))
          (fun j half => folded table (nth claim.1) round (j * 2 + half)) coin =
        folded table (nth fun j : Fin (round + 1) => if j < round then nth claim.1 j else coin)
          (round + 1) :=
  have ⟨passes, gives⟩ := table_round_honest (range d) table (nth claim.1) below _
    (show _ = polynomialAt (range d) table (nth claim.1) n round from
      (summed_eq d _ _).trans (by rw [polynomialAt, roundPolynomial]; rfl))
  ⟨decide_eq_true ((ends_eq d _).trans (passes.trans (Eq.symm valid))),
    (value_eq d _ coin).trans ((gives coin).trans (sumAt_next d n table claim.1 coin).symm),
    (fixed_folded d table (nth claim.1) round coin _).trans
      (folded_next table claim.1 coin).symm⟩

end

end QuodSchemes.SumCheck.Author
