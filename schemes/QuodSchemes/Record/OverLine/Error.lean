module

public import Mathlib.Data.NNRat.Lemmas
public import QuodSchemes.Record.OverLine.Covers
public import QuodSchemes.Record.OverLine

/-!
# The error of a goal over the line

The error of a goal is an expression over the sizes and the queries of the hash. What soundness asks
of it are three facts: it has a value, the value is at least what the protocol gives, and it is
below one for a player that asks nothing. A program decides all three at given sizes (`covers`), and
`of_covers` is what it tells. The value that a reader is shown is `valueOf`.
-/

namespace QuodSchemes.OverLine

open Demonstrandum Quod.Datum QuodLibrary.Transport
open scoped NNRat NNReal ENNReal

@[expose] public section

/-- A rational as a chance. -/
noncomputable abbrev chance (value : ℚ≥0) : ENNReal := ((value : ℝ≥0) : ENNReal)

theorem chance_add (left right : ℚ≥0) : chance (left + right) = chance left + chance right := by
  simp [chance]

theorem chance_mul (left right : ℚ≥0) : chance (left * right) = chance left * chance right := by
  simp [chance]

theorem chance_pow (value : ℚ≥0) (count : Nat) : chance (value ^ count) = chance value ^ count := by
  simp [chance]

theorem chance_nat (value : Nat) : chance value = value := by simp [chance]

/-- The rational of two naturals is their ratio, where the second is not zero. -/
theorem chance_ratio (over : Nat) {under : Nat} (positive : under ≠ 0) :
    chance ((over : ℚ≥0) / under) = (over : ENNReal) / (under : ENNReal) := by
  rw [chance, NNRat.cast_div, ENNReal.coe_div (by simpa using positive)]
  simp

theorem chance_le {left right : ℚ≥0} (le : left ≤ right) : chance left ≤ chance right :=
  ENNReal.coe_le_coe.mpr (NNRat.cast_le.mpr le)

theorem chance_lt_one {value : ℚ≥0} (below : value < 1) : chance value < 1 := by
  have := ENNReal.coe_lt_coe.mpr (NNRat.cast_lt (K := ℝ≥0) |>.mpr below)
  simpa [chance] using this

/-! ## The error of a goal as a line in the number of queries -/

/-- **The value of an error at sizes and a budget**, as a reader has it: a ratio over one is its
numerator. -/
noncomputable def valueOf (sizes : List Nat) (budget : Budget) : Error → ENNReal
  | .ratio top (.literal 1) => (top.eval sizes [] : Nat)
  | .ratio top bottom => (top.eval sizes [] : Nat) / (bottom.eval sizes [] : Nat)
  | .count queries => budget queries
  | .add left right => valueOf sizes budget left + valueOf sizes budget right
  | .mul left right => valueOf sizes budget left * valueOf sizes budget right
  | .advantage _ => 0
  | .squareRoot inner => valueOf sizes budget inner ^ (1 / 2 : ℝ)

theorem valueOf_ratio (sizes : List Nat) (budget : Budget) (top bottom : NatExpr) :
    valueOf sizes budget (.ratio top bottom) =
      ((top.eval sizes [] : Nat) : ENNReal) / ((bottom.eval sizes [] : Nat) : ENNReal) := by
  by_cases one : bottom = .literal 1
  · subst one
    simp [valueOf, NatExpr.eval]
  · rw [valueOf]
    exact fun same => one same

/-- The two naturals of a ratio are the values of its parts, and the second is not zero. -/
theorem of_ratioTerms {sizes : List Nat} {top bottom : NatExpr} {terms : Nat × Nat}
    (found : ratioTerms sizes top bottom = some terms) :
    terms = (top.eval sizes [], bottom.eval sizes []) ∧ terms.2 ≠ 0 := by
  simp only [ratioTerms, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Option.some.injEq] at found
  obtain ⟨over, first, under, second, positive, rfl⟩ := found
  exact ⟨by rw [NatExpr.eval_of_eval? _ _ _ _ first, NatExpr.eval_of_eval? _ _ _ _ second],
    positive⟩

/-- **Where an error is a line, it has a value, which is the line's.** -/
theorem errorAt_line {sizes : List Nat} {counted : Key} (budget : Budget) :
    ∀ {error : Error} {line : ℚ≥0 × ℚ≥0}, lineOf sizes counted error = some line →
      errorAt sizes budget [] error = some (chance (line.1 * budget counted + line.2))
  | .ratio top bottom, line, found => by
    obtain ⟨terms, here, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [errorAt, here, Option.map_some, zero_mul, zero_add,
      chance_ratio _ (of_ratioTerms here).2]
  | .count queries, line, found => by
    obtain ⟨rfl, same⟩ := Option.ite_none_right_eq_some.mp found
    cases same
    rw [errorAt, one_mul, add_zero, chance_nat]
  | .add left right, line, found => by
    obtain ⟨first, here, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨second, there, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [errorAt, errorAt_line budget here, errorAt_line budget there]
    simp only [Option.bind_some, Option.map_some, ← chance_add]
    congr 2
    ring
  | .mul left right, line, found => by
    obtain ⟨first, here, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨second, there, found⟩ := Option.bind_eq_some_iff.mp found
    rw [errorAt, errorAt_line budget here, errorAt_line budget there]
    simp only [Option.bind_some, Option.map_some, ← chance_mul]
    split at found
    · next none =>
      cases found
      congr 2
      rw [none]
      ring
    · obtain ⟨none, same⟩ := Option.ite_none_right_eq_some.mp found
      cases same
      congr 2
      rw [none]
      ring

/-- And the value is the one that a reader is shown. -/
theorem errorAt_valueOf {sizes : List Nat} {counted : Key} (budget : Budget) :
    ∀ {error : Error} {line : ℚ≥0 × ℚ≥0}, lineOf sizes counted error = some line →
      errorAt sizes budget [] error = some (valueOf sizes budget error)
  | .ratio top bottom, line, found => by
    obtain ⟨terms, here, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [errorAt, here, Option.map_some, (of_ratioTerms here).1, valueOf_ratio]
  | .count queries, line, found => by rw [errorAt, valueOf]
  | .add left right, line, found => by
    obtain ⟨first, here, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨second, there, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [errorAt, errorAt_valueOf budget here, errorAt_valueOf budget there, valueOf]
    rfl
  | .mul left right, line, found => by
    obtain ⟨first, here, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨second, there, found⟩ := Option.bind_eq_some_iff.mp found
    rw [errorAt, errorAt_valueOf budget here, errorAt_valueOf budget there, valueOf]
    rfl

/-! ## Whether the error of a goal covers a protocol -/

theorem chance_slotBias (width : Nat) : chance (slotBias width) = slotRatio width :=
  chance_ratio _ (pow_ne_zero _ (by decide))

/-- **What a program that decides `covers` tells of the error.** -/
theorem of_covers {text : Scheme} {sizes : List Nat} {largest : ℚ≥0} {error : Error}
    (covered : covers text sizes largest error = true) :
    (∀ budget, errorAt sizes budget [] error = some (valueOf sizes budget error)) ∧
      (∀ budget, ((budget (queriesOf text.choices) + blocks text sizes : Nat) : ENNReal) *
        (slotRatio (slotOf text.choices) ^ text.capacity sizes * chance largest) ≤
          valueOf sizes budget error) ∧
      valueOf sizes (fun _ => 0) error < 1 := by
  unfold covers at covered
  split at covered
  · cases covered
  next each rest line =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at covered
  obtain ⟨⟨first, second⟩, small⟩ := covered
  have same (budget : Budget) : valueOf sizes budget error =
      chance (each * budget (queriesOf text.choices) + rest) :=
    Option.some.inj ((errorAt_valueOf budget line).symm.trans (errorAt_line budget line))
  refine ⟨fun budget => errorAt_valueOf budget line, fun budget => ?_, ?_⟩
  · rw [same, ← chance_slotBias, ← chance_pow, ← chance_mul, ← chance_nat, ← chance_mul]
    refine chance_le ?_
    rw [Nat.cast_add, add_mul, mul_comm each]
    gcongr
  · rw [same]
    refine chance_lt_one ?_
    simpa using small

end

end QuodSchemes.OverLine
