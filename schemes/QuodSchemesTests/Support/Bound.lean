module

public import Demonstrandum.Statement.Published.Goal

/-!
# The bound of a goal in numbers

The bound of a goal is an expression of the text (`Quod.Datum.Error`), and a theorem that publishes
the goal is at its value at every budget (`Demonstrandum.errorAt`). This module says how large the
value is at given naturals and a given budget (`magnitudeAt`): it is zero, it is above one, or it
lies between two powers of two whose exponents are a tenth apart. `just path` and `just instance`
say it in words of each goal that has a theorem, at two budgets (`boundOf`).

**The magnitude is that of the bound of the theorem.** It holds of the value of the goal's error, at
any reading of the goal (`boundOf_holds`), and no other magnitude does (`Magnitude.Holds.unique`). A
theorem that publishes the goal is at this value: at the same reading it says that the instance is
sound, or complete, at this bound (`Demonstrandum.GoalPublished.sound_iff`,
`Demonstrandum.GoalPublished.complete_iff`). The value is computed as a ratio of two naturals
(`ratioAt`), with nothing rounded, and it depends on the budget at the classes of queries that the
bound reads and at no other (`magnitudeAt_congr`).

Some bounds have no magnitude here. A product in a bound is computed where its factors have at most
`mostBits` bits together, and a power where its base has, taken as often as the exponent says:
`1 / 2 ^ n` has a magnitude for `n` up to `2 ^ 19`, and a sum of 4,000 numbers over a field of 255
bits has one. The literals and the static naturals are taken as they are. The tenth powers of the
two naturals of the ratio are computed too (`magnitude`), and have at most ten times as many bits.
So what this takes is bounded by the size of the text and of the static naturals, and by `mostBits`.
A bound with a square root is no ratio of two naturals, and one with an advantage against a problem
is no number. No text says either of these.

These are laws on the value of an expression, and none is one of a game.
-/

namespace QuodSchemesTests.Support.Bound

open Demonstrandum Quod.Datum

@[expose] public section

/-- The most bits at which a product or a power in a bound is computed, as they are estimated from
its factors or from its base. -/
def mostBits : Nat := 2 ^ 20

/-- A product, where the bits of the two factors are at most `mostBits` together. -/
def product (first second : Nat) : Option Nat :=
  if bitLength first + bitLength second ≤ mostBits then some (first * second) else none

/-- A power, where the bits of the base, taken as often as the exponent says, are at most
`mostBits`. -/
def power (base exponent : Nat) : Option Nat :=
  if bitLength base * exponent ≤ mostBits then some (base ^ exponent) else none

/-- The value of an expression over the static naturals, where each product and each power in it is
one that is computed (`product`, `power`). -/
def valueAt (naturals : List Nat) : NatExpr → Option Nat
  | .literal value => some value
  | .parameter position => naturals[position]?
  | .index _ => none
  | .add left right => do return (← valueAt naturals left) + (← valueAt naturals right)
  | .sub left right => do
    let (first, second) := (← valueAt naturals left, ← valueAt naturals right)
    if second ≤ first then some (first - second) else none
  | .mul left right => do product (← valueAt naturals left) (← valueAt naturals right)
  | .div left right => do
    let (first, second) := (← valueAt naturals left, ← valueAt naturals right)
    if second = 0 then none else some (first / second)
  | .pow base exponent => do power (← valueAt naturals base) (← valueAt naturals exponent)
  | .bitLength value => (valueAt naturals value).map bitLength

/-- **The value of an error as a ratio of two naturals**, at static naturals and a budget. None
where the error has no value, reads an advantage or has a square root, and where a product or a
power is too large to be computed. -/
def ratioAt (naturals : List Nat) (budget : Budget) : Quod.Datum.Error → Option (Nat × Nat)
  | .ratio numerator denominator => do
    let (top, bottom) := (← valueAt naturals numerator, ← valueAt naturals denominator)
    if bottom = 0 then none else some (top, bottom)
  | .count queries => some (budget queries, 1)
  | .add left right => do
    let (first, below) ← ratioAt naturals budget left
    let (second, under) ← ratioAt naturals budget right
    return ((← product first under) + (← product second below), ← product below under)
  | .mul left right => do
    let (first, below) ← ratioAt naturals budget left
    let (second, under) ← ratioAt naturals budget right
    return (← product first second, ← product below under)
  | .advantage _ | .squareRoot _ => none

/-- How large a number is, as far as it is said. -/
inductive Magnitude where
  | zero
  | aboveOne
  /-- At most the power of two whose exponent is this many tenths below zero, and above the one
  whose exponent is a tenth less. -/
  | power (tenths : Nat)
  deriving DecidableEq

/-- What a magnitude says of a number. -/
def Magnitude.Holds (value : ENNReal) : Magnitude → Prop
  | .zero => value = 0
  | .aboveOne => 1 < value
  | .power tenths =>
    value ≤ 2 ^ (-(tenths / 10) : ℝ) ∧ 2 ^ (-((tenths + 1 : Nat) / 10) : ℝ) < value

/-- The magnitude of a ratio of two naturals. The tenths of the exponent are the exponent of the
tenth power. -/
def magnitude : Nat × Nat → Magnitude
  | (top, bottom) =>
    if top = 0 then .zero
    else if bottom < top then .aboveOne
    else .power (Nat.log2 (bottom ^ 10 / top ^ 10))

/-- **How large the bound of a goal is**, at static naturals and a budget. -/
def magnitudeAt (naturals : List Nat) (budget : Budget) (error : Quod.Datum.Error) :
    Option Magnitude :=
  (ratioAt naturals budget error).map magnitude

/-- **How large the bound of a goal of an instance is** where a player asks at most `2 ^ bits`
queries of each class. -/
def boundOf (whole : Instance) (goal : Goal Resolved) (bits : Nat) : Option Magnitude :=
  magnitudeAt whole.naturals (fun _ => 2 ^ bits) goal.error

/-- The classes of queries that an error reads, each once. -/
def classes : Quod.Datum.Error → List Key
  | .count queries => [queries]
  | .add left right | .mul left right => (classes left ++ classes right).eraseDups
  | .squareRoot inner => classes inner
  | .ratio _ _ | .advantage _ => []

end

public section

/-- A ratio of naturals is the one of the nonnegative reals. -/
theorem ratio_eq {top bottom : Nat} (below : bottom ≠ 0) :
    (top : ENNReal) / bottom = ((top / bottom : NNReal) : ENNReal) := by
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr below), ENNReal.coe_natCast, ENNReal.coe_natCast]

/-- A product that is computed is the product. -/
theorem product_eq {first second value : Nat} (found : product first second = some value) :
    first * second = value := by
  unfold product at found
  split at found <;> cases found
  rfl

/-- A power that is computed is the power. -/
theorem power_eq {base exponent value : Nat} (found : power base exponent = some value) :
    base ^ exponent = value := by
  unfold power at found
  split at found <;> cases found
  rfl

/-- What is computed of an expression is its value. -/
theorem eval_of_valueAt {naturals : List Nat} {expression : NatExpr} {value : Nat}
    (found : valueAt naturals expression = some value) :
    expression.eval? naturals [] = some value := by
  induction expression generalizing value with
  | literal | parameter => exact found
  | index => cases found
  | add left right first second | mul left right first second | pow left right first second
  | sub left right first second | div left right first second =>
    simp only [valueAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨a, one, b, other, found⟩ := found
    simp only [NatExpr.eval?, first one, second other, Option.bind_some, Option.map_some]
    first
    | exact found
    | exact congrArg some (product_eq found)
    | exact congrArg some (power_eq found)
  | bitLength inner first =>
    obtain ⟨a, one, rfl⟩ := Option.map_eq_some_iff.mp found
    simp only [NatExpr.eval?, first one, Option.map_some]

/-- **The ratio is the value of the error**, and the natural below is not zero. -/
theorem errorAt_of_ratioAt {naturals : List Nat} {budget : Budget} {error : Quod.Datum.Error}
    {top bottom : Nat} (found : ratioAt naturals budget error = some (top, bottom)) :
    bottom ≠ 0 ∧ errorAt naturals budget [] error = some ((top : ENNReal) / bottom) := by
  induction error generalizing top bottom with
  | ratio numerator denominator =>
    simp only [ratioAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨a, above, b, under, found⟩ := found
    split at found <;> cases found
    next present =>
      exact ⟨present, by
        simp [errorAt, ratioTerms, eval_of_valueAt above, eval_of_valueAt under, present]⟩
  | count queries => cases found; simp [errorAt]
  | advantage => cases found
  | squareRoot => cases found
  | add left right first second =>
    simp only [ratioAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at found
    obtain ⟨a, b, one, c, d, other, e, crossed, f, across, g, joined, rfl, rfl⟩ := found
    obtain ⟨below, left⟩ := first one
    obtain ⟨under, right⟩ := second other
    rw [← product_eq crossed, ← product_eq across, ← product_eq joined]
    refine ⟨Nat.mul_ne_zero below under, ?_⟩
    simp only [errorAt, left, right, Option.bind_some, Option.map_some, Option.some.injEq]
    rw [ratio_eq below, ratio_eq under, ratio_eq (Nat.mul_ne_zero below under), ← ENNReal.coe_add,
      div_add_div _ _ (Nat.cast_ne_zero.mpr below) (Nat.cast_ne_zero.mpr under)]
    push_cast
    ring_nf
  | mul left right first second =>
    simp only [ratioAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at found
    obtain ⟨a, b, one, c, d, other, e, crossed, f, joined, rfl, rfl⟩ := found
    obtain ⟨below, left⟩ := first one
    obtain ⟨under, right⟩ := second other
    rw [← product_eq crossed, ← product_eq joined]
    refine ⟨Nat.mul_ne_zero below under, ?_⟩
    simp only [errorAt, left, right, Option.bind_some, Option.map_some, Option.some.injEq]
    rw [ratio_eq below, ratio_eq under, ratio_eq (Nat.mul_ne_zero below under), ← ENNReal.coe_mul,
      div_mul_div_comm]
    push_cast
    rfl

/-- The tenth power of the power of two with some tenths below zero in its exponent. -/
theorem tenth_power (tenths : Nat) :
    ((2 : NNReal) ^ (-(tenths / 10) : ℝ)) ^ 10 = (2 ^ tenths)⁻¹ := by
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul,
    show (-(tenths / 10) : ℝ) * (10 : Nat) = -(tenths : ℝ) by push_cast; ring,
    NNReal.rpow_neg, NNReal.rpow_natCast]

/-- What is said of a ratio of two naturals holds of it. -/
theorem magnitude_holds {top bottom : Nat} (below : bottom ≠ 0) :
    (magnitude (top, bottom)).Holds ((top : ENNReal) / bottom) := by
  have real : (0 : NNReal) < bottom := by exact_mod_cast Nat.pos_of_ne_zero below
  have two (tenths : Nat) : (2 : ENNReal) ^ (-(tenths / 10) : ℝ) =
      (((2 : NNReal) ^ (-(tenths / 10) : ℝ) : NNReal) : ENNReal) := by
    rw [ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]
  simp only [magnitude]
  split_ifs with nothing above
  · simp [Magnitude.Holds, nothing]
  · rw [Magnitude.Holds, ratio_eq below, ← ENNReal.coe_one, ENNReal.coe_lt_coe, one_lt_div real]
    exact_mod_cast above
  have positive : 0 < top ^ 10 := Nat.pow_pos (Nat.pos_of_ne_zero nothing)
  have quotient : bottom ^ 10 / top ^ 10 ≠ 0 :=
    (Nat.div_pos (Nat.pow_le_pow_left (Nat.le_of_not_lt above) 10) positive).ne'
  have least := (Nat.le_div_iff_mul_le positive).mp (Nat.log2_self_le quotient)
  have next := (Nat.div_lt_iff_lt_mul positive).mp
    (Nat.lt_log2_self (n := bottom ^ 10 / top ^ 10))
  generalize Nat.log2 (bottom ^ 10 / top ^ 10) = tenths at least next
  refine ⟨?_, ?_⟩ <;> rw [ratio_eq below, two]
  · rw [ENNReal.coe_le_coe, ← pow_le_pow_iff_left₀ zero_le zero_le (n := 10) (by decide),
      tenth_power, div_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast least
  · rw [ENNReal.coe_lt_coe, ← pow_lt_pow_iff_left₀ zero_le zero_le (n := 10) (by decide),
      tenth_power, div_pow, lt_div_iff₀ (by positivity), ← div_eq_inv_mul,
      div_lt_iff₀ (by positivity), mul_comm]
    exact_mod_cast next

/-- **What is said of a bound holds of the value of the goal's error**, at the same naturals and
budget. -/
theorem magnitudeAt_holds {naturals : List Nat} {budget : Budget} {error : Quod.Datum.Error}
    {said : Magnitude} (found : magnitudeAt naturals budget error = some said) :
    ∃ value, errorAt naturals budget [] error = some value ∧ said.Holds value := by
  obtain ⟨⟨top, bottom⟩, ratio, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨below, valued⟩ := errorAt_of_ratioAt ratio
  exact ⟨_, valued, magnitude_holds below⟩

/-- **What is said of the bound of a goal holds of its value**, at any reading of the goal: `bound`
is the value of the goal's error at each budget, as it is in the statement that the goal is
published (`Demonstrandum.GoalPublished.iff`). -/
theorem boundOf_holds {whole : Instance} {goal : Goal Resolved} {bound : Budget → ENNReal}
    (valued : ∀ budget, errorAt whole.naturals budget [] goal.error = some (bound budget))
    {bits : Nat} {said : Magnitude} (found : boundOf whole goal bits = some said) :
    said.Holds (bound fun _ => 2 ^ bits) := by
  obtain ⟨value, is, holds⟩ := magnitudeAt_holds found
  exact Option.some.inj (is.symm.trans (valued _)) ▸ holds

/-- **One magnitude holds of a number.** -/
theorem Magnitude.Holds.unique {value : ENNReal} {said other : Magnitude}
    (holds : said.Holds value) (also : other.Holds value) : said = other := by
  have falling {few many : Nat} (order : few ≤ many) :
      (2 : ENNReal) ^ (-(many / 10) : ℝ) ≤ 2 ^ (-(few / 10) : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  have within {tenths : Nat} (is : (Magnitude.power tenths).Holds value) : value ≠ 0 ∧ value ≤ 1 :=
    ⟨(pos_of_gt is.2).ne', is.1.trans (by simpa using falling tenths.zero_le)⟩
  have apart {few many : Nat} (first : (Magnitude.power few).Holds value)
      (second : (Magnitude.power many).Holds value) : ¬few < many := fun order =>
    (first.2.trans_le second.1).not_ge (falling order)
  cases said <;> cases other
  case zero.zero | aboveOne.aboveOne => rfl
  case zero.aboveOne => exact absurd (also.trans_eq holds) not_lt_zero
  case aboveOne.zero => exact absurd (holds.trans_eq also) not_lt_zero
  case zero.power => exact absurd holds (within also).1
  case power.zero => exact absurd also (within holds).1
  case aboveOne.power => exact absurd (within also).2 holds.not_ge
  case power.aboveOne => exact absurd (within holds).2 also.not_ge
  case power.power => exact congrArg _ (Nat.le_antisymm (Nat.le_of_not_lt (apart also holds))
    (Nat.le_of_not_lt (apart holds also)))

/-- **A bound reads no other class of queries**: at two budgets that agree at its classes it is the
same. -/
theorem magnitudeAt_congr {naturals : List Nat} {budget other : Budget} {error : Quod.Datum.Error}
    (agree : ∀ key ∈ classes error, budget key = other key) :
    magnitudeAt naturals budget error = magnitudeAt naturals other error := by
  have same : ratioAt naturals budget error = ratioAt naturals other error := by
    induction error with
    | ratio | advantage | squareRoot => rfl
    | count queries => simp [ratioAt, agree queries (by simp [classes])]
    | add left right first second | mul left right first second =>
      simp only [classes, List.mem_eraseDups, List.mem_append] at agree
      simp only [ratioAt, first fun key read => agree key (.inl read),
        second fun key read => agree key (.inr read)]
  rw [magnitudeAt, magnitudeAt, same]

end

end QuodSchemesTests.Support.Bound
