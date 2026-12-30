module

public import Demonstrandum.Semantics.Unsized.Code
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemes.SumCheck.Datum

/-!
# The functions of the text `sum_check`, as typed code and as functions

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic QuodSchemes.SumCheck

@[expose] public section

variable {F : Type} [Ring F]

/-- `repeated` as typed code. -/
def repeated.typed : Function primitives where
  parameters := [.primitive key% "field"]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) .none
      (.compute (.tuple (.at [0, 2] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `repeated<n>(x)`. -/
def repeated (_n : Nat) (x : F) : Nat → F :=
  fun _ => x

/-- `fixed` as typed code. -/
def fixed.typed : Function primitives where
  parameters := [.sequence (.sequence (.sequence (.primitive key% "field"))),
      .primitive key% "field"]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 2 rfl))
      (.compute (.get (.literal 0) (.literal 1) (.at 1 rfl)) <|
      .compute (.get (.literal 1) (.literal 0) (.at 2 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 2 rfl)) (.at 1 rfl))
        (.compute (.function (.at 1 rfl) [] (.at [1, 2] rfl)) <|
        .compute (.function (.at 2 rfl) [] (.at [10, 0] rfl)) <|
        .compute (.function (.at 0 rfl) [] (.at [4, 0] rfl)) <|
        .compute (.tuple (.at [3, 0] rfl)) <|
        .result (.at 0 rfl)) <|
      .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
      .compute (.tuple (.at [5, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `fixed<d, m>(pairs, r)`. -/
def fixed (_d _m : Nat) (pairs : Nat → Nat → Nat → F) (r : F) : Nat → Nat → F :=
  fun j k => pairs j 0 k + r * (pairs j 1 k - pairs j 0 k)

/-- `times` as typed code. -/
def times.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .primitive key% "field",
      .primitive key% "field"]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.list (.at 0 rfl) []) <|
    .compute (.append (.add (.parameter 0) (.literal 1)) (.literal 1) (.at 5 rfl) (.at 0 rfl)) <|
    .compute (.list (.at 2 rfl) []) <|
    .compute (.append (.literal 1) (.add (.parameter 0) (.literal 1)) (.at 0 rfl) (.at 7 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.add (.parameter 0) (.literal 2)) (.at 0 rfl)
        (.more (.more .none (.at 3 rfl)) (.at 1 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [2, 11] rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [2, 11] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [1, 0] rfl)) <|
      .compute (.tuple (.at [3, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `times<k>(p, low, slope)`. -/
def times (k : Nat) (p : Nat → F) (low : F) (slope : F) : Nat → F :=
  fun j => (if j < k + 1 then p j else ((0 : Nat) : F)) * low +
      (if j < 1 then ((0 : Nat) : F) else p (j - 1)) * slope

/-- `summed` as typed code. -/
def summed.typed : Function primitives where
  parameters := [.sequence (.sequence (.sequence (.primitive key% "field")))]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .call repeated.typed.body [.add (.parameter 0) (.literal 1)] (.at [0] rfl) <|
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 3 rfl))
      (.compute (.get (.literal 0) (.literal 1) (.at 1 rfl)) <|
      .compute (.get (.literal 1) (.literal 0) (.at 2 rfl)) <|
      .compute (.natural 1) <|
      .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
      .compute (.list (.at 0 rfl) []) <|
      .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 4 rfl)) (.at 3 rfl))
        (.compute (.function (.at 1 rfl) [] (.at [1, 2] rfl)) <|
        .call times.typed.body [.index 0] (.at [1, 3, 0] rfl) <|
        .compute (.tuple (.at [] rfl)) <|
        .compute (.tuple (.at [1, 0] rfl)) <|
        .result (.at 0 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
      .loop (.add (.parameter 0) (.literal 1)) (.at 1 rfl)
          (.more (.more .none (.at 8 rfl)) (.at 0 rfl))
        (.compute (.function (.at 0 rfl) [] (.at [2, 1] rfl)) <|
        .compute (.tuple (.at [1, 0] rfl)) <|
        .result (.at 0 rfl)) <|
      .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `summed<d, m>(pairs)`. -/
def summed (d m : Nat) (pairs : Nat → Nat → Nat → F) : Nat → F :=
  stateAt (fun i s => fun j => s j +
      (stateAt (fun j t => times j t (pairs i 0 j) (pairs i 1 j - pairs i 0 j))
      (fun _ => ((1 : Nat) : F)) d) j) (repeated (d + 1) ((0 : Nat) : F)) m

/-- `value` as typed code. -/
def value.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .primitive key% "field"]
  result := .primitive key% "field"
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.tuple (.at [2, 0] rfl)) <|
    .loop (.add (.parameter 0) (.literal 1)) (.at 0 rfl) (.more .none (.at 6 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [3, 0] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [2, 0] rfl)) <|
      .compute (.part (.at 4 rfl) (.at 1 rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [0, 12] rfl)) <|
      .compute (.tuple (.at [2, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `value<d>(p, r)`. -/
def value (d : Nat) (p : Nat → F) (r : F) : F :=
  (stateAt (fun i s => (s.1 + p i * s.2.1, s.2.1 * r, ())) (((0 : Nat) : F), ((1 : Nat) : F), ())
      (d + 1)).1

/-- `ends` as typed code. -/
def ends.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .primitive key% "field"
  body :=
    .compute (.get (.literal 0) (.parameter 0) (.at 0 rfl)) <|
    .loop (.add (.parameter 0) (.literal 1)) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.function (.at 0 rfl) [] (.at [0, 1] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `ends<d>(p)`. -/
def ends (d : Nat) (p : Nat → F) : F :=
  stateAt (fun i s => s + p i) (p 0) (d + 1)

/-- `product` as typed code. -/
def product.typed : Function primitives where
  parameters := [.sequence (.sequence (.primitive key% "field")), .sequence
      (.primitive key% "field")]
  result := .primitive key% "field"
  body :=
    .loop (.parameter 1) (.at 1 rfl) (.more .none (.at 0 rfl))
      (.compute (.chunks (.two (.index 1)) (.literal 2) (.at 0 rfl)) <|
      .call fixed.typed.body [.parameter 0, .two (.index 1)] (.at [0, 2] rfl) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.get (.literal 0) (.literal 0) (.at 0 rfl)) <|
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 2 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [0, 1] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `product<d, n>(table, point)`. -/
def product (d n : Nat) (table : Nat → Nat → F) (point : Nat → F) : F :=
  stateAt (fun i s => s * (stateAt
      (fun i s => fixed d (2 ^ (n - i - 1)) (fun j k => s (j * 2 + k)) (point i)) table n) 0 i)
      ((1 : Nat) : F) d

/-- `total` as typed code. -/
def total.typed : Function primitives where
  parameters := [.sequence (.sequence (.primitive key% "field"))]
  result := .primitive key% "field"
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 2 rfl))
      (.compute (.natural 1) <|
      .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
      .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 3 rfl))
        (.compute (.function (.at 2 rfl) [] (.at [0, 1] rfl)) <|
        .compute (.tuple (.at [] rfl)) <|
        .compute (.tuple (.at [1, 0] rfl)) <|
        .result (.at 0 rfl)) <|
      .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [4, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `total<d, m>(table)`. -/
def total (d m : Nat) (table : Nat → Nat → F) : F :=
  stateAt (fun i s => s + (stateAt (fun j t => t * table i j) ((1 : Nat) : F) d)) ((0 : Nat) : F) m

/-- `above` as typed code. -/
def above.typed : Function primitives where
  parameters := [.sequence (.sequence (.primitive key% "field"))]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.get (.literal 0) (.literal 1) (.at 0 rfl)) <|
    .compute (.get (.literal 1) (.literal 0) (.at 1 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 2 rfl)) (.at 1 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [2, 1] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `above<m>(halves)`. -/
def above (_m : Nat) (halves : Nat → Nat → F) : Nat → F :=
  fun j => halves 0 j * halves 1 j

/-- `stacked` as typed code. -/
def stacked.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .loop (.parameter 0) (.at 0 rfl) .none
      (.compute (.chunks (.literal 2) (.two (.index 1)) (.at 0 rfl)) <|
      .call above.typed.body [.two (.index 1)] (.at [0] rfl) <|
      .compute (.tuple (.at [0, 2] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `stacked<n>(inputs)`. -/
def stacked (n : Nat) (inputs : Nat → F) : Nat → Nat → F :=
  stateAt (fun i s => above (2 ^ (n - i - 1)) (fun j k => s (j * 2 ^ (n - i - 1) + k))) inputs

/-- `same` as typed code. -/
def same.typed : Function primitives where
  parameters := [.sequence (.sequence (.primitive key% "field"))]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .result (.at 0 rfl)

/-- The function `same<m, k>(stack)`. -/
def same (_m _k : Nat) (stack : Nat → Nat → F) : Nat → Nat → F :=
  stack

/-- `layers` as typed code. -/
def layers.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .call stacked.typed.body [.parameter 0] (.at [0] rfl) <|
    .loop (.parameter 0) (.at 0 rfl) .none
      (.compute (.get (.index 1) (.index 0) (.at 0 rfl)) <|
      .call same.typed.body [.index 0, .add (.index 1) (.literal 1)] (.at [1] rfl) <|
      .compute (.tuple (.at [0, 1] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `layers<n>(inputs)`. -/
def layers (n : Nat) (inputs : Nat → F) : Nat → Nat → F :=
  fun j => stateAt (fun i s => same i (n - i - 1 + 1) s) (stacked n inputs) j (n - j - 1)

/-- `scaled` as typed code. -/
def scaled.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .primitive key% "field"]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 2 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [1, 3] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `scaled<m>(xs, x)`. -/
def scaled (_m : Nat) (xs : Nat → F) (x : F) : Nat → F :=
  fun j => xs j * x

/-- `weights` as typed code. -/
def weights.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.list (.at 0 rfl) []) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 3 rfl))
      (.compute (.natural 1) <|
      .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
      .compute (.function (.at 1 rfl) [] (.at [0, 3] rfl)) <|
      .call scaled.typed.body [.two (.index 0)] (.at [3, 0] rfl) <|
      .call scaled.typed.body [.two (.index 0)] (.at [4, 5] rfl) <|
      .compute (.append (.two (.index 0)) (.two (.index 0)) (.at 1 rfl) (.at 0 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `weights<m>(place)`. -/
def weights (m : Nat) (place : Nat → F) : Nat → F :=
  stateAt (fun i s => fun j => if j < 2 ^ i then scaled (2 ^ i) s (((1 : Nat) : F) - place i) j else
      scaled (2 ^ i) s (place i) (j - 2 ^ i)) (fun _ => ((1 : Nat) : F)) m

/-- `weight` as typed code. -/
def weight.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
  result := .primitive key% "field"
  body :=
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 5 rfl)) (.at 4 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [2, 1] rfl)) <|
      .compute (.function (.at 1 rfl) [] (.at [6, 3] rfl)) <|
      .compute (.function (.at 1 rfl) [] (.at [7, 3] rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [1, 0] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [3, 0] rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [5, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `weight<m>(place, point)`. -/
def weight (m : Nat) (place : Nat → F) (point : Nat → F) : F :=
  stateAt (fun i s => s * (place i * point i + (((1 : Nat) : F) - place i) *
      (((1 : Nat) : F) - point i))) ((1 : Nat) : F) m

/-- `evaluate` as typed code. -/
def evaluate.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
  result := .primitive key% "field"
  body :=
    .call weights.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .loop (.two (.parameter 0)) (.at 0 rfl) (.more (.more .none (.at 2 rfl)) (.at 4 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [2, 1] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [1, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `evaluate<n>(column, point)`. -/
def evaluate (n : Nat) (column : Nat → F) (point : Nat → F) : F :=
  stateAt (fun i s => s + weights n point i * column i) ((0 : Nat) : F) (2 ^ n)

/-- `columns` as typed code. -/
def columns.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .sequence
      (.sequence (.primitive key% "field"))]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .compute (.get (.literal 0) (.literal 1) (.at 0 rfl)) <|
    .compute (.get (.literal 1) (.literal 0) (.at 1 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl)
        (.more (.more (.more .none (.at 4 rfl)) (.at 2 rfl)) (.at 1 rfl))
      (.compute (.list (.at 3 rfl) [(.at 2 rfl), (.at 1 rfl)]) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `columns<m>(xs, halves)`. -/
def columns (_m : Nat) (xs : Nat → F) (halves : Nat → Nat → F) : Nat → Nat → F :=
  fun j => listed (xs j) [halves 0 j, halves 1 j]

/-- `layered` as typed code. -/
def layered.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .sequence (.primitive key% "field"),
      .primitive key% "field", .primitive key% "field", .primitive key% "field"]
  result := .bool
  body :=
    .call weight.typed.body [.parameter 0] (.at [4, 3] rfl) <|
    .compute (.function (.at 2 rfl) [] (.at [0, 3] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [0, 3] rfl)) <|
    .compute (.equal .primitive (.at 0 rfl) (.at 3 rfl)) <|
    .result (.at 0 rfl)

/-- The function `layered<m>(place, point, low, high, last)`. -/
def layered [DecidableEq F] (m : Nat) (place : Nat → F) (point : Nat → F) (low : F) (high : F)
    (last : F) : Bool :=
  decide (weight m place point * low * high = last)

/-- `multiplied` as typed code. -/
def multiplied.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .primitive key% "field"
  body :=
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 2 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [0, 1] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `multiplied<m>(xs)`. -/
def multiplied (m : Nat) (xs : Nat → F) : F :=
  stateAt (fun i s => s * xs i) ((1 : Nat) : F) m

/-- `weighed` as typed code. -/
def weighed.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
  result := .primitive key% "field"
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 3 rfl)) (.at 2 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [2, 1] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [1, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `weighed<m>(shares, values)`. -/
def weighed (m : Nat) (shares : Nat → F) (values : Nat → F) : F :=
  stateAt (fun i s => s + shares i * values i) ((0 : Nat) : F) m

/-- `plus` as typed code. -/
def plus.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 2 rfl)) (.at 1 rfl))
      (.compute (.function (.at 0 rfl) [] (.at [2, 1] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `plus<m>(xs, ys)`. -/
def plus (_m : Nat) (xs : Nat → F) (ys : Nat → F) : Nat → F :=
  fun j => xs j + ys j

/-- `computed` as typed code. -/
def computed.typed : Function primitives where
  parameters := [.sequence (.tuple
      [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]), .sequence (.primitive key% "field")]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.two (.parameter 0)) (.at 0 rfl) (.more .none (.at 4 rfl))
      (.compute (.part (.at 1 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
      .call evaluate.typed.body [.parameter 0] (.at [7, 0] rfl) <|
      .compute (.part (.at 4 rfl) (.at 2 rfl)) <|
      .call evaluate.typed.body [.parameter 0] (.at [9, 0] rfl) <|
      .compute (.function (.at 1 rfl) [] (.at [8, 4] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [3, 1] rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [1, 0] rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [7, 5] rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [0, 4] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [2, 0] rfl)) <|
      .compute (.tuple (.at [11, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `computed<w>(gates, values)`. -/
def computed (w : Nat) (gates : Nat → F × (Nat → F) × (Nat → F) × Unit) (values : Nat → F) : Nat →
    F :=
  fun j => (((1 : Nat) : F) - (gates j).1) *
      (evaluate w values (gates j).2.1 + evaluate w values (gates j).2.2.1) + (gates j).1 * evaluate
      w values (gates j).2.1 * evaluate w values (gates j).2.2.1

/-- `flat` as typed code. -/
def flat.typed : Function primitives where
  parameters := [.sequence (.sequence (.primitive key% "field"))]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .call repeated.typed.body [.literal 0] (.at [0] rfl) <|
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 3 rfl))
      (.compute (.append (.mul (.parameter 0) (.index 0)) (.parameter 0) (.at 0 rfl) (.at 1 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `flat<m, k>(rows)`. -/
def flat (m k : Nat) (rows : Nat → Nat → F) : Nat → F :=
  stateAt (fun i s => fun j => if j < m * i then s j else rows i (j - m * i))
      (repeated 0 ((0 : Nat) : F)) k

/-- `place` as typed code. -/
def place.typed : Function primitives where
  parameters := [.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 2 rfl)) <|
    .compute (.append (.parameter 0) (.parameter 0) (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 3 rfl) (.at 0 rfl)) <|
    .compute (.list (.at 0 rfl) []) <|
    .compute (.append (.mul (.literal 2) (.parameter 0)) (.literal 1) (.at 2 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `place<w>(gate)`. -/
def place (w : Nat) (gate : F × (Nat → F) × (Nat → F) × Unit) : Nat → F :=
  fun j => if j < 2 * w then if j < w then gate.2.1 j else gate.2.2.1 (j - w) else gate.1

/-- `wired` as typed code. -/
def wired.typed : Function primitives where
  parameters := [.sequence (.tuple
      [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]), .sequence (.primitive key% "field")]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .call repeated.typed.body [.mul (.literal 2) (.two (.mul (.literal 2) (.parameter 0)))]
        (.at [0] rfl) <|
    .loop (.two (.parameter 0)) (.at 0 rfl) (.more (.more .none (.at 4 rfl)) (.at 3 rfl))
      (.call place.typed.body [.parameter 0] (.at [2] rfl) <|
      .call weights.typed.body [.add (.mul (.literal 2) (.parameter 0)) (.literal 1)] (.at [0] rfl)
          <|
      .call scaled.typed.body [.mul (.literal 2) (.two (.mul (.literal 2) (.parameter 0)))]
          (.at [0, 3] rfl) <|
      .call plus.typed.body [.mul (.literal 2) (.two (.mul (.literal 2) (.parameter 0)))]
          (.at [3, 0] rfl) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `wired<w>(gates, shares)`. -/
def wired (w : Nat) (gates : Nat → F × (Nat → F) × (Nat → F) × Unit) (shares : Nat → F) : Nat → F :=
  stateAt (fun i s => plus (2 ^ (2 * w + 1)) s
      (scaled (2 ^ (2 * w + 1)) (weights (2 * w + 1) (place w (gates i))) (shares i)))
      (repeated (2 ^ (2 * w + 1)) ((0 : Nat) : F)) (2 ^ w)

/-- `wires` as typed code. -/
def wires.typed : Function primitives where
  parameters := [.sequence (.tuple
      [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]), .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.two (.parameter 0)) (.at 0 rfl) .none
      (.compute (.tuple (.at [0, 2] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.two (.parameter 0)) (.at 0 rfl) (.more .none (.at 3 rfl))
      (.call repeated.typed.body [.two (.parameter 0)] (.at [1] rfl) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .loop (.two (.parameter 0)) (.at 1 rfl) (.more .none (.at 0 rfl))
      (.call plus.typed.body [.two (.parameter 0)] (.at [8, 1] rfl) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .call wired.typed.body [.parameter 0] (.at [9, 8] rfl) <|
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .call repeated.typed.body [.two (.mul (.literal 2) (.parameter 0))] (.at [0] rfl) <|
    .compute (.part (.at 9 rfl) (.at 1 rfl)) <|
    .call flat.typed.body [.two (.parameter 0), .two (.parameter 0)] (.at [0] rfl) <|
    .compute (.append (.two (.mul (.literal 2) (.parameter 0)))
        (.two (.mul (.literal 2) (.parameter 0))) (.at 2 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 7 rfl) (.at 1 rfl)) <|
    .call flat.typed.body [.two (.parameter 0), .two (.parameter 0)] (.at [0] rfl) <|
    .compute (.part (.at 12 rfl) (.at 1 rfl)) <|
    .call flat.typed.body [.two (.parameter 0), .two (.parameter 0)] (.at [0] rfl) <|
    .compute (.append (.two (.mul (.literal 2) (.parameter 0)))
        (.two (.mul (.literal 2) (.parameter 0))) (.at 2 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.mul (.literal 2) (.two (.mul (.literal 2) (.parameter 0)))) (.at 0 rfl)
        (.more (.more (.more .none (.at 12 rfl)) (.at 6 rfl)) (.at 1 rfl))
      (.compute (.list (.at 3 rfl) [(.at 2 rfl), (.at 1 rfl)]) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `wires<w>(gates, shares, values)`. -/
def wires (w : Nat) (gates : Nat → F × (Nat → F) × (Nat → F) × Unit) (shares : Nat → F)
    (values : Nat → F) : Nat → Nat → F :=
  fun k => listed (wired w gates shares k)
      [if k < 2 ^ (2 * w) then repeated (2 ^ (2 * w)) ((1 : Nat) : F) k else flat (2 ^ w) (2 ^ w)
      (fun _ => values) (k - 2 ^ (2 * w)), if k < 2 ^ (2 * w) then flat (2 ^ w) (2 ^ w)
      (fun j => plus (2 ^ w) values (repeated (2 ^ w) (values j))) k else flat (2 ^ w) (2 ^ w)
      (fun j => repeated (2 ^ w) (values j)) (k - 2 ^ (2 * w))]

/-- `kept` as typed code. -/
def kept.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .sequence (.primitive key% "field")
  body :=
    .result (.at 0 rfl)

/-- The function `kept<i, k>(xs)`. -/
def kept (_i _k : Nat) (xs : Nat → F) : Nat → F :=
  xs

/-- `initial` as typed code. -/
def initial.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .call repeated.typed.body [.literal 0] (.at [0] rfl) <|
    .compute (.tuple (.at [3, 0] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) .none
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.get (.index 1) (.add (.index 0) (.literal 1)) (.at 0 rfl)) <|
      .compute (.list (.at 0 rfl) []) <|
      .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
      .compute (.append (.literal 1) (.index 0) (.at 1 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
      .call kept.typed.body [.index 0, .add (.index 1) (.literal 1)] (.at [0] rfl) <|
      .compute (.tuple (.at [0, 2] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `initial<m>(xs)`. -/
def initial (m : Nat) (xs : Nat → F) : Nat → F :=
  (stateAt (fun i (s : (Nat → F) × (Nat → F) × Unit) =>
      (kept i (m - i - 1 + 1) s.1, fun j => if j < 1 then s.1 (m - i - 1) else s.2.1 (j - 1), ()))
      (xs, repeated 0 ((0 : Nat) : F), ()) m).2.1

/-- `inputs_at` as typed code. -/
def inputs_at.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field")]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .call initial.typed.body [.mul (.literal 2) (.parameter 0)] (.at [0] rfl) <|
    .compute (.chunks (.literal 2) (.parameter 0) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `inputs_at<w>(point)`. -/
def inputs_at (w : Nat) (point : Nat → F) : Nat → Nat → F :=
  fun j k => initial (2 * w) point (j * w + k)

/-- `closed` as typed code. -/
def closed.typed : Function primitives where
  parameters := [.sequence (.tuple
      [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]), .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field"), .sequence (.primitive key% "field")]
  result := .primitive key% "field"
  body :=
    .compute (.get (.mul (.literal 2) (.parameter 0)) (.literal 0) (.at 1 rfl)) <|
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.function (.at 1 rfl) [] (.at [0, 2] rfl)) <|
    .compute (.get (.literal 0) (.literal 1) (.at 4 rfl)) <|
    .compute (.get (.literal 1) (.literal 0) (.at 5 rfl)) <|
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .loop (.two (.parameter 0)) (.at 0 rfl) (.more (.more .none (.at 10 rfl)) (.at 11 rfl))
      (.call place.typed.body [.parameter 0] (.at [1] rfl) <|
      .call weight.typed.body [.add (.mul (.literal 2) (.parameter 0)) (.literal 1)]
          (.at [0, 13] rfl) <|
      .compute (.function (.at 2 rfl) [] (.at [4, 0] rfl)) <|
      .compute (.function (.at 0 rfl) [] (.at [3, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [9, 5] rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [7, 0] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [2, 0] rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [8, 7] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [10, 0] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [14, 9] rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [1, 0] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [4, 0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `closed<w>(gates, shares, point, said)`. -/
def closed (w : Nat) (gates : Nat → F × (Nat → F) × (Nat → F) × Unit) (shares : Nat → F)
    (point : Nat → F) (said : Nat → F) : F :=
  (stateAt (fun i s => s + shares i * weight (2 * w + 1) (place w (gates i)) point) ((0 : Nat) : F)
      (2 ^ w)) * (((1 : Nat) : F) - point (2 * w) + point (2 * w) * said 0) *
      ((((1 : Nat) : F) - point (2 * w)) * (said 0 + said 1) + point (2 * w) * said 1)

/-- `carried` as typed code. -/
def carried.typed : Function primitives where
  parameters := [.sequence (.sequence
      (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]))]
  result := .sequence (.sequence (.tuple
      [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]))
  body :=
    .result (.at 0 rfl)

/-- The function `carried<w, m, k>(circuit)`. -/
def carried (_w _m _k : Nat) (circuit : Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) : Nat → Nat →
    F × (Nat → F) × (Nat → F) × Unit :=
  circuit

/-- `below` as typed code. -/
def below.typed : Function primitives where
  parameters := [.sequence (.sequence
      (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])), .sequence (.primitive key% "field")]
  result := .sequence (.sequence (.primitive key% "field"))
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.literal 0) (.at 0 rfl) .none
      (.compute (.tuple (.at [0, 2] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .compute (.tuple (.at [3, 0] rfl)) <|
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 5 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.list (.at 0 rfl) []) <|
      .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
      .compute (.append (.literal 1) (.index 0) (.at 1 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 4 rfl) (.at 0 rfl)) <|
      .call computed.typed.body [.parameter 0] (.at [6, 0] rfl) <|
      .compute (.tuple (.at [0, 2] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `below<w, n>(circuit, inputs)`. -/
def below (w n : Nat) (circuit : Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) (inputs : Nat → F) :
    Nat → Nat → F :=
  (stateAt (fun i (s : (Nat → F) × (Nat → Nat → F) × Unit) =>
      (computed w (circuit i) s.1, fun j => if j < 1 then s.1 else s.2.1 (j - 1), ()))
      (inputs, fun _ => inputs, ()) n).2.1

/-- `through` as typed code. -/
def through.typed : Function primitives where
  parameters := [.sequence (.sequence
      (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])), .sequence (.primitive key% "field")]
  result := .sequence (.primitive key% "field")
  body :=
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.call computed.typed.body [.parameter 0] (.at [1, 0] rfl) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `through<w, n>(circuit, inputs)`. -/
def through (w n : Nat) (circuit : Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) (inputs : Nat → F)
    : Nat → F :=
  stateAt (fun i s => computed w (circuit i) s) inputs n

/-- `agree` as typed code. -/
def agree.typed : Function primitives where
  parameters := [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
  result := .bool
  body :=
    .compute (.boolean true) <|
    .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 2 rfl)) (.at 1 rfl))
      (.compute (.tuple (.at [0, 2] rfl)) <|
      .compute (.boolean true) <|
      .compute (.tuple (.at [0, 3] rfl)) <|
      .compute (.equal (.pair .bool (.pair .primitive .unit)) (.at 2 rfl) (.at 0 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `agree<m>(xs, ys)`. -/
def agree [DecidableEq F] (m : Nat) (xs : Nat → F) (ys : Nat → F) : Bool :=
  stateAt (fun i s => decide ((s, xs i, ()) = (true, ys i, ()))) true m

/-- `Adds` as typed code. -/
def Adds.typed : Function primitives where
  parameters := [.tuple [.sequence (.sequence (.primitive key% "field")), .primitive key% "field"],
      .tuple []]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .call total.typed.body [.parameter 0, .two (.parameter 1)] (.at [0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Adds<d, n>(claim, witness)`. -/
def Adds [DecidableEq F] (d n : Nat) (claim : (Nat → Nat → F) × F × Unit) (_witness : Unit) : Bool
    :=
  decide (total d (2 ^ n) claim.1 = claim.2.1)

/-- `Multiplies` as typed code. -/
def Multiplies.typed : Function primitives where
  parameters := [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"], .tuple []]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .call multiplied.typed.body [.two (.parameter 0)] (.at [0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Multiplies<n>(claim, witness)`. -/
def Multiplies [DecidableEq F] (n : Nat) (claim : (Nat → F) × F × Unit) (_witness : Unit) : Bool :=
  decide (multiplied (2 ^ n) claim.1 = claim.2.1)

/-- `ComputesAt` as typed code. -/
def ComputesAt.typed : Function primitives where
  parameters := [.tuple [.sequence
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])), .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field"), .primitive key% "field"], .tuple []]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .call through.typed.body [.parameter 0, .parameter 1] (.at [1, 0] rfl) <|
    .compute (.part (.at 4 rfl) (.at 2 rfl)) <|
    .call evaluate.typed.body [.parameter 0] (.at [1, 0] rfl) <|
    .compute (.part (.at 6 rfl) (.at 3 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `ComputesAt<w, n>(claim, witness)`. -/
def ComputesAt [DecidableEq F] (w n : Nat)
    (claim : (Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) × (Nat → F) × (Nat → F) × F × Unit)
    (_witness : Unit) : Bool :=
  decide (evaluate w (through w n claim.1 claim.2.1) claim.2.2.1 = claim.2.2.2.1)

/-- `Computes` as typed code. -/
def Computes.typed : Function primitives where
  parameters := [.tuple [.sequence
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])), .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")], .tuple []]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .call through.typed.body [.parameter 0, .parameter 1] (.at [1, 0] rfl) <|
    .compute (.part (.at 4 rfl) (.at 2 rfl)) <|
    .call agree.typed.body [.two (.parameter 0)] (.at [1, 0] rfl) <|
    .result (.at 0 rfl)

/-- The function `Computes<w, n>(claim, witness)`. -/
def Computes [DecidableEq F] (w n : Nat)
    (claim : (Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) × (Nat → F) × (Nat → F) × Unit)
    (_witness : Unit) : Bool :=
  agree (2 ^ w) (through w n claim.1 claim.2.1) claim.2.2.1

end

end QuodSchemes.SumCheckRules
