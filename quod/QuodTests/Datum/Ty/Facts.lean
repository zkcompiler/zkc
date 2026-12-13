module

import Quod.Datum.Ty.Facts

/-!
# Tests of the facts of written types

Each fact is decided on the form of a written type and holds at every natural, so a type
whose fact depends on the value of a natural does not have it: a natural below a bare
parameter may be below zero, and is no coin type and has no value by its form.
-/

namespace QuodTests.Datum.Ty.Facts

open Quod.Datum

/-! ## Data -/

-- A written type is data where it holds no handle; a family parameter is data where its
-- class says so.
example : (Ty.tuple [.bool, .sequence (.primitive key% "field") (.parameter 0)]).isData
    (fun _ => false) = true := rfl
example : (Ty.variant [.tuple [], .handle key% "word" [.literal 2] []]).isData
    (fun _ => true) = false := rfl
example : (Ty.sequence (.parameter 0 []) (.literal 4)).isData (fun _ => false) = false := rfl
example : (Ty.sequence (.parameter 0 []) (.literal 4)).isData (· == 0) = true := rfl

/-! ## Coin types -/

-- A coin type: no natural without a bound, no bytes, no case, no handle; a primitive type
-- where the vocabulary says so, and a family parameter where its class is of coins.
example : (Ty.tuple [.bool, .bounded (.literal 7), .sequence (.primitive key% "field")
    (.parameter 0)]).isCoin (· == key% "field") (fun _ => false) = true := by decide
example : (Ty.sequence (.primitive key% "group") (.parameter 0)).isCoin (· == key% "field")
    (fun _ => false) = false := by decide
example : [Ty.nat, .bytes, .variant [.bool], .handle key% "word" [] [], .parameter 0 []].map
    (·.isCoin (fun _ => true) (fun _ => false)) = [false, false, false, false, false] := by
  decide
example : (Ty.tuple [.parameter 0 [], .parameter 1 []]).isCoin (fun _ => false) (· == 0) =
    false := by decide
example : (Ty.sequence (.parameter 0 []) (.literal 4)).isCoin (fun _ => false) (· == 0) =
    true := by decide

-- A natural below a bound is a coin type where the bound is positive by its form: a literal
-- above zero, a size with a positive literal part, a power of two. Below a bare parameter,
-- below a product with a parameter, or below zero it is none, whatever a run gives.
example : [Size.literal 7, (Size.parameter 0).add (.literal 1), Size.two (.parameter 0),
    (Size.literal 3).mul (Size.two (.index 1))].map
      (fun bound => (Ty.bounded bound).isCoin (fun _ => false) (fun _ => false)) =
    [true, true, true, true] := by decide
example : [Size.literal 0, Size.parameter 0, (Size.literal 2).mul (.parameter 0),
    (Size.parameter 0).mul ((Size.parameter 1).add (.literal 1)), Size.select [1, 2] (.index 0),
    Size.sum (.literal 1) (.parameter 0)].map
      (fun bound => (Ty.bounded bound).isCoin (fun _ => false) (fun _ => false)) =
    [false, false, false, false, false, false] := by decide

/-! ## Types with a value -/

-- A natural below a bound has a value where the bound is positive by its form; a variant
-- where a case has one, and the empty variant has none; a tuple where every part has one.
example : [Ty.bool, .nat, .bytes, .primitive key% "field", .handle key% "word" [] [],
    .bounded (Size.two (.parameter 0)), .tuple [], .variant [.variant [], .bool],
    .tuple [.bool, .bounded (.literal 1)]].map (·.inhabited (fun _ => false)) =
    [true, true, true, true, true, true, true, true, true] := by decide
example : [Ty.bounded (.parameter 0), .bounded (.literal 0), .variant [],
    .variant [.variant [], .bounded (.parameter 0)], .tuple [.bool, .variant []],
    .parameter 0 []].map (·.inhabited (fun _ => false)) =
    [false, false, false, false, false, false] := by decide

-- A literal zero witnesses emptiness. A variable length may require an actual item.
example : (Ty.sequence (.variant []) (.literal 0)).inhabited (fun _ => false) = true := by
  decide
example : (Ty.sequence (.variant []) (.parameter 0)).inhabited (fun _ => false) = false := by
  decide
example : (Ty.sequence (.variant []) (.literal 1)).inhabited (fun _ => false) = false := by
  decide
example : (Ty.sequence .bool (.parameter 0)).inhabited (fun _ => false) = true := by decide

-- A family parameter has a value where its class gives it one.
example : (Ty.tuple [.parameter 0 [], .parameter 1 []]).inhabited (· == 0) = false := by decide
example : (Ty.tuple [.parameter 0 [], .parameter 0 [.literal 2]]).inhabited (· == 0) = true := by
  decide

/-! ## Sizes in normal form -/

/-- Five, written as two terms that its own operations would add. -/
def fiveUnadded : Size := .mk [.mk 2 [] (.mk []), .mk 3 [] (.mk [])]

-- A type is in normal form where each of its sizes is: a bound, a length, an argument of a
-- handle and of a family parameter, at any depth.
example : fiveUnadded.normal = false := by decide
example : [Ty.bounded fiveUnadded, .sequence .bool fiveUnadded,
    .tuple [.bool, .sequence (.bounded fiveUnadded) (.literal 2)],
    .handle key% "word" [fiveUnadded] [], .handle key% "word" [] [.bounded fiveUnadded],
    .parameter 0 [fiveUnadded], .variant [.bounded fiveUnadded]].map (·.normal) =
    [false, false, false, false, false, false, false] := by decide
example : [Ty.bounded (.literal 5), .sequence .bool ((Size.literal 2).add (.literal 3)),
    .handle key% "word" [Size.two (.parameter 0)] [.bounded (.index 1)],
    .parameter 0 [(Size.parameter 0).add (.literal 1)]].map (·.normal) =
    [true, true, true, true] := by decide

end QuodTests.Datum.Ty.Facts
