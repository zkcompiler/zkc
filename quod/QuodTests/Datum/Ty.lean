module

meta import Quod.Codec.Ty
import Quod.Datum.Ground
meta import Quod.Datum.Ground
import QuodTests.Datum.Expect

/-!
# Tests of written types

The bytes of each constructor are fixed here, because the identity of a definition rests on
them. Evaluation is tested by running it and, at symbolic parameters, by the kernel.
-/

namespace QuodTests.Datum.Ty

open Quod.Datum QuodTests.Datum

/-- A tuple of a sequence of `n / 2 ^ i` naturals below `n` and a Boolean: `n` is the first
natural parameter and `i` the innermost public natural. -/
meta def round : Ty :=
  .tuple [.sequence (.bounded (.parameter 0)) (.div (.parameter 0) (.pow (.literal 2) (.index 0))),
    .bool]

/-! ## The bytes of each constructor -/

#guard (NatExpr.write .empty (.literal 300)).data == #[0, 172, 2]
#guard (NatExpr.write .empty (.parameter 2)).data == #[1, 2]
#guard (NatExpr.write .empty (.index 1)).data == #[2, 1]
#guard (NatExpr.write .empty (.add (.literal 1) (.literal 2))).data == #[3, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.sub (.literal 1) (.literal 2))).data == #[4, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.mul (.literal 1) (.literal 2))).data == #[5, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.div (.literal 1) (.literal 2))).data == #[6, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.pow (.literal 1) (.literal 2))).data == #[7, 0, 1, 0, 2]

#guard (Ty.write .empty .bool).data == #[0]
#guard (Ty.write .empty .nat).data == #[1]
#guard (Ty.write .empty (.bounded (.literal 5))).data == #[2, 0, 5]
#guard (Ty.write .empty .bytes).data == #[3]
#guard (Ty.write .empty (.primitive key% "f")).data == #[4, 1, 102]
#guard (Ty.write .empty (.sequence .bool (.parameter 0))).data == #[5, 0, 1, 0]
#guard (Ty.write .empty (.tuple [.bool, .nat])).data == #[6, 2, 0, 1]
#guard (Ty.write .empty (.variant [])).data == #[7, 0]
#guard (Ty.write .empty (.parameter 1 [.index 0])).data == #[8, 1, 1, 2, 0]
#guard (Ty.write .empty (.handle key% "f" [.literal 1] [.bool])).data == #[9, 1, 102, 1, 0, 1, 1, 0]

/-! ## Equality

The tests below compare types by `==`, so it is first seen to tell types apart. -/

#guard !(Ty.tuple [.nat] == Ty.tuple [.bool])
#guard !(Ty.tuple [.nat] == Ty.tuple [.nat, .nat])
#guard !(Ty.tuple [.nat] == Ty.variant [.nat])
#guard !(Ty.sequence .bool (.literal 1) == Ty.sequence .bool (.literal 2))
#guard !(Ty.parameter 0 [.literal 1] == Ty.parameter 0 [.literal 2])
#guard !(Ty.tuple [.tuple [.variant [.nat]]] == Ty.tuple [.tuple [.variant [.bool]]])
#guard !(NatExpr.add (.literal 1) (.literal 2) == NatExpr.add (.literal 1) (.literal 3))

/-! ## Reading -/

/-- `depth` sequences around a Boolean. -/
meta def nested : Nat → Ty
  | 0 => .bool
  | depth + 1 => .sequence (nested depth) (.literal 1)

-- Each of these types is read back from its canonical bytes.
#guard [Ty.bool, .nat, .bytes, .bounded (.sub (.parameter 3) (.index 0)), .primitive key% "field",
    .tuple [], .variant [.tuple [], .nat], .parameter 0 [], .parameter 2 [.literal 7, .index 1],
    round, .tuple [round, .variant [round, .sequence round (.mul (.literal 2) (.literal 3))]],
    nested 300].all fun type =>
  gives (Bytes.decode Ty.read (Bytes.encode Ty.write type)) type

-- The same on bytes, which does not go through `==` of types: what was read is written as the
-- bytes it was read from.
#guard [round, .tuple [.nat, .variant [.bytes, .sequence .bool (.index 0)]], .parameter 2 [.literal 7],
    nested 50].all fun type =>
  match Bytes.decode Ty.read (Bytes.encode Ty.write type) with
  | .ok read => (Bytes.encode Ty.write read).data == (Bytes.encode Ty.write type).data
  | .error _ => false

-- A tag that names no constructor is refused, with the kind of value that was read.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 10]⟩) (.unknownTag "type" 10)
#guard refuses (Bytes.decode NatExpr.read ⟨#[Bytes.version.toUInt8, 8]⟩)
  (.unknownTag "static expression" 8)
-- A tuple of two with one item, and a sequence without its length, end too early.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 6, 2, 0]⟩) .truncated
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 5, 0]⟩) .truncated
-- Bytes after a type are refused.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 0, 0]⟩) (.trailing 1)

/-! ## Evaluation -/


-- Evaluation is total: a subtraction stops at zero, a division by zero is zero, a position out
-- of range is zero, and a family that is not there is the empty tuple. This is what total
-- evaluation gives where a type is not written over what is in scope; the check that a
-- definition's types are in scope, which makes these cases unreachable for checked code, is
-- owed with the check of a definition.
example : (Ty.bounded (.sub (.parameter 0) (.literal 5))).eval [3] [] [] = .bounded 0 := rfl
example : (Ty.bounded (.div (.parameter 0) (.literal 0))).eval [3] [] [] = .bounded 0 := rfl
example : (Ty.bounded (.parameter 4)).eval [3] [] [] = .bounded 0 := rfl
example : (Ty.parameter 2 []).eval [] [] [] = .tuple [] := rfl

-- A family is applied to the values of its arguments, which are read where it is written:
-- at the natural parameters and the public naturals there.
example : (Ty.parameter 0 [.literal 7, .parameter 0, .index 0]).eval [3]
    [fun arguments => .tuple (arguments.map .bounded)] [5] =
    .tuple [.bounded 7, .bounded 3, .bounded 5] := rfl

/-! ## Instantiation -/

-- The item of a sequence at a position: the innermost public natural is replaced, also under
-- a binder, and an outer one moves inward.
example : Ty.atIndex (.literal 3) (.sequence (.bounded (.index 1)) (.index 0)) =
    .sequence (.bounded (.literal 3)) (.literal 3) := rfl
example : Ty.atIndex (.literal 3) (.bounded (.index 1)) = .bounded (.index 0) := rfl

-- A family at an argument that is the position in a sequence.
example :
    Ty.instantiate [.literal 5] [.sequence .bool (.index 0)]
        (.sequence (.parameter 0 [.index 0]) (.parameter 0)) =
      .sequence (.sequence .bool (.index 0)) (.literal 5) := rfl

-- A family whose body mentions the scope of the use: beyond its argument, the public natural
-- of the use; under a binder of the instantiated type that natural is one further out.
example :
    Ty.instantiate [] [.sequence .bool (.add (.index 0) (.index 1))] (.parameter 0 [.literal 2]) =
      .sequence .bool (.add (.literal 2) (.index 0)) := rfl
example :
    Ty.instantiate [] [.sequence .bool (.add (.index 0) (.index 1))]
        (.sequence (.parameter 0 [.index 0]) (.literal 4)) =
      .sequence (.sequence .bool (.add (.index 0) (.index 1))) (.literal 4) := rfl

-- A family parameter with no family given stays, with its arguments instantiated.
example :
    Ty.instantiate [.literal 7] [] (.parameter 0 [.parameter 0]) = .parameter 0 [.literal 7] := rfl

-- Instantiating and then evaluating is evaluating at the evaluated arguments.
example (n i : Nat) :
    (Ty.instantiate [.div (.parameter 0) (.pow (.literal 2) (.parameter 1))] []
        (.tuple [.sequence .nat (.div (.parameter 0) (.literal 2)), .bounded (.parameter 0)])).eval
      [n, i] [] [] =
    (Ty.tuple [.sequence .nat (.div (.parameter 0) (.literal 2)), .bounded (.parameter 0)]).eval
      [n / 2 ^ i] [] [] := rfl

-- A family written as a type is, at its arguments, the evaluation of the type with the
-- arguments as its innermost public naturals.
example (n r : Nat) :
    (Ty.sequence (.parameter 0 [.index 0]) (.parameter 1)).eval [n, r]
        [Ty.family [n] [] [] (.sequence .bool (.div (.parameter 0) (.pow (.literal 2) (.index 0))))] [] =
      .sequence r (fun i => .sequence (n / 2 ^ i.val) (fun _ => .bool)) := rfl

/-! At symbolic parameters the kernel evaluates a written type to its ground type. -/

example (n i : Nat) :
    (Ty.tuple [.sequence (.bounded (.parameter 0))
        (.div (.parameter 0) (.pow (.literal 2) (.index 0))), .bool]).eval [n] [] [i] =
      .tuple [.sequence (n / 2 ^ i) (fun _ => .bounded n), .bool] :=
  rfl

-- The type of an item may mention its position: layer `i` of `r` has `n / 2 ^ i` Booleans.
example (n r : Nat) :
    (Ty.sequence (.sequence .bool (.div (.parameter 0) (.pow (.literal 2) (.index 0))))
        (.parameter 1)).eval [n, r] [] [] =
      .sequence r (fun i => .sequence (n / 2 ^ i.val) (fun _ => .bool)) :=
  rfl

example (family : List Nat → GroundTy) (n i : Nat) :
    (Ty.parameter 0 [.sub (.parameter 0) (.index 0)]).eval [n] [family] [i] = family [n - i] :=
  rfl

/-! Two ground types that have the same values are equal, although they are written
differently: the count that is left at a position below the length is positive, so adding one
after taking one away is nothing. Beyond the length the two would differ; that is no part of
the type. -/

example (n : Nat) :
    (Ty.sequence (.bounded (.add (.sub (.sub (.parameter 0) (.index 0)) (.literal 1)) (.literal 1)))
        (.parameter 0)).eval [n] [] [] =
      (Ty.sequence (.bounded (.sub (.parameter 0) (.index 0))) (.parameter 0)).eval [n] [] [] := by
  change GroundTy.sequence n (fun position => .bounded (n - position.val - 1 + 1)) =
    GroundTy.sequence n (fun position => .bounded (n - position.val))
  congr 1
  funext position
  congr 1
  omega

-- Where two lengths are equal as numbers, the types are: one rewriting.
example (n i : Nat) :
    (Ty.sequence .bool (.div (.div (.parameter 0) (.pow (.literal 2) (.parameter 1))) (.literal 2))).eval
        [n, i] [] [] =
      (Ty.sequence .bool (.div (.parameter 0) (.pow (.literal 2) (.add (.parameter 1) (.literal 1))))).eval
        [n, i] [] [] := by
  change GroundTy.sequence (n / 2 ^ i / 2) (fun _ => .bool) =
    GroundTy.sequence (n / 2 ^ (i + 1)) (fun _ => .bool)
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-! ## Shape -/

-- Two sequences of the same items have one shape whatever their lengths; a value is recast
-- between them on a condition between numbers.
example : (Ty.sequence .bool (.div (.div (.parameter 0) (.literal 2)) (.literal 2))).sameShape
    (.sequence .bool (.div (.parameter 0) (.literal 4))) = true := by decide
example : (Ty.handle key% "vector" [.parameter 0] [.bool]).sameShape
    (.handle key% "vector" [.literal 8] [.bool]) = true := by decide
-- A value is never recast between two forms: a natural is no handle, a tuple no sequence.
example : Ty.nat.sameShape (.handle key% "vector" [] []) = false := by decide
example : (Ty.tuple [.bool, .bool]).sameShape (.sequence .bool (.literal 2)) = false := by decide
example : (Ty.handle key% "vector" [] []).sameShape (.handle key% "codeword" [] []) = false := by
  decide

/-! ## One type at a run -/

-- The two ways to write a quarter of `n` items are one type at every `n` that is tried, and
-- the comparison does not go through the items: at a length of 2 ^ 40 it is two divisions.
example : (Ty.sequence .bool (.div (.div (.parameter 0) (.literal 2)) (.literal 2))).sameAt [12]
    (.sequence .bool (.div (.parameter 0) (.literal 4))) [] = true := by decide
example : (Ty.sequence .bool (.div (.div (.parameter 0) (.literal 2)) (.literal 2))).sameAt
    [2 ^ 42] (.sequence .bool (.div (.parameter 0) (.literal 4))) [] = true := by decide
-- A third and a quarter are not, where they differ: at twelve, and not at one.
example : (Ty.sequence .bool (.div (.parameter 0) (.literal 3))).sameAt [12]
    (.sequence .bool (.div (.parameter 0) (.literal 4))) [] = false := by decide
example : (Ty.sequence .bool (.div (.parameter 0) (.literal 3))).sameAt [1]
    (.sequence .bool (.div (.parameter 0) (.literal 4))) [] = true := by decide

/-- A triangle of naturals: the item at position `i` is below a bound over `i`. -/
def triangle (bound : NatExpr) : Ty := .sequence (.bounded bound) (.literal 5)

-- Items that mention their position and are written in two ways: compared at each position.
-- `(i + 1) * 2` and `i * 2 + 2` agree at every position; `i * 2 + 2` and `i * 3 + 2` agree at
-- the first position only.
example : (triangle (.mul (.add (.index 0) (.literal 1)) (.literal 2))).sameAt []
    (triangle (.add (.mul (.index 0) (.literal 2)) (.literal 2))) [] = true := by decide
example : (triangle (.add (.mul (.index 0) (.literal 2)) (.literal 2))).sameAt []
    (triangle (.add (.mul (.index 0) (.literal 3)) (.literal 2))) [] = false := by decide
-- Under a loop, the round is a public natural of the run: a table at the round after `i`
-- and one at `i + 1`.
example : (Ty.sequence .bool (.div (.div (.parameter 0) (.pow (.literal 2) (.index 0))) (.literal 2))).sameAt
    [64] (.sequence .bool (.div (.parameter 0) (.pow (.literal 2) (.add (.index 0) (.literal 1))))) [3]
    = true := by decide
-- A family parameter at arguments of the same values; another family is another type.
example : (Ty.parameter 0 [.add (.parameter 0) (.literal 1)]).sameAt [4]
    (.parameter 0 [.literal 5]) [] = true := by decide
example : (Ty.parameter 0 [.literal 5]).sameAt [] (.parameter 1 [.literal 5]) [] = false := by
  decide
-- A handle at the same naturals and types, and no other.
example : (Ty.handle key% "vector" [.parameter 0] [.bool]).sameAt [8]
    (.handle key% "vector" [.literal 8] [.bool]) [] = true := by decide
example : (Ty.handle key% "vector" [.parameter 0] [.bool]).sameAt [4]
    (.handle key% "vector" [.literal 8] [.bool]) [] = false := by decide
example : (Ty.handle key% "vector" [.literal 8] [.bool]).sameAt []
    (.handle key% "vector" [.literal 8] [.nat]) [] = false := by decide

-- Types that are one type at a run have one ground type there.
example (families : List (List Nat → GroundTy)) :
    (Ty.sequence (.parameter 0 [.index 0])
        (.div (.div (.parameter 0) (.literal 2)) (.literal 2))).eval [12] families [] =
      (Ty.sequence (.parameter 0 [.index 0]) (.div (.parameter 0) (.literal 4))).eval [12]
        families [] :=
  Ty.eval_eq_of_sameAt [12] families _ _ [] (by decide)

/-! ## Scope -/

#guard round.wellScoped 1 [] 1
#guard (Ty.parameter 1 [.index 0, .literal 2]).wellScoped 0 [0, 2] 1
-- A natural parameter, a public natural and a family out of range; a family at too few
-- arguments; each also inside a tuple, a variant and a sequence.
#guard !round.wellScoped 0 [] 1
#guard !round.wellScoped 1 [] 0
#guard !(Ty.parameter 2 []).wellScoped 0 [0, 0] 0
#guard !(Ty.parameter 1 [.literal 2]).wellScoped 0 [0, 2] 0
#guard !(Ty.parameter 0 [.index 0]).wellScoped 0 [1] 0
#guard !(Ty.variant [.nat, .tuple [.sequence .bool (.parameter 0)]]).wellScoped 0 [] 0
#guard (Ty.sequence (.bounded (.index 1)) (.literal 2)).wellScoped 0 [] 1
#guard !(Ty.sequence (.bounded (.index 2)) (.literal 2)).wellScoped 0 [] 1
#guard !(Ty.sequence .bool (.index 1)).wellScoped 0 [] 1

-- Strict evaluation gives the value of total evaluation where no default is taken, and none
-- where one would be: a subtraction below zero, a divisor that is zero, a position out of
-- range, also inside a larger expression.
#guard (NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0))).eval? [16] [2] == some 4
#guard (NatExpr.sub (.literal 3) (.literal 5)).eval [] [] == 0
#guard (NatExpr.sub (.literal 3) (.literal 5)).eval? [] [] == none
#guard (NatExpr.sub (.literal 5) (.literal 5)).eval? [] [] == some 0
#guard (NatExpr.div (.literal 3) (.literal 0)).eval [] [] == 0
#guard (NatExpr.div (.literal 3) (.literal 0)).eval? [] [] == none
#guard (NatExpr.parameter 1).eval? [7] [] == none
#guard (NatExpr.index 0).eval? [7] [] == none
#guard (NatExpr.mul (.literal 2) (.add (.literal 1) (.sub (.literal 2) (.literal 3)))).eval? [] [] == none


/-! ## Data and the form of a coin type -/

-- A written type is data where it holds no handle; a family parameter is data where its
-- class says so.
example : (Ty.tuple [.bool, .sequence (.primitive key% "field") (.parameter 0)]).isData
    (fun _ => false) = true := rfl
example : (Ty.variant [.tuple [], .handle key% "word" [.literal 2] []]).isData
    (fun _ => true) = false := rfl
example : (Ty.sequence (.parameter 0 []) (.literal 4)).isData (fun _ => false) = false := rfl
example : (Ty.sequence (.parameter 0 []) (.literal 4)).isData (· == 0) = true := rfl

-- A coin type: no natural without a bound, no bytes, no case, no handle; a primitive type
-- where the vocabulary says so, and a family parameter where its class is of coins.
example : (Ty.tuple [.bool, .bounded (.literal 7), .sequence (.primitive key% "field")
    (.parameter 0)]).coinForm (· == key% "field") (fun _ => false) = true := rfl
example : (Ty.sequence (.primitive key% "group") (.parameter 0)).coinForm (· == key% "field")
    (fun _ => false) = false := rfl
example : [Ty.nat, .bytes, .variant [.bool], .handle key% "word" [] [], .parameter 0 []].map
    (·.coinForm (fun _ => true) (fun _ => false)) = [false, false, false, false, false] := rfl
example : (Ty.tuple [.parameter 0 [], .parameter 1 []]).coinForm (fun _ => false) (· == 0) =
    false := rfl
example : (Ty.sequence (.parameter 0 []) (.literal 4)).coinForm (fun _ => false) (· == 0) =
    true := rfl

end QuodTests.Datum.Ty
