module

meta import Quod.Codec.Ty
import Quod.Datum.Ground
meta import Quod.Datum.Ground
import QuodTests.Support.Expect

/-!
# Tests of written types

The bytes of each constructor are fixed here, with the bytes of a size, because the identity
of a definition rests on them. Evaluation is tested by running it and, at symbolic
parameters, by proof.
-/

namespace QuodTests.Datum.Ty

open Quod.Datum QuodTests

/-- A tuple of a sequence of `2 ^ r` naturals below `n` and a Boolean: `n` is the first natural
parameter and `r` the innermost public natural. -/
meta def round : Ty := .tuple [.sequence (.bounded (.parameter 0)) (Size.two (.index 0)), .bool]

/-! ## The bytes of each constructor

A size is written as the number of its terms and each term; a term as its coefficient, the
number of its atoms, each atom and its exponent; an atom as its tag and its fields. -/

#guard (Size.write .empty (.literal 0)).data == #[0]
#guard (Size.write .empty (.literal 300)).data == #[1, 172, 2, 0, 0]
#guard (Size.write .empty (.parameter 2)).data == #[1, 1, 1, 0, 2, 0]
#guard (Size.write .empty (.index 1)).data == #[1, 1, 1, 1, 1, 0]
#guard (Size.write .empty (Size.two (.parameter 0))).data == #[1, 1, 0, 1, 1, 1, 0, 0, 0]
#guard (Size.write .empty (Size.select [3, 0] (.index 0))).data ==
  #[1, 1, 1, 2, 2, 3, 0, 1, 1, 1, 1, 0, 0, 0]
#guard (Size.write .empty (Size.sum (.index 0) (.parameter 0))).data ==
  #[1, 1, 1, 3, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0]
-- Two terms, in the order of their keys: the number first.
#guard (Size.write .empty ((Size.parameter 0).add (.literal 1))).data ==
  #[2, 1, 0, 0, 1, 1, 0, 0, 0]

#guard (Ty.write .empty .bool).data == #[0]
#guard (Ty.write .empty .nat).data == #[1]
#guard (Ty.write .empty (.bounded (.literal 5))).data == #[2, 1, 5, 0, 0]
#guard (Ty.write .empty .bytes).data == #[3]
#guard (Ty.write .empty (.primitive key% "f")).data == #[4, 1, 102]
#guard (Ty.write .empty (.sequence .bool (.parameter 0))).data == #[5, 0, 1, 1, 1, 0, 0, 0]
#guard (Ty.write .empty (.tuple [.bool, .nat])).data == #[6, 2, 0, 1]
#guard (Ty.write .empty (.variant [])).data == #[7, 0]
#guard (Ty.write .empty (.parameter 1 [.index 0])).data == #[8, 1, 1, 1, 1, 1, 1, 0, 0]
#guard (Ty.write .empty (.handle key% "f" [.literal 1] [.bool])).data ==
  #[9, 1, 102, 1, 1, 1, 0, 0, 1, 0]

/-! ## Equality

The tests below compare types by `==`, so it is first seen to tell types apart. -/

#guard !(Ty.tuple [.nat] == Ty.tuple [.bool])
#guard !(Ty.tuple [.nat] == Ty.tuple [.nat, .nat])
#guard !(Ty.tuple [.nat] == Ty.variant [.nat])
#guard !(Ty.sequence .bool (.literal 1) == Ty.sequence .bool (.literal 2))
#guard !(Ty.parameter 0 [.literal 1] == Ty.parameter 0 [.literal 2])
#guard !(Ty.tuple [.tuple [.variant [.nat]]] == Ty.tuple [.tuple [.variant [.bool]]])
#guard !(Size.two (.parameter 0) == Size.two (.parameter 1))
#guard !(Size.select [1, 2] (.index 0) == Size.select [1, 3] (.index 0))

/-! ## Reading -/

/-- `depth` sequences around a Boolean. -/
meta def nested : Nat → Ty
  | 0 => .bool
  | depth + 1 => .sequence (nested depth) (.literal 1)

/-- Sizes that hold each kind of atom: a natural parameter, a public natural, a read of a
literal table and a sum, with a power of two and a number. -/
meta def atoms : List Size :=
  [(Size.parameter 3).add (.index 0), Size.select [3, 0, 2] (.index 1),
    Size.sum (Size.select [3, 0, 2, 1] (.index 0)) (.parameter 0),
    Size.two ((Size.parameter 0).add (.index 1)), (Size.literal 2).mul (.literal 3)]

-- Each of these types is read back from its canonical bytes.
#guard ([Ty.bool, .nat, .bytes, .primitive key% "field", .tuple [], .variant [.tuple [], .nat],
    .parameter 0 [], .parameter 2 [.literal 7, .index 1], .handle key% "codeword" atoms [.bool],
    round, .tuple [round, .variant [round, .sequence round ((Size.literal 2).mul (.literal 3))]],
    nested 300] ++ atoms.map Ty.bounded ++ atoms.map (Ty.sequence .bool)).all fun type =>
  gives (Bytes.decode Ty.read (Bytes.encode Ty.write type)) type

-- A size that is not in normal form is read back as it was written: that a size is in normal
-- form is no rule of its bytes.
#guard [Ty.bounded (.mk [.mk 2 [] (.literal 0), .mk 3 [] (.literal 0)]),
    .bounded (.mk [.mk 1 [.parameter 1, .parameter 0] (.literal 0)])].all fun type =>
  gives (Bytes.decode Ty.read (Bytes.encode Ty.write type)) type

-- The same on bytes, which does not go through `==` of types: what was read is written as the
-- bytes it was read from.
#guard [round, .tuple [.nat, .variant [.bytes, .sequence .bool (.index 0)]],
    .parameter 2 [.literal 7], nested 50, .bounded (Size.sum (.index 0) (.index 2))].all fun type =>
  match Bytes.decode Ty.read (Bytes.encode Ty.write type) with
  | .ok read => (Bytes.encode Ty.write read).data == (Bytes.encode Ty.write type).data
  | .error _ => false

-- A tag that names no constructor is refused, with the kind of value that was read: a type,
-- and an atom of a size.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 10]⟩) (.unknownTag "type" 10)
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 2, 1, 1, 1, 4]⟩)
  (.unknownTag "atom of a size" 4)
-- A tuple of two with one item, a sequence without its length, and a size of one term without
-- it, end too early.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 6, 2, 0]⟩) .truncated
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 5, 0]⟩) .truncated
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 2, 1]⟩) .truncated
-- Bytes after a type are refused.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 0, 0]⟩) (.trailing 1)

/-! ## Evaluation -/

-- Evaluation is total: a position out of range is zero, and a family that is not there is the
-- empty tuple. This is what total evaluation gives where a type is not written over what is
-- in scope; the check of a definition makes these cases unreachable for checked code.
example : (Ty.bounded (.parameter 4)).eval [3] [] [] = .bounded 0 := rfl
example : (Ty.parameter 2 []).eval [] [] [] = .tuple [] := rfl

-- A read of a literal table is its entry at the position, and zero beyond the table. A read
-- beyond the table is in scope, so checked code can make one.
example : (Ty.bounded (Size.select [5, 6] (.parameter 0))).eval [1] [] [] = .bounded 6 := rfl
example : (Ty.bounded (Size.select [5, 6] (.parameter 0))).eval [3] [] [] = .bounded 0 := rfl

-- A family is applied to the values of its arguments, which are read where it is written:
-- at the natural parameters and the public naturals there.
example : (Ty.parameter 0 [.literal 7, .parameter 0, .index 0]).eval [3]
    [fun arguments => .tuple (arguments.map .bounded)] [5] =
    .tuple [.bounded 7, .bounded 3, .bounded 5] := rfl

/-! ## Instantiation -/

-- The item of a sequence at a position with the items after it: the two innermost public
-- naturals are replaced, also under a binder, and an outer one moves two inward.
example : Ty.atRound (.literal 3) (.literal 4) (.sequence (.bounded (.index 2)) (.index 0)) =
    .sequence (.bounded (.literal 3)) (.literal 3) := by decide
example : Ty.atRound (.literal 3) (.literal 4) (.bounded (.index 2)) = .bounded (.index 0) := by
  decide
example : Ty.atRound (.literal 3) (.literal 4) (.bounded ((Size.index 0).add (.index 1))) =
    .bounded (.literal 7) := by decide

-- The state that a round gives and the state that it is given, written at the round: one more
-- round done, and one more round left. Under a sequence the round's naturals are two further
-- out.
example : Ty.atNext (.sequence (.bounded (.index 2)) (Size.two (.index 1))) =
    .sequence (.bounded ((Size.index 2).add (.literal 1))) (Size.two (.index 1)) := by decide
example : Ty.atCarried (.sequence (.bounded (.index 3)) (Size.two (.index 1))) =
    .sequence (.bounded ((Size.index 3).add (.literal 1))) ((Size.literal 2).mul
      (Size.two (.index 1))) := by decide
-- What is written with the rounds done and the rounds left together is one type at every
-- round: a round gives it as it is given it.
example : Ty.atNext (.bounded ((Size.index 0).add (.index 1))) =
    Ty.atCarried (.bounded ((Size.index 0).add (.index 1))) := by decide

-- A family at an argument that is the position in a sequence.
example :
    Ty.instantiate [.literal 5] [.sequence .bool (.index 0)]
        (.sequence (.parameter 0 [.index 0]) (.parameter 0)) =
      .sequence (.sequence .bool (.index 0)) (.literal 5) := by decide

-- A family whose body mentions the scope of the use: beyond its argument, the public natural
-- of the use; under the two binders of a sequence of the instantiated type that natural is
-- two further out.
example :
    Ty.instantiate [] [.sequence .bool ((Size.index 0).add (.index 1))]
        (.parameter 0 [.literal 2]) =
      .sequence .bool ((Size.literal 2).add (.index 0)) := by decide
example :
    Ty.instantiate [] [.sequence .bool ((Size.index 0).add (.index 1))]
        (.sequence (.parameter 0 [.index 0]) (.literal 4)) =
      .sequence (.sequence .bool ((Size.index 0).add (.index 2))) (.literal 4) := by decide

-- A family parameter with no family given stays, with its arguments instantiated.
example :
    Ty.instantiate [.literal 7] [] (.parameter 0 [.parameter 0]) = .parameter 0 [.literal 7] := by
  decide

-- An instance is built by the operations of sizes: two to one more than a natural, at twice a
-- natural, is two to one more than twice it.
example :
    Ty.instantiate [(Size.literal 2).mul (.parameter 1)] []
        (.sequence .bool (Size.two ((Size.parameter 0).add (.literal 1)))) =
      .sequence .bool ((Size.literal 2).mul (Size.two ((Size.literal 2).mul (.parameter 1)))) := by
  decide

/-! ## At symbolic parameters

The value of a size is a sum of products, which the laws of naturals bring to the form of the
ground type. A sequence's ground type holds its items by position below its length, so two
sequences are shown equal by their lengths and their items. -/

attribute [local simp] Ty.eval Ty.evalAll Ty.family Size.eval Term.evalAll Term.eval
  Atom.evalAll Atom.eval Size.parameter Size.index Size.atom Size.zero Size.literal Size.two
  Size.split Term.split Term.isNumber Size.terms Size.add Term.insertAll Term.insert
  Term.coefficient Term.atoms Term.exponent Term.sameBody Term.bodyKey Atom.keys Atom.key
  Size.key Term.keys Term.key keyBefore

/-- Two sequences are equal where their lengths are and their items are at each position. -/
theorem sequence_eq {length other : Nat} {item : Fin length → GroundTy}
    {items : Fin other → GroundTy} (same : length = other)
    (each : ∀ position : Fin length, item position = items ⟨position.val, same ▸ position.isLt⟩) :
    GroundTy.sequence length item = .sequence other items := by
  subst same
  exact congrArg _ (funext each)

example (n r : Nat) :
    (Ty.sequence (.bounded (.parameter 0)) (Size.two (.index 0))).eval [n] [] [r] =
      .sequence (2 ^ r) (fun _ => .bounded n) :=
  sequence_eq (by simp) fun _ => by simp

-- An item is read at its position and at the number of items after it, which add up to one
-- less than the length.
example (n : Nat) :
    (Ty.sequence (.tuple [.bounded (.index 0), .bounded (.index 1)]) (.parameter 0)).eval
      [n] [] [] =
      .sequence n fun position => .tuple [.bounded position.val, .bounded (n - position.val - 1)] :=
  sequence_eq (by simp) fun _ => by simp

-- The type of an item may mention the number of items after it: the layer with `a` layers
-- after it has `2 ^ a` Booleans, so the layers halve.
example (r : Nat) :
    (Ty.sequence (.sequence .bool (Size.two (.index 1))) (.parameter 0)).eval [r] [] [] =
      .sequence r (fun layer => .sequence (2 ^ (r - layer.val - 1)) (fun _ => .bool)) :=
  sequence_eq (by simp) fun _ => sequence_eq (by simp) fun _ => rfl

example (family : List Nat → GroundTy) (n i : Nat) :
    (Ty.parameter 0 [(Size.parameter 0).add (.index 0)]).eval [n] [family] [i] =
      family [n + i] := by
  simp

-- A family written as a type is, at its arguments, the evaluation of the type with the
-- arguments as its innermost public naturals.
example (n r : Nat) :
    (Ty.sequence (.parameter 0 [.index 0]) (.parameter 1)).eval [n, r]
        [Ty.family [n] [] [] (.sequence .bool ((Size.parameter 0).add (Size.two (.index 0))))]
        [] =
      .sequence r (fun position => .sequence (n + 2 ^ position.val) (fun _ => .bool)) :=
  sequence_eq (by simp) fun _ => sequence_eq (by simp [Nat.add_comm]) fun _ => rfl

-- Instantiating and then evaluating is evaluating at the evaluated arguments.
example (n i : Nat) :
    (Ty.instantiate [Size.two (.parameter 1)] []
        (.sequence (.bounded (.parameter 0)) ((Size.parameter 0).add (.literal 1)))).eval
      [n, i] [] [] =
    (Ty.sequence (.bounded (.parameter 0)) ((Size.parameter 0).add (.literal 1))).eval
      [2 ^ i] [] [] := by
  rw [show Ty.instantiate [Size.two (.parameter 1)] []
      (.sequence (.bounded (.parameter 0)) ((Size.parameter 0).add (.literal 1))) =
    .sequence (.bounded (Size.two (.parameter 1))) ((Size.two (.parameter 1)).add (.literal 1))
    by decide]
  exact sequence_eq (by simp) fun _ => by simp

/-! Two written types that are two data have one ground type where their sizes have one value:
the position and the number of items after it and one more is the length at every position
below it. Beyond the length the two would differ; that is no part of the type. -/

example (n : Nat) :
    (Ty.sequence (.bounded (((Size.index 0).add (.index 1)).add (.literal 1)))
        (.parameter 0)).eval [n] [] [] =
      (Ty.sequence (.bounded (.parameter 0)) (.parameter 0)).eval [n] [] [] :=
  sequence_eq rfl fun position => by
    have below := position.isLt
    simp at below ⊢
    omega

/-! ## One datum

Two written types are compared as data. A size is one datum however the operations of sizes
build it, so the ways of writing a length that they identify give one type. Other sizes give
other types, also where they have one value at every run. -/

-- Two to one more than a natural, and twice two to it: the table of a round with one more
-- round left, and twice the table of the next.
example : Ty.sequence .bool (Size.two ((Size.parameter 0).add (.literal 1))) =
    .sequence .bool ((Size.literal 2).mul (Size.two (.parameter 0))) := by decide
example : Ty.sequence .bool (Size.two ((Size.index 1).add (.literal 1))) =
    .sequence .bool ((Size.literal 2).mul (Size.two (.index 1))) := by decide
-- The rounds done and the rounds left, in either order.
example :
    Ty.bounded ((Size.index 0).add (.index 1)) = .bounded ((Size.index 1).add (.index 0)) := by
  decide
-- Items that mention their position, written in two ways: `(i + 1) * 2` and `i * 2 + 2` are one
-- size; `i * 2 + 2` and `i * 3 + 2` are two.
example : Ty.sequence (.bounded (((Size.index 0).add (.literal 1)).mul (.literal 2))) (.literal 5) =
    .sequence (.bounded (((Size.index 0).mul (.literal 2)).add (.literal 2))) (.literal 5) := by
  decide
example : Ty.sequence (.bounded (((Size.index 0).mul (.literal 2)).add (.literal 2))) (.literal 5) ≠
    .sequence (.bounded (((Size.index 0).mul (.literal 3)).add (.literal 2))) (.literal 5) := by
  decide
-- A family parameter at arguments of one value, and a handle at one length; another family,
-- another kind, other types of items.
example : Ty.parameter 0 [(Size.literal 4).add (.literal 1)] = .parameter 0 [.literal 5] := by
  decide
example : Ty.handle key% "vector" [(Size.literal 2).mul (.parameter 0)] [.bool] =
    .handle key% "vector" [(Size.parameter 0).add (.parameter 0)] [.bool] := by decide
example : Ty.parameter 0 [.literal 5] ≠ .parameter 1 [.literal 5] := by decide
example :
    Ty.handle key% "vector" [.literal 8] [.bool] ≠ .handle key% "vector" [.literal 8] [.nat] := by
  decide
example : Ty.handle key% "vector" [.literal 8] [] ≠ .handle key% "codeword" [.literal 8] [] := by
  decide
-- The position and the items after it and one more, against the length: one ground type
-- (above), two data.
example : Ty.sequence (.bounded (((Size.index 0).add (.index 1)).add (.literal 1))) (.parameter 0) ≠
    .sequence (.bounded (.parameter 0)) (.parameter 0) := by decide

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
-- A sequence binds two public naturals for its item, and none for its length.
#guard (Ty.sequence (.bounded ((Size.index 0).add (.index 1))) (.literal 2)).wellScoped 0 [] 0
#guard (Ty.sequence (.bounded (.index 2)) (.literal 2)).wellScoped 0 [] 1
#guard !(Ty.sequence (.bounded (.index 3)) (.literal 2)).wellScoped 0 [] 1
#guard !(Ty.sequence .bool (.index 1)).wellScoped 0 [] 1
-- A sum binds one public natural for its summand, and none for its count.
#guard (Ty.bounded (Size.sum (.index 0) (.parameter 0))).wellScoped 1 [] 0
#guard !(Ty.bounded (Size.sum (.index 1) (.parameter 0))).wellScoped 1 [] 0
#guard !(Ty.bounded (Size.select [1] (.index 0))).wellScoped 0 [] 0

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
