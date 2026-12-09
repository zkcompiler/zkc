module

import Quod.Datum.Ty
meta import Quod.Datum.Ty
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
#guard (Ty.write .empty (.primitive ⟨"f"⟩)).data == #[4, 1, 102]
#guard (Ty.write .empty (.sequence .bool (.parameter 0))).data == #[5, 0, 1, 0]
#guard (Ty.write .empty (.tuple [.bool, .nat])).data == #[6, 2, 0, 1]
#guard (Ty.write .empty (.variant [])).data == #[7, 0]
#guard (Ty.write .empty (.parameter 1 [.index 0])).data == #[8, 1, 1, 2, 0]

/-! ## Equality

The tests below compare types by `==`, so it is first seen to tell types apart. -/

#guard !(Ty.tuple [.nat] == Ty.tuple [.bool])
#guard !(Ty.tuple [.nat] == Ty.tuple [.nat, .nat])
#guard !(Ty.tuple [.nat] == Ty.variant [.nat])
#guard !(Ty.sequence .bool (.literal 1) == Ty.sequence .bool (.literal 2))
#guard !(Ty.parameter 0 [.literal 1] == Ty.parameter 0 [.literal 2])
#guard !(Ty.tuple [.tuple [.variant [.nat]]] == Ty.tuple [.tuple [.variant [.bool]]])
#guard !(GroundTy.tuple [.nat] == GroundTy.tuple [.bool])
#guard !(GroundTy.variant [.nat, .bool] == GroundTy.variant [.nat])
#guard !(GroundTy.sequence (.bounded 3) 2 == GroundTy.sequence (.bounded 4) 2)
#guard !(NatExpr.add (.literal 1) (.literal 2) == NatExpr.add (.literal 1) (.literal 3))

/-! ## Reading -/

/-- `depth` sequences around a Boolean. -/
meta def nested : Nat → Ty
  | 0 => .bool
  | depth + 1 => .sequence (nested depth) (.literal 1)

-- Each of these types is read back from its canonical bytes.
#guard [Ty.bool, .nat, .bytes, .bounded (.sub (.parameter 3) (.index 0)), .primitive ⟨"field"⟩,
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
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 9]⟩) (.unknownTag "type" 9)
#guard refuses (Bytes.decode NatExpr.read ⟨#[Bytes.version.toUInt8, 8]⟩)
  (.unknownTag "static expression" 8)
-- A tuple of two with one item, and a sequence without its length, end too early.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 6, 2, 0]⟩) .truncated
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 5, 0]⟩) .truncated
-- Bytes after a type are refused.
#guard refuses (Bytes.decode Ty.read ⟨#[Bytes.version.toUInt8, 0, 0]⟩) (.trailing 1)

/-! ## Evaluation -/

#guard round.eval [8] [] [2] == .tuple [.sequence (.bounded 8) 2, .bool]
#guard round.eval [8] [] [0] == .tuple [.sequence (.bounded 8) 8, .bool]

-- Evaluation is total: a subtraction stops at zero, a division by zero is zero, a position out
-- of range is zero, and a family that is not there is the empty tuple.
#guard (NatExpr.sub (.literal 2) (.literal 5)).eval [] [] == 0
#guard (NatExpr.div (.literal 7) (.literal 0)).eval [] [] == 0
#guard (NatExpr.add (.parameter 4) (.index 4)).eval [1] [1] == 0
#guard (Ty.parameter 0 []).eval [] [] [] == .tuple []

-- A family is a type with its arguments as the innermost public naturals, the first argument
-- outermost; it sees the natural parameters and the public naturals where it is written.
#guard (Ty.parameter 0 [.literal 3, .literal 5]).eval [] [Ty.family [] [] []
    (.sequence (.bounded (.index 0)) (.index 1))] [] == .sequence (.bounded 5) 3
#guard (Ty.parameter 0 [.add (.parameter 0) (.index 0)]).eval [10] [Ty.family [4] [] [9]
    (.sequence (.bounded (.parameter 0)) (.add (.index 0) (.index 1)))] [2] ==
  .sequence (.bounded 4) 21

/-! At symbolic parameters the kernel evaluates a written type to its ground type. -/

example (n i : Nat) :
    (Ty.tuple [.sequence (.bounded (.parameter 0))
        (.div (.parameter 0) (.pow (.literal 2) (.index 0))), .bool]).eval [n] [] [i] =
      .tuple [.sequence (.bounded n) (n / 2 ^ i), .bool] :=
  rfl

example (family : List Nat → GroundTy) (n i : Nat) :
    (Ty.parameter 0 [.sub (.parameter 0) (.index 0)]).eval [n] [family] [i] = family [n - i] :=
  rfl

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
#guard !(Ty.sequence (.bounded (.index 1)) (.literal 2)).wellScoped 0 [] 1

end QuodTests.Datum.Ty
