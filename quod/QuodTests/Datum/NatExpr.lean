module

meta import Quod.Codec.NatExpr
import QuodTests.Support.Expect

/-!
# Tests of naturals that code computes

The bytes of each constructor are fixed here, because the identity of a definition rests on
them. Both evaluations are run.
-/

namespace QuodTests.Datum.NatExpr

open Quod.Datum QuodTests

/-! ## The bytes of each constructor -/

#guard (NatExpr.write .empty (.literal 300)).data == #[0, 172, 2]
#guard (NatExpr.write .empty (.parameter 2)).data == #[1, 2]
#guard (NatExpr.write .empty (.index 1)).data == #[2, 1]
#guard (NatExpr.write .empty (.add (.literal 1) (.literal 2))).data == #[3, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.sub (.literal 1) (.literal 2))).data == #[4, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.mul (.literal 1) (.literal 2))).data == #[5, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.div (.literal 1) (.literal 2))).data == #[6, 0, 1, 0, 2]
#guard (NatExpr.write .empty (.pow (.literal 1) (.literal 2))).data == #[7, 0, 1, 0, 2]

/-! ## Equality and reading -/

#guard !(NatExpr.add (.literal 1) (.literal 2) == NatExpr.add (.literal 1) (.literal 3))

-- Each of these is read back from its canonical bytes.
#guard [NatExpr.literal 300, .parameter 2, .index 1,
    .div (.parameter 0) (.pow (.literal 2) (.index 0)),
    .sub (.mul (.literal 2) (.parameter 1)) (.add (.index 0) (.literal 1))].all fun value =>
  gives (Bytes.decode NatExpr.read (Bytes.encode NatExpr.write value)) value

-- A tag that names no constructor is refused, with the kind of value that was read; an
-- expression without its second part ends too early.
#guard refuses (Bytes.decode NatExpr.read ⟨#[Bytes.version.toUInt8, 8]⟩)
  (.unknownTag "static expression" 8)
#guard refuses (Bytes.decode NatExpr.read ⟨#[Bytes.version.toUInt8, 3, 0, 1]⟩) .truncated

/-! ## Evaluation

Total evaluation stops a subtraction at zero, gives zero for a division by zero and for a
position out of range. Strict evaluation gives the value of total evaluation where no default
is taken, and none where one would be, also inside a larger expression. -/

#guard (NatExpr.sub (.parameter 0) (.literal 5)).eval [3] [] == 0
#guard (NatExpr.div (.parameter 0) (.literal 0)).eval [3] [] == 0
#guard (NatExpr.parameter 4).eval [3] [] == 0
#guard (NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0))).eval? [16] [2] == some 4
#guard (NatExpr.sub (.literal 3) (.literal 5)).eval [] [] == 0
#guard (NatExpr.sub (.literal 3) (.literal 5)).eval? [] [] == none
#guard (NatExpr.sub (.literal 5) (.literal 5)).eval? [] [] == some 0
#guard (NatExpr.div (.literal 3) (.literal 0)).eval [] [] == 0
#guard (NatExpr.div (.literal 3) (.literal 0)).eval? [] [] == none
#guard (NatExpr.parameter 1).eval? [7] [] == none
#guard (NatExpr.index 0).eval? [7] [] == none
#guard (NatExpr.mul (.literal 2) (.add (.literal 1) (.sub (.literal 2) (.literal 3)))).eval? [] []
  == none

/-! ## Scope -/

#guard (NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0))).wellScoped 1 1
#guard !(NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0))).wellScoped 1 0
#guard !(NatExpr.sub (.parameter 1) (.literal 1)).wellScoped 1 0

end QuodTests.Datum.NatExpr
