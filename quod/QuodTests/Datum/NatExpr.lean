module

meta import Quod.Codec.NatExpr
meta import Quod.Datum.Check.Total
import QuodTests.Support.Expect

/-!
# Tests of naturals that code computes

The bytes of each constructor are fixed here, because the identity of a definition rests on
them. Both evaluations are run, and the check of totality.
-/

namespace QuodTests.Datum.NatExpr

open Quod.Datum QuodTests

/-! ## The bytes of each constructor -/

#guard NatExpr.write (.literal 300) == [0, 172, 2]
#guard NatExpr.write (.parameter 2) == [1, 2]
#guard NatExpr.write (.index 1) == [2, 1]
#guard NatExpr.write (.add (.literal 1) (.literal 2)) == [3, 0, 1, 0, 2]
#guard NatExpr.write (.sub (.literal 1) (.literal 2)) == [4, 0, 1, 0, 2]
#guard NatExpr.write (.mul (.literal 1) (.literal 2)) == [5, 0, 1, 0, 2]
#guard NatExpr.write (.div (.literal 1) (.literal 2)) == [6, 0, 1, 0, 2]
#guard NatExpr.write (.pow (.literal 1) (.literal 2)) == [7, 0, 1, 0, 2]
#guard NatExpr.write (.bitLength (.literal 5)) == [8, 0, 5]

/-! ## Equality and reading -/

#guard !(NatExpr.add (.literal 1) (.literal 2) == NatExpr.add (.literal 1) (.literal 3))

-- Each of these is read back from its canonical bytes.
#guard [NatExpr.literal 300, .parameter 2, .index 1,
    .div (.parameter 0) (.pow (.literal 2) (.index 0)),
    .sub (.mul (.literal 2) (.parameter 1)) (.add (.index 0) (.literal 1)),
    .bitLength (.parameter 0), .pow (.literal 2) (.bitLength (.sub (.parameter 1) (.literal 1)))
    ].all fun value =>
  gives (Bytes.readWhole NatExpr.read value.write) value

-- A tag that names no constructor is refused, with the kind of value that was read; an
-- expression without its second part ends too early, and so does a bit length of nothing.
#guard refuses (Bytes.readWhole NatExpr.read [9]) (.unknownTag "static expression" 9)
#guard refuses (Bytes.readWhole NatExpr.read [3, 0, 1]) .truncated
#guard refuses (Bytes.readWhole NatExpr.read [8]) .truncated
-- Bit lengths nested over no natural end too early as well.
#guard refuses (Bytes.readWhole NatExpr.read [8, 8, 8]) .truncated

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

-- The number of bits of a natural: zero at zero, one at one, and two to it is above the natural.
#guard [0, 1, 2, 3, 4, 255, 256, 257].map (fun value => (NatExpr.bitLength (.literal value)).eval [] [])
  == [0, 1, 2, 2, 3, 8, 9, 9]
#guard (NatExpr.bitLength (.parameter 0)).eval? [1000] [] == some 10
#guard (NatExpr.pow (.literal 2) (.bitLength (.parameter 0))).eval? [255] [] == some 256
-- The bit length of a natural with no strict value has none; at a position out of range the
-- total evaluation reads zero, whose bit length is zero.
#guard (NatExpr.bitLength (.sub (.literal 1) (.literal 2))).eval? [] [] == none
#guard (NatExpr.bitLength (.parameter 3)).eval? [7] [] == none
#guard (NatExpr.bitLength (.parameter 3)).eval [7] [] == 0

/-! ## Scope -/

#guard (NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0))).wellScoped 1 1
#guard !(NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0))).wellScoped 1 0
#guard !(NatExpr.sub (.parameter 1) (.literal 1)).wellScoped 1 0
#guard (NatExpr.bitLength (.parameter 0)).wellScoped 1 0
#guard !(NatExpr.bitLength (.index 0)).wellScoped 1 0

/-! ## Totality

The bit length has a strict value wherever its natural has one, so the check that code cannot
stop admits it over a total natural and refuses it over a subtraction. -/

#guard (NatExpr.bitLength (.parameter 0)).total
#guard (NatExpr.pow (.literal 2) (.bitLength (.parameter 0))).total
#guard !(NatExpr.bitLength (.sub (.parameter 0) (.literal 1))).total

end QuodTests.Datum.NatExpr
