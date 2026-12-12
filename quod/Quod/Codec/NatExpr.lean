module

public import Quod.Datum.NatExpr
public import Quod.Bytes.Frame

/-!
# The canonical bytes of a natural that code computes

A constructor is written as its tag, then its fields in order. The tags are fixed: a
constructor that is added takes a new tag, and no tag is given a second meaning.
-/

namespace Quod.Datum

public section

/-- A static expression after `out`. -/
def NatExpr.write (out : ByteArray) : NatExpr → ByteArray
  | .literal value => Bytes.writeNat (Bytes.writeNat out 0) value
  | .parameter position => Bytes.writeNat (Bytes.writeNat out 1) position
  | .index depth => Bytes.writeNat (Bytes.writeNat out 2) depth
  | .add left right => right.write (left.write (Bytes.writeNat out 3))
  | .sub left right => right.write (left.write (Bytes.writeNat out 4))
  | .mul left right => right.write (left.write (Bytes.writeNat out 5))
  | .div left right => right.write (left.write (Bytes.writeNat out 6))
  | .pow base exponent => exponent.write (base.write (Bytes.writeNat out 7))

/-- A static expression that is nested at most `depth` deep. -/
private def NatExpr.readWithin : (depth : Nat) → Bytes.Reader NatExpr
  | 0 => throw .truncated
  | depth + 1 => do
    let both (make : NatExpr → NatExpr → NatExpr) : Bytes.Reader NatExpr := do
      let left ← NatExpr.readWithin depth
      return make left (← NatExpr.readWithin depth)
    match ← Bytes.readNat with
    | 0 => .literal <$> Bytes.readNat
    | 1 => .parameter <$> Bytes.readNat
    | 2 => .index <$> Bytes.readNat
    | 3 => both .add
    | 4 => both .sub
    | 5 => both .mul
    | 6 => both .div
    | 7 => both .pow
    | tag => throw (.unknownTag "static expression" tag)

/-- A static expression. An expression is nested less deep than it has bytes. -/
def NatExpr.read : Bytes.Reader NatExpr := do
  NatExpr.readWithin (← ReaderT.read).size

end

end Quod.Datum
