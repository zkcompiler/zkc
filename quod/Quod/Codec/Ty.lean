module

public import Quod.Datum.Ty
public import Quod.Codec.Key

/-!
# The canonical bytes of a static expression and of a written type

The identity of a definition rests on these bytes. They are apart from the types: what
evaluates a written type, as a statement does, reads no bytes.
-/

namespace Quod.Datum

public section

/-! ## Canonical bytes

A constructor is written as its tag, then its fields in order. The tags are fixed: a
constructor that is added takes a new tag, and no tag is given a second meaning. -/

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

mutual

/-- A written type after `out`. -/
def Ty.write (out : ByteArray) : Ty → ByteArray
  | .bool => Bytes.writeNat out 0
  | .nat => Bytes.writeNat out 1
  | .bounded bound => bound.write (Bytes.writeNat out 2)
  | .bytes => Bytes.writeNat out 3
  | .primitive key => key.write (Bytes.writeNat out 4)
  | .sequence item length => length.write (item.write (Bytes.writeNat out 5))
  | .tuple items => Ty.writeAll (Bytes.writeNat (Bytes.writeNat out 6) items.length) items
  | .variant cases => Ty.writeAll (Bytes.writeNat (Bytes.writeNat out 7) cases.length) cases
  | .parameter position arguments =>
    Bytes.writeList NatExpr.write (Bytes.writeNat (Bytes.writeNat out 8) position) arguments
  | .handle kind sizes types =>
    Ty.writeAll
      (Bytes.writeNat (Bytes.writeList NatExpr.write (kind.write (Bytes.writeNat out 9)) sizes)
        types.length)
      types
termination_by structural type => type

/-- The types of a list after `out`, one after another, without their count. -/
def Ty.writeAll (out : ByteArray) : List Ty → ByteArray
  | [] => out
  | type :: rest => Ty.writeAll (type.write out) rest
termination_by structural types => types

end

/-- A written type that is nested at most `depth` deep. -/
private def Ty.readWithin : (depth : Nat) → Bytes.Reader Ty
  | 0 => throw .truncated
  | depth + 1 => do
    match ← Bytes.readNat with
    | 0 => return .bool
    | 1 => return .nat
    | 2 => .bounded <$> NatExpr.read
    | 3 => return .bytes
    | 4 => .primitive <$> Key.read
    | 5 => do
      let item ← Ty.readWithin depth
      return .sequence item (← NatExpr.read)
    | 6 => .tuple <$> Bytes.readList (Ty.readWithin depth)
    | 7 => .variant <$> Bytes.readList (Ty.readWithin depth)
    | 8 => do
      let position ← Bytes.readNat
      return .parameter position (← Bytes.readList NatExpr.read)
    | 9 => do
      let kind ← Key.read
      let sizes ← Bytes.readList NatExpr.read
      return .handle kind sizes (← Bytes.readList (Ty.readWithin depth))
    | tag => throw (.unknownTag "type" tag)

/-- A written type. A type is nested less deep than it has bytes. -/
def Ty.read : Bytes.Reader Ty := do
  Ty.readWithin (← ReaderT.read).size

end

end Quod.Datum
