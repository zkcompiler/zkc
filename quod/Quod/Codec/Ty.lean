module

public import Quod.Datum.Ty
public import Quod.Codec.Key

/-!
# The canonical bytes of a size and of a written type

The identity of a definition rests on these bytes. They are apart from the types: what
evaluates a written type, as a statement does, reads no bytes.
-/

namespace Quod.Datum

public section

/-! ## Canonical bytes

A constructor is written as its tag, then its fields in order. The tags are fixed: a
constructor that is added takes a new tag, and no tag is given a second meaning. -/

/-! ### A size

A size is written as it is: the number of its terms and each term; a term as its coefficient,
the number of its atoms and each atom, and its exponent; an atom as its tag and its fields.
A size that is not in normal form has bytes too, and is read back from them: that a size is
in normal form is a rule of the check of what holds it. -/

mutual

/-- A size after `out`. -/
def Size.write (out : ByteArray) : Size → ByteArray
  | .mk terms => Term.writeAll (Bytes.writeNat out terms.length) terms
termination_by structural size => size

/-- The terms of a list after `out`, one after another, without their count. -/
def Term.writeAll (out : ByteArray) : List Term → ByteArray
  | [] => out
  | term :: rest => Term.writeAll (term.write out) rest
termination_by structural terms => terms

/-- A term after `out`. -/
def Term.write (out : ByteArray) : Term → ByteArray
  | .mk coefficient atoms exponent =>
    exponent.write (Atom.writeAll (Bytes.writeNat (Bytes.writeNat out coefficient) atoms.length) atoms)
termination_by structural term => term

/-- The atoms of a list after `out`, one after another, without their count. -/
def Atom.writeAll (out : ByteArray) : List Atom → ByteArray
  | [] => out
  | atom :: rest => Atom.writeAll (atom.write out) rest
termination_by structural atoms => atoms

/-- An atom after `out`. -/
def Atom.write (out : ByteArray) : Atom → ByteArray
  | .parameter position => Bytes.writeNat (Bytes.writeNat out 0) position
  | .index depth => Bytes.writeNat (Bytes.writeNat out 1) depth
  | .select values position =>
    position.write (Bytes.writeList Bytes.writeNat (Bytes.writeNat out 2) values)
  | .sum body count => count.write (body.write (Bytes.writeNat out 3))
termination_by structural atom => atom

end

/-- A size that is nested at most `depth` deep. -/
private def Size.readWithin : (depth : Nat) → Bytes.Reader Size
  | 0 => throw .truncated
  | depth + 1 => do
    let atom : Bytes.Reader Atom := do
      match ← Bytes.readNat with
      | 0 => .parameter <$> Bytes.readNat
      | 1 => .index <$> Bytes.readNat
      | 2 => do
        let values ← Bytes.readList Bytes.readNat
        return .select values (← Size.readWithin depth)
      | 3 => do
        let body ← Size.readWithin depth
        return .sum body (← Size.readWithin depth)
      | tag => throw (.unknownTag "atom of a size" tag)
    let term : Bytes.Reader Term := do
      let coefficient ← Bytes.readNat
      let atoms ← Bytes.readList atom
      return .mk coefficient atoms (← Size.readWithin depth)
    .mk <$> Bytes.readList term

/-- A size. A size is nested less deep than it has bytes. -/
def Size.read : Bytes.Reader Size := do
  Size.readWithin (← ReaderT.read).size

/-! ### A written type -/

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
    Bytes.writeList Size.write (Bytes.writeNat (Bytes.writeNat out 8) position) arguments
  | .handle kind sizes types =>
    Ty.writeAll
      (Bytes.writeNat (Bytes.writeList Size.write (kind.write (Bytes.writeNat out 9)) sizes)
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
    | 2 => .bounded <$> Size.read
    | 3 => return .bytes
    | 4 => .primitive <$> Key.read
    | 5 => do
      let item ← Ty.readWithin depth
      return .sequence item (← Size.read)
    | 6 => .tuple <$> Bytes.readList (Ty.readWithin depth)
    | 7 => .variant <$> Bytes.readList (Ty.readWithin depth)
    | 8 => do
      let position ← Bytes.readNat
      return .parameter position (← Bytes.readList Size.read)
    | 9 => do
      let kind ← Key.read
      let sizes ← Bytes.readList Size.read
      return .handle kind sizes (← Bytes.readList (Ty.readWithin depth))
    | tag => throw (.unknownTag "type" tag)

/-- A written type. A type is nested less deep than it has bytes. -/
def Ty.read : Bytes.Reader Ty := do
  Ty.readWithin (← ReaderT.read).size

end

end Quod.Datum
