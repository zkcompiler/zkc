module

public import QuodLibrary.Arithmetic.Spec

/-!
# A field presented: its ranks and its formats

A deployment over a field needs two things of the field beyond its operations: how many elements
there are and which one is at each natural below that number, from which a coin of the field is
reduced from bytes, and how an element is written as bytes. Both come from one object
(`Presented`): the elements ranked, and the number of bytes of an element, which are enough for
every rank. So the two cannot disagree about which element a natural is.

An element is written as its rank, in that many bytes, the low byte first (`Presented.write`). A
read takes that many bytes and refuses a natural that is no rank, one at or above the number of
elements, so an element has one sequence of bytes (`Presented.read`). The format is the same at
every profile. The number of bytes of an element is not the number of bytes of a slot that a coin
is reduced from, which is asked to reduce to the number of elements (`Demonstrandum.reduces`).

The unit's carriers hold the field at one key and the type of one value at every other. Another
key is not ranked, and its value is written as no bytes (`ranks`, `formats`).

SKELETON: real. That the formats read back what they write and accept nothing else is in
`QuodLibrary.Arithmetic.Format`. The integers modulo a number are presented in
`QuodLibrary.Arithmetic.Spec.Residues`.
-/

namespace QuodLibrary.Arithmetic

open Demonstrandum Quod.Datum

@[expose] public section

/-- **A type presented for a deployment**: its values ranked, and a number of bytes in which every
rank can be written. -/
structure Presented (F : Type) where
  ranked : Ranked F
  /-- The number of bytes of a value. -/
  width : Nat
  fits : ranked.size ≤ 256 ^ width

/-- The low bytes of a natural, a number of them, the low byte first. -/
def naturalBytes : (width : Nat) → Nat → List UInt8
  | 0, _ => []
  | width + 1, value => (value % 256).toUInt8 :: naturalBytes width (value / 256)

namespace Presented

variable {F : Type} (presented : Presented F)

/-- The bytes of a value: its rank in the number of bytes of a value, the low byte first. -/
def write (value : F) : List UInt8 :=
  naturalBytes presented.width (presented.ranked.rank value).val

/-- A value from the front of bytes, with the bytes after it: the value whose rank the first bytes
are, the low byte first. Nothing where the bytes are fewer than those of a value, and nothing
where the natural is at or above the number of values. -/
def read (bytes : List UInt8) : Option (F × List UInt8) :=
  if presented.width ≤ bytes.length then
    if below : bytesNatural (bytes.take presented.width) < presented.ranked.size then
      some (presented.ranked.value ⟨_, below⟩, bytes.drop presented.width)
    else none
  else none

end Presented

variable (F : Type) (presented : Presented F)

/-- The carrier of the unit at the field's key is the field. -/
theorem carrier_field {key : Key} (field : key = key% "field") : F = carrier F key := by
  simp [carrier, field]

/-- The carrier of the unit at another key is the type of one value. -/
theorem carrier_other {key : Key} (other : key ≠ key% "field") : Unit = carrier F key := by
  simp [carrier, other]

/-- The ranks of the unit's carriers: the field's, and of no other key. -/
def ranks : Ranks (carrier F) := fun key =>
  if field : key = key% "field" then
    some (cast (congrArg Ranked (carrier_field F field)) presented.ranked)
  else none

/-- The formats of the unit's carriers, the same at every profile: a field element in its number of
bytes, and the one value of another key in none. -/
def formats : Formats (carrier F) where
  write _ key value :=
    if field : key = key% "field" then
      ⟨(presented.write (cast (carrier_field F field).symm value)).toArray⟩
    else .empty
  read _ key bytes :=
    if field : key = key% "field" then
      (presented.read bytes.data.toList).map fun (value, rest) =>
        (cast (carrier_field F field) value, ⟨rest.toArray⟩)
    else some (cast (carrier_other F field) (), bytes)

end

end QuodLibrary.Arithmetic
