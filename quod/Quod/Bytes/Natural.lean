module

/-!
# The bytes of a natural

A natural is written in base 128, the low digit first, every digit but the last with its high
bit set. This module is the one place that says so: the frame of canonical bytes writes a
natural as these digits, and so do the formats of values that a statement reads.

The functions are structural recursions on lists, which the kernel evaluates and a proof
unfolds, and their bodies are exposed. A module that needs the bytes of a natural and nothing
else of the canonical bytes imports this module alone.

The frame reads a natural from an array at a position by `readNatural` on the digits there,
and adds the reason where it refuses (`Quod.Bytes.Frame`). The laws of the two functions,
that each undoes the other, are in `Quod.Bytes.Natural.Laws`.
-/

namespace Quod.Datum.Bytes

@[expose] public section

/-- The digits of a natural, base 128, the low digit first, every digit but the last with its
high bit set; `fuel` bounds the digits, and a natural below it has all of its digits. At a
fuel that the natural is not below, the digits stop early and are the bytes of no natural:
`writeNatural` is the writer, and this is its recursion. -/
def writeNaturalWithin : (fuel : Nat) → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
    if value < 128 then [value.toUInt8]
    else (value % 128 + 128).toUInt8 :: writeNaturalWithin fuel (value / 128)

/-- The bytes of a natural: base 128, the low digit first, every digit but the last with its
high bit set. -/
def writeNatural (value : Nat) : List UInt8 :=
  writeNaturalWithin (value + 1) value

/-- A natural from the front of bytes. A digit with its high bit set is followed by the rest
of the natural, which is not zero: a last digit of zero after other digits is a longer form of
a smaller natural, and is refused. -/
def readNatural : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | byte :: rest =>
    if byte.toNat < 128 then some (byte.toNat, rest)
    else
      match readNatural rest with
      | some (high, after) =>
        if high = 0 then none else some (byte.toNat - 128 + 128 * high, after)
      | none => none

end

end Quod.Datum.Bytes
