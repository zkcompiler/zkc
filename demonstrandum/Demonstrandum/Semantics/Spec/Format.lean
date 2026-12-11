module

public import Demonstrandum.Semantics.Spec.Value

/-!
# The formats of values, and a coin from bytes

The core functions of the formats and of a coin from bytes mean the same in every model. An
interpretation gives the formats of its primitive types (`Formats`); the format of every
other ground type is made from them here, by recursion on the type:

* a Boolean is one byte, 0 or 1;
* a natural is written as the datum writes one: base 128, the low digit first, every digit
  but the last with its high bit set;
* a natural below a bound is written as a natural;
* bytes are their length as a natural, then the bytes;
* a value of a primitive type is the interpretation's format of it at the profile;
* a sequence is its items in order, with no length before them, since the length is in the
  type; a tuple is its items in order;
* a value of a variant is the position of its case as a natural, then its payload;
* a handle has no format: it is written as nothing, and nothing is read as one.

A read takes a value from the front of the bytes and gives the bytes after it, or nothing
where no prefix of the bytes is the format of a value. It refuses a Boolean byte other than 0
and 1, a natural that is not written in its shortest form, a natural that is not below its
bound, a position that is no case, and bytes that end inside a value. A read stops at nothing
and never fails otherwise: it is a function of the bytes.

A coin of a coin type is read from the front of the bytes, which is what a transcript line
does with the output of a hash: a Boolean is the lowest bit of a byte; a natural below a
positive bound is as many bytes as the bits of the largest value need, the low byte first,
kept to those bits, and is no coin where it is not below the bound (a rejection, not a
reduction modulo the bound); a coin of a declared coin type is the
interpretation's; a sequence or a tuple of coin types is its items in order, each from the
bytes after the one before. Every other type has no coin.

The bytes are a list here, and an array of bytes only where a value is one and at the
formats of the primitive types: the functions are structural recursions, which the kernel
evaluates and a proof unfolds. The datum's own writer of a natural does not expose its body
outside its package, so the writer of a natural is written again here, with the same
layout; a test compares the two.

SKELETON: real. The law that a read of what was written gives the value and the bytes after
it is in `Demonstrandum.Semantics.Format`. Owed: that a read refuses every prefix that the
writer does not produce (a read that gives a value has read the bytes of that value), and
that a coin of a bound read from uniform bytes is uniform where it is a coin; neither is
stated yet. Owed too: one writer of a natural. The equality of the writer here and the
datum's is tested over ranges and not proved; the datum will expose its writer, and this one
will be it or be proved equal to it.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- How the values of the primitive types are bytes. A deployment chooses a profile, and the
core functions of formats and of coins are these at the primitive types: the bytes of a
value at a profile; the value that a prefix of bytes is the format of, with the bytes after
it; and the coin of a primitive coin type that the front of bytes gives, with the bytes after
it. A read or a coin may give nothing, which is the first case of the core function. -/
structure Formats (carrier : Carriers) where
  write : (profile : Nat) → (key : Key) → carrier key → ByteArray
  read : (profile : Nat) → (key : Key) → ByteArray → Option (carrier key × ByteArray)
  coin : (key : Key) → ByteArray → Option (carrier key × ByteArray)

/-- The formats at a profile read back what they write: the read at a key of the bytes of a
value, followed by any bytes, is the value and those bytes. So two values of a primitive type
are not written as the same bytes, and a value is written as no prefix of another's bytes. -/
def Formats.readsBack {carrier : Carriers} (formats : Formats carrier) (profile : Nat) : Prop :=
  ∀ (key : Key) (value : carrier key) (rest : ByteArray),
    formats.read profile key (formats.write profile key value ++ rest) = some (value, rest)

/-- A read from the front of bytes: the value and the bytes after it, or nothing. -/
abbrev Reading := StateT (List UInt8) Option

/-! ## Naturals -/

/-- The digits of a natural, base 128, the low digit first, every digit but the last with its
high bit set; `fuel` bounds the digits, and a natural below it has all of its digits. -/
def writeNaturalWithin : (fuel : Nat) → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
    if value < 128 then [value.toUInt8]
    else (value % 128 + 128).toUInt8 :: writeNaturalWithin fuel (value / 128)

/-- A natural as the datum writes one: base 128, the low digit first, every digit but the
last with its high bit set. -/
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

/-! ## The format of a value -/

variable {carrier : Carriers}

mutual

/-- The bytes of a value of a ground type, with the formats of the primitive types at a
profile. -/
def writeValue (formats : Formats carrier) (profile : Nat) :
    (type : GroundTy) → El carrier type → List UInt8
  | .bool, value => [bif (value : Bool) then 1 else 0]
  | .nat, value => writeNatural value
  | .bounded _, value => writeNatural value.val
  | .bytes, value => writeNatural value.size ++ value.data.toList
  | .primitive key, value => (formats.write profile key value).data.toList
  | .sequence _ item, value =>
    (List.ofFn fun position => writeValue formats profile (item position) (value position)).flatten
  | .tuple items, value => writeAll formats profile items value
  | .variant cases, value =>
    writeNatural (writeAny formats profile cases value).1 ++ (writeAny formats profile cases value).2
  | .handle _ _ _, _ => []
termination_by structural type => type

/-- The bytes of the values of a tuple, in order. -/
def writeAll (formats : Formats carrier) (profile : Nat) :
    (types : List GroundTy) → ElAll carrier types → List UInt8
  | [], _ => []
  | type :: rest, (first, others) =>
    writeValue formats profile type first ++ writeAll formats profile rest others
termination_by structural types => types

/-- The position of the case of a value of a variant, and the bytes of its payload. -/
def writeAny (formats : Formats carrier) (profile : Nat) :
    (types : List GroundTy) → ElAny carrier types → Nat × List UInt8
  | [], value => nomatch value
  | type :: _, .inl value => (0, writeValue formats profile type value)
  | _ :: rest, .inr value =>
    ((writeAny formats profile rest value).1 + 1, (writeAny formats profile rest value).2)
termination_by structural types => types

end

mutual

/-- A value of a ground type from the front of bytes, with the formats of the primitive types
at a profile: the value and the bytes after it, or nothing where no prefix of the bytes is
the format of a value. -/
def readValue (formats : Formats carrier) (profile : Nat) :
    (type : GroundTy) → Reading (El carrier type)
  | .bool, bytes =>
    match bytes with
    | 0 :: rest => some (false, rest)
    | 1 :: rest => some (true, rest)
    | _ => none
  | .nat, bytes => readNatural bytes
  | .bounded bound, bytes =>
    match readNatural bytes with
    | some (value, rest) => if below : value < bound then some (⟨value, below⟩, rest) else none
    | none => none
  | .bytes, bytes =>
    match readNatural bytes with
    | some (length, rest) =>
      if length ≤ rest.length then some (⟨(rest.take length).toArray⟩, rest.drop length)
      else none
    | none => none
  | .primitive key, bytes =>
    (formats.read profile key ⟨bytes.toArray⟩).map fun (value, rest) => (value, rest.data.toList)
  | .sequence length item, bytes =>
    collect (m := Reading) length (fun position => readValue formats profile (item position)) bytes
  | .tuple items, bytes => readAll formats profile items bytes
  | .variant cases, bytes =>
    match readNatural bytes with
    | some (position, rest) => readAny formats profile cases position rest
    | none => none
  | .handle _ _ _, _ => none
termination_by structural type => type

/-- The values of a tuple from the front of bytes, in order, each from the bytes after the one
before. -/
def readAll (formats : Formats carrier) (profile : Nat) :
    (types : List GroundTy) → Reading (ElAll carrier types)
  | [], bytes => some ((), bytes)
  | type :: rest, bytes =>
    match readValue formats profile type bytes with
    | some (first, after) =>
      match readAll formats profile rest after with
      | some (others, left) => some ((first, others), left)
      | none => none
    | none => none
termination_by structural types => types

/-- A value of a variant at the case of a position, from the front of bytes: nothing where
the position is no case. -/
def readAny (formats : Formats carrier) (profile : Nat) :
    (types : List GroundTy) → Nat → Reading (ElAny carrier types)
  | [], _, _ => none
  | type :: _, 0, bytes =>
    (readValue formats profile type bytes).map fun (value, rest) => (.inl value, rest)
  | _ :: rest, position + 1, bytes =>
    (readAny formats profile rest position bytes).map fun (value, after) => (.inr value, after)
termination_by structural types => types

end

/-! ## A coin from bytes -/

/-- The number of bits of a natural: none for zero. -/
def bitLength (value : Nat) : Nat :=
  if value = 0 then 0 else value.log2 + 1

/-- A natural of `count` bytes from the front of bytes, the low byte first: nothing where
there are fewer. -/
def readLittleEndian : (count : Nat) → List UInt8 → Option (Nat × List UInt8)
  | 0, bytes => some (0, bytes)
  | _ + 1, [] => none
  | count + 1, byte :: rest =>
    (readLittleEndian count rest).map fun (high, after) => (byte.toNat + 256 * high, after)

/-- A natural below a bound from the front of bytes: as many bytes as the bits of the largest
value below the bound need, the low byte first, kept to those bits. Nothing where the bytes
are too few or the value is not below the bound: a value that is not below it is rejected,
not reduced. At the bound zero no value is below it. -/
def readBelow (bound : Nat) (bytes : List UInt8) : Option (Fin bound × List UInt8) :=
  let bits := bitLength (bound - 1)
  match readLittleEndian ((bits + 7) / 8) bytes with
  | some (value, rest) =>
    if below : value % 2 ^ bits < bound then some (⟨value % 2 ^ bits, below⟩, rest) else none
  | none => none

mutual

/-- A coin of a coin type from the front of bytes, given which primitive types are coin
types: the coin and the bytes after it, or nothing where the bytes are too few or give no
value, or the type is no coin type. -/
def readCoin (formats : Formats carrier) (coin : Key → Bool) :
    (type : GroundTy) → Reading (El carrier type)
  | .bool, bytes =>
    match bytes with
    | byte :: rest => some (byte.toNat % 2 == 1, rest)
    | [] => none
  | .bounded bound, bytes => readBelow bound bytes
  | .primitive key, bytes =>
    if coin key then
      (formats.coin key ⟨bytes.toArray⟩).map fun (value, rest) => (value, rest.data.toList)
    else none
  | .sequence length item, bytes =>
    collect (m := Reading) length (fun position => readCoin formats coin (item position)) bytes
  | .tuple items, bytes => readCoinAll formats coin items bytes
  | .nat, _ | .bytes, _ | .variant _, _ | .handle _ _ _, _ => none
termination_by structural type => type

/-- The coins of a tuple of coin types from the front of bytes, in order, each from the bytes
after the one before. -/
def readCoinAll (formats : Formats carrier) (coin : Key → Bool) :
    (types : List GroundTy) → Reading (ElAll carrier types)
  | [], bytes => some ((), bytes)
  | type :: rest, bytes =>
    match readCoin formats coin type bytes with
    | some (first, after) =>
      match readCoinAll formats coin rest after with
      | some (others, left) => some ((first, others), left)
      | none => none
    | none => none
termination_by structural types => types

end

end

end Demonstrandum
