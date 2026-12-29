module

public import Demonstrandum.Semantics.Spec.Value
public import Quod.Bytes.Natural
public import Quod.Datum.NatExpr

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

A coin is reduced from bytes, which is what a transcript line does with a slot of the output of
a hash: all of the bytes are one natural, the low byte first, and the coin is the value of the
type at the residue of that natural modulo the number of the type's values (`reducedCoin`). So a
type has a coin from bytes where its values are ranked (`Ranked`): a Boolean, which is whether
the natural is odd; a natural below a positive bound, which is the residue; and a primitive type
whose values the interpretation ranks (`Ranks`). The bytes give a coin only where the size of
the type divides the number of their values, so that the residues are equally many, or is at most
the number of values of half of their bits, so that a residue has at most its share and that
share of a value of those bits more (`reduces`). No other type has a coin: a primitive type that
the interpretation does not rank, a sequence and a tuple are not drawn from bytes here.

The bytes are a list here, also at the formats of the primitive types, and an array of bytes
only where a value is one: the functions are structural recursions, which the kernel evaluates
and a proof unfolds. A read that gives a value looks at no byte after those of the value. So the
time that a sequence of items of a bounded length takes to read grows as its bytes do, where the
formats of the primitive types do as much. A natural is written and read by the one writer and
reader of a natural (`Quod.Bytes.Natural`), which the canonical bytes of the datum use too. They
take a step on the whole of a natural for each digit of it, so the time of one natural grows as the
square of its digits, also where it is the length of bytes or the position of a case.

SKELETON: real. The laws that a read of what was written gives the value and the bytes after
it, and that a read which gives a value has read the bytes of that value and no other, are in
`Demonstrandum.Semantics.Format`. The bias of a coin reduced from uniform bytes is in
`Demonstrandum.Bridge.Line.Transport`.
-/

namespace Demonstrandum

open Quod.Datum
open Quod.Datum.Bytes (writeNaturalWithin writeNatural readNatural)

@[expose] public section

/-- How the values of the primitive types are bytes. A deployment chooses a profile, and the
core functions of formats and of coins are these at the primitive types: the bytes of a
value at a profile, and the value that a prefix of bytes is the format of, with the bytes after
it. A read may give nothing, which is the first case of the core function. -/
structure Formats (carrier : Carriers) where
  write : (profile : Nat) → (key : Key) → carrier key → List UInt8
  read : (profile : Nat) → (key : Key) → List UInt8 → Option (carrier key × List UInt8)

/-- The formats at a profile read back what they write: the read at a key of the bytes of a
value, followed by any bytes, is the value and those bytes. So two values of a primitive type
are not written as the same bytes, and a value is written as no prefix of another's bytes. -/
def Formats.readsBack {carrier : Carriers} (formats : Formats carrier) (profile : Nat) : Prop :=
  ∀ (key : Key) (value : carrier key) (rest : List UInt8),
    formats.read profile key (formats.write profile key value ++ rest) = some (value, rest)

/-- The formats at a profile accept nothing but what they write: where the read at a key of
bytes gives a value and the bytes after it, the bytes are the bytes of that value followed by
those bytes. So a value of a primitive type has one sequence of bytes, and a read refuses
every other. -/
def Formats.canonical {carrier : Carriers} (formats : Formats carrier) (profile : Nat) :
    Prop :=
  ∀ (key : Key) (bytes : List UInt8) (value : carrier key) (rest : List UInt8),
    formats.read profile key bytes = some (value, rest) →
      bytes = formats.write profile key value ++ rest

/-- A read from the front of bytes: the value and the bytes after it, or nothing. -/
abbrev Reading := StateT (List UInt8) Option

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
  | .primitive key, value => formats.write profile key value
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
      if (rest.take length).length = length then
        some (⟨(rest.take length).toArray⟩, rest.drop length)
      else none
    | none => none
  | .primitive key, bytes => formats.read profile key bytes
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

/-- The natural that bytes are, the low byte first. -/
def bytesNatural : List UInt8 → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * bytesNatural rest

/-- Whether a coin of a size is reduced from a number of bytes: the size is positive, and it
divides the number of values of the bytes, so that every residue has as many of them, or it is
at most the number of values of half of their bits, so that no residue has more than its share
and that share of a value of those bits. -/
def reduces (bytes size : Nat) : Bool :=
  decide (0 < size) && (256 ^ bytes % size == 0 || decide (size ≤ 16 ^ bytes))

/-- **The values of a type, ranked**: how many there are, the value at each natural below that
number, and the natural of each value, each the inverse of the other. So each value is at
exactly one natural. -/
structure Ranked (α : Type) where
  size : Nat
  value : Fin size → α
  rank : α → Fin size
  value_rank : ∀ a, value (rank a) = a
  rank_value : ∀ n, rank (value n) = n

/-- The Booleans ranked: false at zero and true at one. -/
def Ranked.bool : Ranked Bool where
  size := 2
  value n := n.val == 1
  rank b := if b then 1 else 0
  value_rank := by decide
  rank_value := by decide

/-- The naturals below a bound ranked: each at itself. -/
def Ranked.bounded (bound : Nat) : Ranked (Fin bound) where
  size := bound
  value n := n
  rank n := n
  value_rank _ := rfl
  rank_value _ := rfl

/-- The primitive types whose values an interpretation ranks, so that a coin of them is
reduced from bytes: nothing at a type whose coins no bytes give. -/
abbrev Ranks (carrier : Carriers) := (key : Key) → Option (Ranked (carrier key))

/-- No primitive type is ranked. -/
def Ranks.none (carrier : Carriers) : Ranks carrier := fun _ => Option.none

/-- The number of values of each primitive type that is ranked. -/
def Ranks.sizes {carrier : Carriers} (ranks : Ranks carrier) (key : Key) : Option Nat :=
  (ranks key).map (·.size)

/-- **The ground types whose coins are reduced from bytes**, each with its values ranked: a
Boolean, a natural below a bound, and a primitive type that the interpretation ranks. Nothing
at every other type: a sequence and a tuple have no coin from one slot. -/
def rankedCoin (carrier : Carriers) (ranks : Ranks carrier) :
    (type : GroundTy) → Option (Ranked (El carrier type))
  | .bool => some .bool
  | .bounded bound => some (.bounded bound)
  | .primitive key => ranks key
  | _ => none

/-- Whether a coin of a ground type is reduced from a number of bytes, given the number of
values of each primitive type that is ranked: a Boolean, a natural below a bound and a ranked
primitive type, at a size that the bytes reduce to. -/
def coinReduces (sizes : Key → Option Nat) (bytes : Nat) : GroundTy → Bool
  | .bool => reduces bytes 2
  | .bounded bound => reduces bytes bound
  | .primitive key => (sizes key).any (reduces bytes)
  | _ => false

/-- A size that bytes reduce to is positive. -/
theorem pos_of_reduces {bytes size : Nat} (fits : reduces bytes size = true) : 0 < size := by
  simp only [reduces, Bool.and_eq_true, decide_eq_true_eq] at fits
  exact fits.1

/-- **The coin that bytes reduce to**: all of the bytes are one natural, the low byte first, and
the coin is the value of the type at its residue modulo the number of the type's values: a
Boolean is whether the residue is one, a natural below a bound is the residue, and a value of a
ranked primitive type is the one that the interpretation ranks at the residue. The value
depends on how many bytes there are. Nothing where the bytes do not reduce to the number of
values, and at every type whose values are not ranked. -/
def reducedCoin (carrier : Carriers) (ranks : Ranks carrier) (type : GroundTy)
    (bytes : List UInt8) : Option (El carrier type) :=
  match rankedCoin carrier ranks type with
  | some ranked =>
    if fits : reduces bytes.length ranked.size = true then
      some (ranked.value ⟨bytesNatural bytes % ranked.size, Nat.mod_lt _ (pos_of_reduces fits)⟩)
    else none
  | none => none

end

end Demonstrandum
