module

public import Quod.Bytes.Natural

/-!
# Canonical bytes

The one form in which a datum is written, read and hashed. A value has exactly one sequence of
bytes: the writer is a function, and the reader refuses every sequence that the writer does not
produce (a natural that is not in its shortest form, text that is not the UTF-8 of a string,
bytes left over).

The pieces:

* a natural: base 128, least significant digit first, every digit but the last with its high
  bit set (`Quod.Bytes.Natural`, the one writer of a natural);
* a sequence of bytes: its length, then the bytes;
* text: its UTF-8 as a sequence of bytes;
* a list: its length, then the items.

Whole values are written by `encode`, which puts the version of this form first, and read by
`decode`, which checks it and that nothing is left.

The reader is for bytes that this package's writer produced and it bounds its work by them: a
length or a count above the bytes that are left is refused before anything is read. One cost
is not linear: a natural of `n` bytes is read, and written, in time proportional to `n ^ 2`.
-/

public section

namespace Quod.Datum.Bytes

/-- The version of the form. It is the first thing written and the first thing checked. -/
def version : Nat := 0

/-! ## Writing -/

/-- A natural after `out`: the bytes of the natural, pushed in order. -/
@[expose] def writeNat (out : ByteArray) (n : Nat) : ByteArray :=
  (writeNatural n).foldl ByteArray.push out

/-- A sequence of bytes after `out`. -/
def writeBytes (out : ByteArray) (bytes : ByteArray) : ByteArray :=
  writeNat out bytes.size ++ bytes

/-- Text after `out`. -/
def writeText (out : ByteArray) (text : String) : ByteArray :=
  writeBytes out text.toUTF8

/-- A list after `out`, each item written by `item`. -/
@[expose] def writeList {α : Type} (item : ByteArray → α → ByteArray) (out : ByteArray) (items : List α) :
    ByteArray :=
  items.foldl item (writeNat out items.length)

/-- The canonical bytes of a whole value: the version, then the value. -/
@[expose] def encode {α : Type} (write : ByteArray → α → ByteArray) (value : α) : ByteArray :=
  write (writeNat ByteArray.empty version) value

/-! ## Reading -/

/-- Why a sequence of bytes is not the canonical bytes of a value. -/
inductive ReadError where
  /-- The bytes end inside a value. -/
  | truncated
  /-- A natural has a longer form than its shortest. -/
  | longNatural
  /-- A sequence of bytes that should be text is not the UTF-8 of a string. -/
  | notText
  /-- A tag names no case of the kind of value that is read. The first is the kind. -/
  | unknownTag (kind : String) (tag : Nat)
  /-- The bytes were written in another version of the form. -/
  | version (found : Nat)
  /-- A value was read and bytes are left. -/
  | trailing (left : Nat)
  deriving BEq

/-- A reader holds the bytes and a position in them. -/
abbrev Reader := ReaderT ByteArray (StateT Nat (Except ReadError))

/-- The next byte. -/
def readByte : Reader UInt8 := do
  let bytes ← read
  let position ← get
  if h : position < bytes.size then
    set (position + 1)
    return bytes[position]
  else
    throw .truncated

/-- The position after the natural at a position: after its first digit below 128, which
closes it. Nothing where the bytes end before one. `fuel` bounds the digits by the bytes
there are. -/
private def afterNatural (bytes : ByteArray) : (fuel position : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, position =>
    if h : position < bytes.size then
      if bytes[position] < 128 then some (position + 1)
      else afterNatural bytes fuel (position + 1)
    else none

/-- A natural: its digits, read by the one reader of a natural (`readNatural`). The bytes end
inside it where no digit closes it; it has a longer form than its shortest where that reader
refuses its digits. -/
def readNat : Reader Nat := do
  let bytes ← read
  let position ← get
  match afterNatural bytes (bytes.size - position) position with
  | none => throw .truncated
  | some after =>
    match readNatural (bytes.extract position after).toList with
    | some (value, _) => set after; return value
    | none => throw .longNatural

/-- The next `count` bytes, carrying their length for a fixed-width field. -/
def readFixed (count : Nat) : Reader { value : ByteArray // value.size = count } := do
  let bytes ← read
  let position ← get
  if fits : position + count ≤ bytes.size then
    set (position + count)
    return ⟨bytes.extract position (position + count), by
      rw [ByteArray.size_extract, Nat.min_eq_left fits, Nat.add_sub_cancel_left]⟩
  else
    throw .truncated

/-- The next `count` bytes. -/
def readExactly (count : Nat) : Reader ByteArray :=
  Subtype.val <$> readFixed count

/-- A sequence of bytes. -/
def readBytes : Reader ByteArray := do
  readExactly (← readNat)

/-- Text. A string is its UTF-8, so the string that some bytes decode to is written as those
bytes again. -/
def readText : Reader String := do
  match String.fromUTF8? (← readBytes) with
  | some text => return text
  | none => throw .notText

/-- `count` items, each read by `item`, after the items of `done` (which is in reverse). -/
private def readItems {α : Type} (item : Reader α) : (count : Nat) → (done : List α) → Reader (List α)
  | 0, done => return done.reverse
  | count + 1, done => do readItems item count ((← item) :: done)

/-- A list, each item read by `item`, which must take at least one byte: a count above the
bytes that are left is refused, so the work is bounded by the bytes. -/
def readList {α : Type} (item : Reader α) : Reader (List α) := do
  let count ← readNat
  if count ≤ (← read).size - (← get) then readItems item count [] else throw .truncated

/-- The value whose canonical bytes are `bytes`, read by `reader`. -/
def decode {α : Type} (reader : Reader α) (bytes : ByteArray) : Except ReadError α := do
  let whole : Reader α := do
    let found ← readNat
    if found ≠ version then throw (.version found)
    reader
  let (value, position) ← (whole.run bytes).run 0
  if position = bytes.size then return value else throw (.trailing (bytes.size - position))

end Quod.Datum.Bytes
