module

public import Quod.Bytes.Natural
public import Quod.Bytes.Frame
import Quod.Bytes.Natural.Laws

/-!
# Canonical bytes as lists, and their reader

The canonical bytes of the data (a key, a natural that code computes, a size, a written type,
a definition, a package and code in hand) are written as a list of bytes and read off the
front of a list: a reader gives the value and the bytes after it, or why the bytes do not
start with the canonical bytes of a value (`Quod.Datum.Bytes.ReadError`). The pieces are those
of the frame of canonical bytes (`Quod.Bytes.Frame`), written the same way: a natural is the
one writing of a natural (`Quod.Bytes.Natural`), a sequence of bytes is its length and then
the bytes, a list is its count and then the items, a Boolean is the natural 0 or 1, and a
constructor is its tag and then its fields. Here they are structural recursions on lists with
published bodies, so that the kernel computes the canonical bytes of code, as the root of a
deployment holds them, and a proof unfolds the reader.

Each piece reads back what it writes, followed by any bytes (`natural_write`, `bytes_write`,
`items_write`, `list_write`, `boolean_write`). The reader of a datum is built from them in
sequence, and so reads back what its writer wrote (`ReadsBack`); then the writer is
injective (`ReadsBack.injective`).

A reader is for bytes of any origin and bounds its work by them: a length or a count above the
bytes that are left is refused before anything is read, and a datum nested in itself is read
to a depth below the number of its bytes.
-/

namespace Quod.Datum.Codec

open Bytes

@[expose] public section

/-- A reader of canonical bytes: from bytes, a value and the bytes after it, or why the bytes
do not start with the canonical bytes of a value. -/
abbrev Reader (α : Type) := StateT (List UInt8) (Except ReadError) α

/-! ## Reading -/

/-- A natural: the one reader of a natural. Where it refuses, the bytes end inside the natural
if no digit closes it, and the natural has a longer form than its shortest otherwise. -/
def natural : Reader Nat := fun bytes =>
  match readNatural bytes with
  | some read => .ok read
  | none => .error (if bytes.any (· < 128) then .longNatural else .truncated)

/-- The next `count` bytes. -/
def exactly (count : Nat) : Reader (List UInt8) := fun bytes =>
  if count ≤ bytes.length then .ok (bytes.take count, bytes.drop count) else .error .truncated

/-- A sequence of bytes: its length, then the bytes. -/
def bytes : Reader (List UInt8) := do
  exactly (← natural)

/-- `count` items, each read by `item`. -/
def items {α : Type} (item : Reader α) : Nat → Reader (List α)
  | 0 => pure []
  | count + 1 => do
    let first ← item
    return first :: (← items item count)

/-- A list, each item read by `item`, which takes at least one byte: its count, then the
items. A count above the bytes that are left is refused before an item is read. -/
def list {α : Type} (item : Reader α) : Reader (List α) := do
  let count ← natural
  if count ≤ (← get).length then items item count else throw .truncated

/-- A Boolean: the natural 0 or 1. -/
def boolean : Reader Bool := do
  match ← natural with
  | 0 => return false
  | 1 => return true
  | tag => throw (.unknownTag "Boolean" tag)

/-- The value whose canonical bytes are `bytes`, read by `reader`, with no byte left. -/
def decode {α : Type} (reader : Reader α) (bytes : List UInt8) : Except ReadError α := do
  let (value, rest) ← reader.run bytes
  if rest.isEmpty then return value else throw (.trailing rest.length)

/-! ## Writing -/

/-- The bytes of a sequence of bytes: its length, then the bytes. -/
def writeBytes (bytes : List UInt8) : List UInt8 :=
  writeNatural bytes.length ++ bytes

/-- The bytes of a list, each item written by `item`: its count, then the items. -/
def writeList {α : Type} (item : α → List UInt8) (items : List α) : List UInt8 :=
  writeNatural items.length ++ items.flatMap item

/-- The bytes of a Boolean: the natural 0 or 1. -/
def writeBool (value : Bool) : List UInt8 :=
  writeNatural (if value then 1 else 0)

/-- That a reader reads back what a writer writes: the value, and the bytes after it. -/
abbrev ReadsBack {α : Type} (read : Reader α) (write : α → List UInt8) : Prop :=
  ∀ value rest, read.run (write value ++ rest) = .ok (value, rest)

end

/-! ## Laws -/

public section

theorem ok_bind {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

theorem map_ok {ε α β : Type} (change : α → β) (value : α) :
    (change <$> (Except.ok value : Except ε α)) = .ok (change value) := rfl

/-- The bytes of a natural are never empty. -/
theorem writeNatural_ne_nil (value : Nat) : writeNatural value ≠ [] := by
  simp only [writeNatural, ne_eq]
  unfold writeNaturalWithin
  split <;> simp

theorem length_writeNatural_pos (value : Nat) : 0 < (writeNatural value).length :=
  List.length_pos_iff.mpr (writeNatural_ne_nil value)

theorem natural_write (value : Nat) (rest : List UInt8) :
    natural.run (writeNatural value ++ rest) = .ok (value, rest) := by
  simp [natural, StateT.run, readNatural_writeNatural]

theorem exactly_write (taken rest : List UInt8) :
    (exactly taken.length).run (taken ++ rest) = .ok (taken, rest) := by
  simp [exactly, StateT.run]

theorem bytes_write (value rest : List UInt8) :
    bytes.run (writeBytes value ++ rest) = .ok (value, rest) := by
  simp only [bytes, writeBytes, StateT.run_bind, List.append_assoc, natural_write, ok_bind]
  exact exactly_write value rest

theorem items_write {α : Type} {item : Reader α} {write : α → List UInt8} :
    (values : List α) →
      (∀ value ∈ values, ∀ rest, item.run (write value ++ rest) = .ok (value, rest)) →
      ∀ rest, (items item values.length).run (values.flatMap write ++ rest) = .ok (values, rest)
  | [], _, rest => rfl
  | value :: values, reads, rest => by
    simp only [List.length_cons, items, List.flatMap_cons, List.append_assoc, StateT.run_bind,
      reads value List.mem_cons_self, ok_bind]
    rw [items_write values (fun other member => reads other (List.mem_cons_of_mem _ member))]
    rfl

/-- The bytes of the items of a list are at least as many as the items, where no item is
written as no bytes. -/
theorem length_le_flatMap {α : Type} {write : α → List UInt8}
    (values : List α) (nonempty : ∀ value ∈ values, write value ≠ []) :
    values.length ≤ (values.flatMap write).length := by
  induction values with
  | nil => simp
  | cons value values ih =>
    have own : 0 < (write value).length :=
      List.length_pos_iff.mpr (nonempty value List.mem_cons_self)
    have later := ih (fun other member => nonempty other (List.mem_cons_of_mem _ member))
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

theorem list_write {α : Type} {item : Reader α} {write : α → List UInt8} (values : List α)
    (reads : ∀ value ∈ values, ∀ rest, item.run (write value ++ rest) = .ok (value, rest))
    (nonempty : ∀ value ∈ values, write value ≠ []) (rest : List UInt8) :
    (list item).run (writeList write values ++ rest) = .ok (values, rest) := by
  have fits : values.length ≤ (values.flatMap write ++ rest).length := by
    have := length_le_flatMap values nonempty
    simp only [List.length_append]
    omega
  simp only [list, writeList, StateT.run_bind, List.append_assoc, natural_write, ok_bind]
  change (if values.length ≤ (values.flatMap write ++ rest).length then
    items item values.length else throw .truncated).run (values.flatMap write ++ rest) = _
  simp only [fits, ↓reduceIte]
  exact items_write values reads rest

theorem boolean_write (value : Bool) (rest : List UInt8) :
    boolean.run (writeBool value ++ rest) = .ok (value, rest) := by
  cases value <;> simp [boolean, writeBool, StateT.run_bind, natural_write, ok_bind] <;> rfl

theorem writeList_ne_nil {α : Type} (item : α → List UInt8) (items : List α) :
    writeList item items ≠ [] := by
  simp [writeList, writeNatural_ne_nil]

theorem writeBytes_ne_nil (bytes : List UInt8) : writeBytes bytes ≠ [] := by
  simp [writeBytes, writeNatural_ne_nil]

theorem writeBool_ne_nil (value : Bool) : writeBool value ≠ [] :=
  writeNatural_ne_nil _

theorem natural_readsBack : ReadsBack natural writeNatural := natural_write

theorem bytes_readsBack : ReadsBack bytes writeBytes := bytes_write

theorem boolean_readsBack : ReadsBack boolean writeBool := boolean_write

/-- A list is read back from its bytes where each item is, and no item is written as no
bytes. -/
theorem list_readsBack {α : Type} {item : Reader α} {write : α → List UInt8}
    (reads : ReadsBack item write) (nonempty : ∀ value, write value ≠ []) :
    ReadsBack (list item) (writeList write) := fun values rest =>
  list_write values (fun value _ => reads value) (fun value _ => nonempty value) rest

/-- A value is decoded from its bytes alone. -/
theorem ReadsBack.decode {α : Type} {read : Reader α} {write : α → List UInt8}
    (reads : ReadsBack read write) (value : α) : Codec.decode read (write value) = .ok value := by
  have back := reads value []
  rw [List.append_nil] at back
  simp only [Codec.decode, back, ok_bind]
  rfl

/-- A writer whose bytes a reader reads back is injective. -/
theorem ReadsBack.injective {α : Type} {read : Reader α} {write : α → List UInt8}
    (reads : ReadsBack read write) : Function.Injective write := fun first second same => by
  have back := reads first []
  rw [same, reads second []] at back
  exact (Prod.mk.inj (Except.ok.inj back)).1.symm

end

end Quod.Datum.Codec
