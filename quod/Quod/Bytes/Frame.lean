module

public import Quod.Bytes.Natural
import Quod.Bytes.Natural.Laws

/-!
# Canonical bytes

The one form in which a datum is written, read and hashed. A value has exactly one sequence of
bytes: the writer is a function, and the reader refuses every sequence that the writer does not
produce (a natural that is not in its shortest form, bytes left over).

Bytes are a list. A writer gives the pieces of a value in order (`Pieces`), and the canonical bytes
of the value are those of its pieces (`Pieces.write`). So a datum has one writer, from which
compiled code computes the bytes as a list and the kernel computes them packed
(`Quod.Bytes.Packed`). A reader reads a value off the front of a list and gives the bytes after it
(`Reader`). Writers and readers are structural recursions with published bodies, so that the kernel
computes canonical bytes and a proof unfolds a reader. An array of bytes appears only where bytes
enter or leave the frame: the input and the output of the hash (`Quod.Bytes.Digest`), and the bytes
of the name of a key (`Quod.Datum.Key`).

The pieces:

* a natural: base 128, least significant digit first, every digit but the last with its high
  bit set (`Quod.Bytes.Natural`, the one writer and the one reader of a natural);
* a sequence of bytes: its length, then the bytes; a fixed number of bytes has no length, and the
  last bytes of a natural are such (`lastBytes`);
* a list: its count, then the items;
* a Boolean: the natural 0 or 1.

A datum (`Quod.Codec`) is written from the pieces, a constructor as its tag and then its
fields. Each piece reads back what it writes, followed by any bytes (`natural_write`,
`bytes_write`, `items_write`, `list_write`, `boolean_write`), and so does a reader built from
them in sequence (`ReadsBack`); then the writer is injective (`ReadsBack.injective`). A proof goes
from the pieces that a writer gives to their bytes by one law (`Pieces.writes`).

The version of this form is written in one place: the encoding of an item that is stored or
digested (`encode`), which puts the version first, and read by its `decode`, which checks it
and that nothing is left. What is hashed for each part of code in hand is such an encoding too,
of a byte that says what the part is and then its canonical bytes (`Quod.Datum.partInput`). The
canonical bytes of a datum hold no version, and neither do the pieces.

A reader is for bytes of any origin and bounds its work by them: a length or a count above the
bytes that are left is refused before anything is read, and a datum nested in itself is read
to a depth below the number of its bytes. One cost is not linear: a natural of `n` bytes is
read, and written, in time proportional to `n ^ 2`.
-/

namespace Quod.Datum.Bytes

@[expose] public section

/-- The version of the form. It is the first thing that `encode` writes and the first thing
that `decode` checks. -/
def version : Nat := 0

/-- Why a sequence of bytes is not the canonical bytes of a value. -/
inductive ReadError where
  /-- The bytes end inside a value. -/
  | truncated
  /-- A natural has a longer form than its shortest. -/
  | longNatural
  /-- A tag names no case of the kind of value that is read. The first is the kind. -/
  | unknownTag (kind : String) (tag : Nat)
  /-- The bytes were written in another version of the form. -/
  | version (found : Nat)
  /-- A value was read and bytes are left. -/
  | trailing (left : Nat)
  deriving BEq

/-- A reader of canonical bytes: from bytes, a value and the bytes after it, or why the bytes do
not start with the canonical bytes of a value. -/
abbrev Reader (α : Type) := StateT (List UInt8) (Except ReadError) α

/-! ## Reading -/

/-- A natural: the one reader of a natural. Where it refuses, the bytes end inside the natural
if no digit closes it, and the natural has a longer form than its shortest otherwise. -/
def natural : Reader Nat := fun bytes =>
  match readNatural bytes with
  | some read => .ok read
  | none => .error (if bytes.any (· < 128) then .longNatural else .truncated)

/-- The next `count` bytes, with their number, for a field of a fixed width. -/
def fixed (count : Nat) : Reader { value : List UInt8 // value.length = count } := fun bytes =>
  if fits : count ≤ bytes.length then
    .ok (⟨bytes.take count, by simp [fits]⟩, bytes.drop count)
  else .error .truncated

/-- The next `count` bytes. -/
def exactly (count : Nat) : Reader (List UInt8) :=
  Subtype.val <$> fixed count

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
items. A count above the bytes that are left is refused before an item is read, so the work is
bounded by the bytes. -/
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
def readWhole {α : Type} (reader : Reader α) (bytes : List UInt8) : Except ReadError α := do
  let (value, rest) ← reader.run bytes
  if rest.isEmpty then return value else throw (.trailing rest.length)

/-- The value of an item whose encoding is `bytes`: the version, then the value read by
`reader`, and no byte left. -/
def decode {α : Type} (reader : Reader α) (bytes : List UInt8) : Except ReadError α :=
  readWhole (do
    let found ← natural
    if found ≠ version then throw (.version found)
    reader) bytes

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

/-- The last `count` bytes of a natural, the first highest: a natural of a fixed width. -/
def lastBytes : (count : Nat) → Nat → List UInt8
  | 0, _ => []
  | count + 1, value => (value / 256 ^ count % 256).toUInt8 :: lastBytes count value

/-- What a writer gives: the pieces of a value, one after another. The bytes of the value are those
of its pieces (`Pieces.write`), and the kernel packs them from the pieces (`Pieces.pack`). -/
inductive Pieces where
  /-- A natural. -/
  | natural (value : Nat)
  /-- Bytes as they are, with no length. -/
  | raw (bytes : List UInt8)
  /-- The last bytes of a natural, as many as `count` (`lastBytes`). -/
  | last (count value : Nat)
  /-- Pieces, then others. -/
  | append (first second : Pieces)
  /-- A list by the pieces of its items: their number, then each. -/
  | list (items : List Pieces)

namespace Pieces

instance : Append Pieces := ⟨append⟩

/-- A Boolean: the natural 0 or 1. -/
def bool (value : Bool) : Pieces := .natural (if value then 1 else 0)

/-- A sequence of bytes: its length, then the bytes. -/
def bytes (value : List UInt8) : Pieces := .natural value.length ++ .raw value

/-- A list, the pieces of each item given by `item`. -/
def listOf {α : Type} (item : α → Pieces) (items : List α) : Pieces := .list (items.map item)

mutual

/-- The bytes of pieces. -/
def write : Pieces → List UInt8
  | .natural value => writeNatural value
  | .raw bytes => bytes
  | .last count value => lastBytes count value
  | .append first second => first.write ++ second.write
  | .list items => writeNatural items.length ++ writeAll items
termination_by structural pieces => pieces

/-- The bytes of the items of a list, without their number. -/
def writeAll : List Pieces → List UInt8
  | [] => []
  | item :: rest => item.write ++ writeAll rest
termination_by structural items => items

end

end Pieces

/-- The encoding of an item that is stored or digested: the version, then the value. -/
def encode {α : Type} (write : α → List UInt8) (value : α) : List UInt8 :=
  writeNatural version ++ write value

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

theorem length_lastBytes (count value : Nat) : (lastBytes count value).length = count := by
  induction count with
  | zero => rfl
  | succ count ih => rw [lastBytes, List.length_cons, ih]

theorem fixed_write {count : Nat} (taken rest : List UInt8) (width : taken.length = count) :
    (fixed count).run (taken ++ rest) = .ok (⟨taken, width⟩, rest) := by
  subst width
  simp [fixed, StateT.run]

theorem exactly_write (taken rest : List UInt8) :
    (exactly taken.length).run (taken ++ rest) = .ok (taken, rest) := by
  simp only [exactly, StateT.run_map, fixed_write taken rest rfl]
  rfl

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

/-- The bytes of each form of pieces. -/
theorem Pieces.writes :
    (∀ value, (natural value).write = writeNatural value) ∧
    (∀ bytes, (raw bytes).write = bytes) ∧
    (∀ count value, (last count value).write = lastBytes count value) ∧
    (∀ value, (bool value).write = writeBool value) ∧
    (∀ value, (bytes value).write = writeBytes value) ∧
    (∀ first second : Pieces, (first ++ second).write = first.write ++ second.write) ∧
    (∀ {α : Type} (item : α → Pieces) (items : List α),
      (list (items.map item)).write = writeList (fun value => (item value).write) items) ∧
    (∀ {α : Type} (item : α → Pieces) (items : List α),
      (listOf item items).write = writeList (fun value => (item value).write) items) := by
  have each {α : Type} (item : α → Pieces) (items : List α) :
      writeAll (items.map item) = items.flatMap fun value => (item value).write := by
    induction items with
    | nil => rfl
    | cons first rest ih => rw [List.map_cons, writeAll, ih, List.flatMap_cons]
  have whole {α : Type} (item : α → Pieces) (items : List α) :
      (list (items.map item)).write = writeList (fun value => (item value).write) items := by
    rw [write, List.length_map, each, writeList]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    whole, whole⟩

/-- A list is read back from the bytes of its pieces where each item is, whose bytes are fewer than
those of the list. -/
theorem Pieces.list_write {α : Type} {read : Reader α} {item : α → Pieces} (values : List α)
    (reads : ∀ value ∈ values,
      (item value).write.length < (writeList (fun value => (item value).write) values).length →
      ∀ rest, read.run ((item value).write ++ rest) = .ok (value, rest))
    (nonempty : ∀ value ∈ values, (item value).write ≠ []) (rest : List UInt8) :
    (Bytes.list read).run (writeList (fun value => (item value).write) values ++ rest) =
      .ok (values, rest) := by
  refine Bytes.list_write values (fun value member => reads value member ?_) nonempty rest
  have count := length_writeNatural_pos values.length
  have fits := (List.sublist_flatten_of_mem
    (List.mem_map_of_mem (f := fun value => (item value).write) member)).length_le
  rw [writeList, List.length_append, List.flatMap]
  omega

theorem natural_readsBack : ReadsBack natural writeNatural := natural_write

theorem bytes_readsBack : ReadsBack bytes writeBytes := bytes_write

theorem boolean_readsBack : ReadsBack boolean writeBool := boolean_write

/-- A list is read back from its bytes where each item is, and no item is written as no
bytes. -/
theorem list_readsBack {α : Type} {item : Reader α} {write : α → List UInt8}
    (reads : ReadsBack item write) (nonempty : ∀ value, write value ≠ []) :
    ReadsBack (list item) (writeList write) := fun values rest =>
  list_write values (fun value _ => reads value) (fun value _ => nonempty value) rest

/-- A value is read from its bytes alone. -/
theorem ReadsBack.readWhole {α : Type} {read : Reader α} {write : α → List UInt8}
    (reads : ReadsBack read write) (value : α) :
    Bytes.readWhole read (write value) = .ok value := by
  have back := reads value []
  rw [List.append_nil] at back
  simp only [Bytes.readWhole, back, ok_bind]
  rfl

/-- An item is decoded from its encoding. -/
theorem ReadsBack.decode {α : Type} {read : Reader α} {write : α → List UInt8}
    (reads : ReadsBack read write) (value : α) :
    Bytes.decode read (encode write value) = .ok value := by
  have back := reads value []
  rw [List.append_nil] at back
  simp only [Bytes.decode, Bytes.readWhole, encode, StateT.run_bind, natural_write, ok_bind]
  simp [version, back]
  rfl

/-- A writer whose bytes a reader reads back is injective. -/
theorem ReadsBack.injective {α : Type} {read : Reader α} {write : α → List UInt8}
    (reads : ReadsBack read write) : Function.Injective write := fun first second same => by
  have back := reads first []
  rw [same, reads second []] at back
  exact (Prod.mk.inj (Except.ok.inj back)).1.symm

/-- The encoding of an item is injective where the writer of its value is. -/
theorem encode_injective {α : Type} {write : α → List UInt8}
    (injective : Function.Injective write) : Function.Injective (encode write) :=
  fun _ _ same => injective (List.append_cancel_left same)

end

end Quod.Datum.Bytes
