module

public import Quod.Datum.Ty
public import Quod.Codec.Key

/-!
# The canonical bytes of a size and of a written type

The identity of a definition rests on these bytes. They are apart from the types: what
evaluates a written type, as a statement does, reads no bytes.

A constructor is written as its tag, then its fields in order. The tags are fixed: a
constructor that is added takes a new tag, and no tag is given a second meaning. A size and a
written type are read back from their bytes (`Size.read_write`, `Ty.read_write`).
-/

namespace Quod.Datum

open Codec
open Bytes (writeNatural)

@[expose] public section

/-! ## A size

A size is written as it is: the number of its terms and each term; a term as its coefficient,
the number of its atoms and each atom, and its exponent; an atom as its tag and its fields.
A size that is not in normal form has bytes too, and is read back from them: that a size is
in normal form is a rule of the check of what holds it. -/

mutual

/-- The canonical bytes of a size. -/
def Size.write : Size → List UInt8
  | .mk terms => writeNatural terms.length ++ Term.writeAll terms
termination_by structural size => size

/-- The bytes of the terms of a list, one after another, without their count. -/
def Term.writeAll : List Term → List UInt8
  | [] => []
  | term :: rest => term.write ++ Term.writeAll rest
termination_by structural terms => terms

/-- The canonical bytes of a term. -/
def Term.write : Term → List UInt8
  | .mk coefficient atoms exponent =>
    writeNatural coefficient ++ writeNatural atoms.length ++ Atom.writeAll atoms ++
      exponent.write
termination_by structural term => term

/-- The bytes of the atoms of a list, one after another, without their count. -/
def Atom.writeAll : List Atom → List UInt8
  | [] => []
  | atom :: rest => atom.write ++ Atom.writeAll rest
termination_by structural atoms => atoms

/-- The canonical bytes of an atom. -/
def Atom.write : Atom → List UInt8
  | .parameter position => writeNatural 0 ++ writeNatural position
  | .index depth => writeNatural 1 ++ writeNatural depth
  | .select values position => writeNatural 2 ++ writeList writeNatural values ++ position.write
  | .sum body count => writeNatural 3 ++ body.write ++ count.write
termination_by structural atom => atom

end

/-- An atom, its sizes read by `size`. -/
def Atom.readWith (size : Reader Size) : Reader Atom := do
  match ← natural with
  | 0 => .parameter <$> natural
  | 1 => .index <$> natural
  | 2 => do
    let values ← list natural
    return .select values (← size)
  | 3 => do
    let body ← size
    return .sum body (← size)
  | tag => throw (.unknownTag "atom of a size" tag)

/-- A term, its exponent and the sizes of its atoms read by `size`. -/
def Term.readWith (size : Reader Size) : Reader Term := do
  let coefficient ← natural
  let atoms ← list (Atom.readWith size)
  return .mk coefficient atoms (← size)

/-- A size that is nested at most `depth` deep. -/
def Size.readWithin : (depth : Nat) → Reader Size
  | 0 => throw .truncated
  | depth + 1 => .mk <$> list (Term.readWith (Size.readWithin depth))

/-- A size. A size is nested less deep than it has bytes. -/
def Size.read : Reader Size := do
  Size.readWithin (← get).length

/-! ## A written type -/

mutual

/-- The canonical bytes of a written type. -/
def Ty.write : Ty → List UInt8
  | .bool => writeNatural 0
  | .nat => writeNatural 1
  | .bounded bound => writeNatural 2 ++ bound.write
  | .bytes => writeNatural 3
  | .primitive key => writeNatural 4 ++ key.write
  | .sequence item length => writeNatural 5 ++ item.write ++ length.write
  | .tuple items => writeNatural 6 ++ writeNatural items.length ++ Ty.writeAll items
  | .variant cases => writeNatural 7 ++ writeNatural cases.length ++ Ty.writeAll cases
  | .parameter position arguments =>
    writeNatural 8 ++ writeNatural position ++ writeList Size.write arguments
  | .handle kind sizes types =>
    writeNatural 9 ++ kind.write ++ writeList Size.write sizes ++ writeNatural types.length ++
      Ty.writeAll types
termination_by structural type => type

/-- The bytes of the types of a list, one after another, without their count. -/
def Ty.writeAll : List Ty → List UInt8
  | [] => []
  | type :: rest => type.write ++ Ty.writeAll rest
termination_by structural types => types

end

/-- A written type that is nested at most `depth` deep. -/
def Ty.readWithin : (depth : Nat) → Reader Ty
  | 0 => throw .truncated
  | depth + 1 => do
    match ← natural with
    | 0 => return .bool
    | 1 => return .nat
    | 2 => .bounded <$> Size.read
    | 3 => return .bytes
    | 4 => .primitive <$> Key.read
    | 5 => do
      let item ← Ty.readWithin depth
      return .sequence item (← Size.read)
    | 6 => .tuple <$> list (Ty.readWithin depth)
    | 7 => .variant <$> list (Ty.readWithin depth)
    | 8 => do
      let position ← natural
      return .parameter position (← list Size.read)
    | 9 => do
      let kind ← Key.read
      let sizes ← list Size.read
      return .handle kind sizes (← list (Ty.readWithin depth))
    | tag => throw (.unknownTag "type" tag)

/-- A written type. A type is nested less deep than it has bytes. -/
def Ty.read : Reader Ty := do
  Ty.readWithin (← get).length

end

/-! ## The bytes read back -/

public section

theorem Term.writeAll_eq (terms : List Term) : Term.writeAll terms = terms.flatMap Term.write := by
  induction terms with
  | nil => rfl
  | cons term rest ih => simp [Term.writeAll, ih]

theorem Atom.writeAll_eq (atoms : List Atom) : Atom.writeAll atoms = atoms.flatMap Atom.write := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih => simp [Atom.writeAll, ih]

theorem Ty.writeAll_eq (types : List Ty) : Ty.writeAll types = types.flatMap Ty.write := by
  induction types with
  | nil => rfl
  | cons type rest ih => simp [Ty.writeAll, ih]

theorem Size.write_ne_nil (size : Size) : size.write ≠ [] := by
  cases size; simp [Size.write, writeNatural_ne_nil]

theorem Term.write_ne_nil (term : Term) : term.write ≠ [] := by
  cases term; simp [Term.write, writeNatural_ne_nil]

theorem Atom.write_ne_nil (atom : Atom) : atom.write ≠ [] := by
  cases atom <;> simp [Atom.write, writeNatural_ne_nil]

theorem Ty.write_ne_nil (type : Ty) : type.write ≠ [] := by
  cases type <;> simp [Ty.write, writeNatural_ne_nil]

/-- An item of a list writes no more bytes than the list. -/
theorem length_le_flatMap_of_mem {α : Type} {write : α → List UInt8} {item : α} {items : List α}
    (member : item ∈ items) : (write item).length ≤ (items.flatMap write).length := by
  induction items with
  | nil => cases member
  | cons first rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp member with same | later
    · subst same; omega
    · have := ih later; omega

mutual

/-- A size is read back from its bytes at any depth that its bytes are within. -/
theorem Size.readWithin_write : (size : Size) → (depth : Nat) → size.write.length ≤ depth →
    ∀ rest, (Size.readWithin depth).run (size.write ++ rest) = .ok (size, rest)
  | size, 0, within, _ => absurd within (by
      have := List.length_pos_iff.mpr (Size.write_ne_nil size); omega)
  | .mk terms, depth + 1, within, rest => by
    have count := length_writeNatural_pos terms.length
    simp only [Size.write, List.length_append, Term.writeAll_eq] at within
    simp only [Size.readWithin, Size.write, StateT.run_map, Term.writeAll_eq]
    rw [show writeNatural terms.length ++ terms.flatMap Term.write ++ rest =
      writeList Term.write terms ++ rest from rfl, list_write terms
        (fun term member => Term.readWith_write term depth
          (by have := length_le_flatMap_of_mem (write := Term.write) member; omega))
        (fun term _ => Term.write_ne_nil term) rest]
    rfl
termination_by size => sizeOf size
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)

/-- A term is read back from its bytes where its bytes are within the depth of its sizes. -/
theorem Term.readWith_write : (term : Term) → (depth : Nat) → term.write.length ≤ depth →
    ∀ rest, (Term.readWith (Size.readWithin depth)).run (term.write ++ rest) = .ok (term, rest)
  | .mk coefficient atoms exponent, depth, within, rest => by
    have first := length_writeNatural_pos coefficient
    simp only [Term.write, List.length_append, Atom.writeAll_eq] at within
    simp only [Term.readWith, Term.write, StateT.run_bind, Atom.writeAll_eq, List.append_assoc,
      natural_write, ok_bind]
    rw [show writeNatural atoms.length ++ (atoms.flatMap Atom.write ++ (exponent.write ++ rest)) =
      writeList Atom.write atoms ++ (exponent.write ++ rest) by simp [writeList],
      list_write atoms
        (fun atom member => Atom.readWith_write atom depth
          (by have := length_le_flatMap_of_mem (write := Atom.write) member; omega))
        (fun atom _ => Atom.write_ne_nil atom) _]
    simp only [ok_bind, Size.readWithin_write exponent depth (by omega)]
    rfl
termination_by term => sizeOf term
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)
    | (simp_wf; omega)

/-- An atom is read back from its bytes where its bytes are within the depth of its sizes. -/
theorem Atom.readWith_write : (atom : Atom) → (depth : Nat) → atom.write.length ≤ depth →
    ∀ rest, (Atom.readWith (Size.readWithin depth)).run (atom.write ++ rest) = .ok (atom, rest)
  | .parameter _, depth, _, rest => by
    simp [Atom.readWith, Atom.write, StateT.run_bind, natural_write, ok_bind]; rfl
  | .index _, depth, _, rest => by
    simp [Atom.readWith, Atom.write, StateT.run_bind, natural_write, ok_bind]; rfl
  | .select values position, depth, within, rest => by
    simp only [Atom.write, List.length_append] at within
    simp only [Atom.readWith, Atom.write, StateT.run_bind, List.append_assoc, natural_write,
      ok_bind]
    rw [list_write values (fun value _ rest => natural_write value rest)
      (fun value _ => writeNatural_ne_nil value)]
    simp only [ok_bind, Size.readWithin_write position depth (by omega)]
    rfl
  | .sum body count, depth, within, rest => by
    simp only [Atom.write, List.length_append] at within
    simp only [Atom.readWith, Atom.write, StateT.run_bind, List.append_assoc, natural_write,
      ok_bind, Size.readWithin_write body depth (by omega),
      Size.readWithin_write count depth (by omega)]
    rfl
termination_by atom => sizeOf atom

end

/-- A size is read back from its bytes, followed by any bytes. -/
theorem Size.read_write : ReadsBack Size.read Size.write := by
  intro size rest
  simp only [Size.read, StateT.run_bind, StateT.run_get]
  exact Size.readWithin_write size _ (by simp) rest

theorem Size.write_injective : Function.Injective Size.write := Size.read_write.injective

/-- A written type is read back from its bytes at any depth that its bytes are within. -/
theorem Ty.readWithin_write : (type : Ty) → (depth : Nat) → type.write.length ≤ depth →
    ∀ rest, (Ty.readWithin depth).run (type.write ++ rest) = .ok (type, rest)
  | type, 0, within, _ => absurd within (by
      have := List.length_pos_iff.mpr (Ty.write_ne_nil type); omega)
  | .bool, depth + 1, _, rest
  | .nat, depth + 1, _, rest
  | .bytes, depth + 1, _, rest => by
    simp [Ty.readWithin, Ty.write, StateT.run_bind, natural_write, ok_bind]; rfl
  | .bounded bound, depth + 1, _, rest => by
    simp [Ty.readWithin, Ty.write, StateT.run_bind, natural_write, ok_bind, Size.read_write,
      StateT.run_map, map_ok]
  | .primitive key, depth + 1, _, rest => by
    simp [Ty.readWithin, Ty.write, StateT.run_bind, natural_write, ok_bind, Key.read_write,
      StateT.run_map, map_ok]
  | .sequence item length, depth + 1, within, rest => by
    have := length_writeNatural_pos 5
    simp only [Ty.write, List.length_append] at within
    simp only [Ty.readWithin, Ty.write, StateT.run_bind, List.append_assoc, natural_write,
      ok_bind, Ty.readWithin_write item depth (by omega), Size.read_write]
    rfl
  | .tuple items, depth + 1, within, rest
  | .variant items, depth + 1, within, rest => by
    have := length_writeNatural_pos 6; have := length_writeNatural_pos 7
    simp only [Ty.write, List.length_append, Ty.writeAll_eq] at within
    simp only [Ty.readWithin, Ty.write, StateT.run_bind, List.append_assoc, natural_write,
      ok_bind, Ty.writeAll_eq, StateT.run_map]
    rw [show writeNatural items.length ++ (items.flatMap Ty.write ++ rest) =
      writeList Ty.write items ++ rest by simp [writeList],
      list_write items
        (fun item member => Ty.readWithin_write item depth
          (by have := length_le_flatMap_of_mem (write := Ty.write) member; omega))
        (fun item _ => Ty.write_ne_nil item) rest]
    rfl
  | .parameter position arguments, depth + 1, _, rest => by
    simp only [Ty.readWithin, Ty.write, StateT.run_bind, List.append_assoc, natural_write,
      ok_bind]
    rw [list_write arguments (fun size _ rest => Size.read_write size rest)
      (fun size _ => Size.write_ne_nil size)]
    rfl
  | .handle kind sizes types, depth + 1, within, rest => by
    have := length_writeNatural_pos 9
    simp only [Ty.write, List.length_append, Ty.writeAll_eq] at within
    simp only [Ty.readWithin, Ty.write, StateT.run_bind, List.append_assoc, natural_write,
      ok_bind, Ty.writeAll_eq, Key.read_write]
    rw [list_write sizes (fun size _ rest => Size.read_write size rest)
      (fun size _ => Size.write_ne_nil size)]
    simp only [ok_bind]
    rw [show writeNatural types.length ++ (types.flatMap Ty.write ++ rest) =
      writeList Ty.write types ++ rest by simp [writeList],
      list_write types
        (fun item member => Ty.readWithin_write item depth
          (by have := length_le_flatMap_of_mem (write := Ty.write) member; omega))
        (fun item _ => Ty.write_ne_nil item) rest]
    rfl
termination_by type => sizeOf type
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)
    | (simp_wf; omega)

/-- A written type is read back from its bytes, followed by any bytes. -/
theorem Ty.read_write : ReadsBack Ty.read Ty.write := by
  intro type rest
  simp only [Ty.read, StateT.run_bind, StateT.run_get]
  exact Ty.readWithin_write type _ (by simp) rest

theorem Ty.write_injective : Function.Injective Ty.write := Ty.read_write.injective

end

end Quod.Datum
