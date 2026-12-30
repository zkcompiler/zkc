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

open Bytes

@[expose] public section

/-! ## A size

A size is written as it is: the number of its terms and each term; a term as its coefficient,
the number of its atoms and each atom, and its exponent; an atom as its tag and its fields.
A size that is not in normal form has bytes too, and is read back from them: that a size is
in normal form is a rule of the check of what holds it. -/

mutual

/-- The pieces of a size. -/
def Size.pieces : Size → Pieces
  | .mk terms => .list (Term.piecesAll terms)
termination_by structural size => size

/-- The pieces of each of some terms. -/
def Term.piecesAll : List Term → List Pieces
  | [] => []
  | term :: rest => term.pieces :: Term.piecesAll rest
termination_by structural terms => terms

/-- The pieces of a term. -/
def Term.pieces : Term → Pieces
  | .mk coefficient atoms exponent =>
    .natural coefficient ++ .list (Atom.piecesAll atoms) ++ exponent.pieces
termination_by structural term => term

/-- The pieces of each of some atoms. -/
def Atom.piecesAll : List Atom → List Pieces
  | [] => []
  | atom :: rest => atom.pieces :: Atom.piecesAll rest
termination_by structural atoms => atoms

/-- The pieces of an atom. -/
def Atom.pieces : Atom → Pieces
  | .parameter position => .natural 0 ++ .natural position
  | .index depth => .natural 1 ++ .natural depth
  | .select values position => .natural 2 ++ .listOf .natural values ++ position.pieces
  | .sum body count => .natural 3 ++ body.pieces ++ count.pieces
termination_by structural atom => atom

end

/-- The canonical bytes of a size. -/
abbrev Size.write (size : Size) : List UInt8 := size.pieces.write

/-- The canonical bytes of a term. -/
abbrev Term.write (term : Term) : List UInt8 := term.pieces.write

/-- The canonical bytes of an atom. -/
abbrev Atom.write (atom : Atom) : List UInt8 := atom.pieces.write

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

/-- The pieces of a written type. -/
def Ty.pieces : Ty → Pieces
  | .bool => .natural 0
  | .nat => .natural 1
  | .bounded bound => .natural 2 ++ bound.pieces
  | .bytes => .natural 3
  | .primitive key => .natural 4 ++ key.pieces
  | .sequence item length => .natural 5 ++ item.pieces ++ length.pieces
  | .tuple items => .natural 6 ++ .list (Ty.piecesAll items)
  | .variant cases => .natural 7 ++ .list (Ty.piecesAll cases)
  | .parameter position arguments =>
    .natural 8 ++ .natural position ++ .listOf Size.pieces arguments
  | .handle kind sizes types =>
    .natural 9 ++ kind.pieces ++ .listOf Size.pieces sizes ++ .list (Ty.piecesAll types)
termination_by structural type => type

/-- The pieces of each of some types. -/
def Ty.piecesAll : List Ty → List Pieces
  | [] => []
  | type :: rest => type.pieces :: Ty.piecesAll rest
termination_by structural types => types

end

/-- The canonical bytes of a written type. -/
abbrev Ty.write (type : Ty) : List UInt8 := type.pieces.write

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

theorem Term.piecesAll_eq (terms : List Term) : Term.piecesAll terms = terms.map Term.pieces := by
  induction terms with
  | nil => rfl
  | cons term rest ih => rw [Term.piecesAll, ih, List.map_cons]

theorem Atom.piecesAll_eq (atoms : List Atom) : Atom.piecesAll atoms = atoms.map Atom.pieces := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih => rw [Atom.piecesAll, ih, List.map_cons]

theorem Ty.piecesAll_eq (types : List Ty) : Ty.piecesAll types = types.map Ty.pieces := by
  induction types with
  | nil => rfl
  | cons type rest ih => rw [Ty.piecesAll, ih, List.map_cons]

theorem Size.write_ne_nil (size : Size) : size.write ≠ [] := by
  cases size
  simp [Size.write, Size.pieces, Term.piecesAll_eq, Pieces.writes, writeList_ne_nil]

theorem Term.write_ne_nil (term : Term) : term.write ≠ [] := by
  cases term; simp [Term.write, Term.pieces, Pieces.writes, writeNatural_ne_nil]

theorem Atom.write_ne_nil (atom : Atom) : atom.write ≠ [] := by
  cases atom <;> simp [Atom.write, Atom.pieces, Pieces.writes, writeNatural_ne_nil]

theorem Ty.write_ne_nil (type : Ty) : type.write ≠ [] := by
  cases type <;> simp [Ty.write, Ty.pieces, Pieces.writes, writeNatural_ne_nil]

mutual

/-- A size is read back from its bytes at any depth that its bytes are within. -/
theorem Size.readWithin_write : (size : Size) → (depth : Nat) → size.pieces.write.length ≤ depth →
    ∀ rest, (Size.readWithin depth).run (size.pieces.write ++ rest) = .ok (size, rest)
  | size, 0, within, _ =>
    absurd (List.length_pos_iff.mpr (Size.write_ne_nil size)) (Nat.not_lt.mpr within)
  | .mk terms, depth + 1, within, rest => by
    simp only [Size.pieces, Term.piecesAll_eq, Pieces.writes] at within ⊢
    simp only [Size.readWithin, StateT.run_map]
    rw [Pieces.list_write terms
      (fun term member shorter => Term.readWith_write term depth (by omega))
      (fun term _ => Term.write_ne_nil term) rest]
    rfl
termination_by size => sizeOf size
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)

/-- A term is read back from its bytes where its bytes are within the depth of its sizes. -/
theorem Term.readWith_write : (term : Term) → (depth : Nat) → term.pieces.write.length ≤ depth →
    ∀ rest, (Term.readWith (Size.readWithin depth)).run (term.pieces.write ++ rest) =
      .ok (term, rest)
  | .mk coefficient atoms exponent, depth, within, rest => by
    simp only [Term.pieces, Atom.piecesAll_eq, Pieces.writes, List.length_append,
      List.append_assoc] at within ⊢
    simp only [Term.readWith, StateT.run_bind, natural_write, ok_bind]
    rw [Pieces.list_write atoms
      (fun atom member shorter => Atom.readWith_write atom depth (by omega))
      (fun atom _ => Atom.write_ne_nil atom) _]
    simp only [ok_bind, Size.readWithin_write exponent depth (by omega)]
    rfl
termination_by term => sizeOf term
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)
    | (simp_wf; omega)

/-- An atom is read back from its bytes where its bytes are within the depth of its sizes. -/
theorem Atom.readWith_write : (atom : Atom) → (depth : Nat) → atom.pieces.write.length ≤ depth →
    ∀ rest, (Atom.readWith (Size.readWithin depth)).run (atom.pieces.write ++ rest) =
      .ok (atom, rest)
  | .parameter _, depth, _, rest => by
    simp [Atom.readWith, Atom.pieces, Pieces.writes, StateT.run_bind, natural_write, ok_bind]; rfl
  | .index _, depth, _, rest => by
    simp [Atom.readWith, Atom.pieces, Pieces.writes, StateT.run_bind, natural_write, ok_bind]; rfl
  | .select values position, depth, within, rest => by
    simp only [Atom.pieces, Pieces.writes, List.length_append] at within
    simp only [Atom.readWith, Atom.pieces, Pieces.writes, StateT.run_bind, List.append_assoc,
      natural_write, ok_bind]
    rw [list_write values (fun value _ rest => natural_write value rest)
      (fun value _ => writeNatural_ne_nil value)]
    simp only [ok_bind, Size.readWithin_write position depth (by omega)]
    rfl
  | .sum body count, depth, within, rest => by
    simp only [Atom.pieces, Pieces.writes, List.length_append] at within
    simp only [Atom.readWith, Atom.pieces, Pieces.writes, StateT.run_bind, List.append_assoc,
      natural_write, ok_bind, Size.readWithin_write body depth (by omega),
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
theorem Ty.readWithin_write : (type : Ty) → (depth : Nat) → type.pieces.write.length ≤ depth →
    ∀ rest, (Ty.readWithin depth).run (type.pieces.write ++ rest) = .ok (type, rest)
  | type, 0, within, _ =>
    absurd (List.length_pos_iff.mpr (Ty.write_ne_nil type)) (Nat.not_lt.mpr within)
  | .bool, depth + 1, _, rest
  | .nat, depth + 1, _, rest
  | .bytes, depth + 1, _, rest => by
    simp [Ty.readWithin, Ty.pieces, Pieces.writes, StateT.run_bind, natural_write, ok_bind]; rfl
  | .bounded bound, depth + 1, _, rest => by
    simp [Ty.readWithin, Ty.pieces, Pieces.writes, StateT.run_bind, natural_write, ok_bind,
      Size.read_write, StateT.run_map, map_ok]
  | .primitive key, depth + 1, _, rest => by
    simp [Ty.readWithin, Ty.pieces, Pieces.writes, StateT.run_bind, natural_write, ok_bind,
      Key.read_write, StateT.run_map, map_ok]
  | .sequence item length, depth + 1, within, rest => by
    have := length_writeNatural_pos 5
    simp only [Ty.pieces, Pieces.writes, List.length_append] at within
    simp only [Ty.readWithin, Ty.pieces, Pieces.writes, StateT.run_bind, List.append_assoc,
      natural_write, ok_bind, Ty.readWithin_write item depth (by omega), Size.read_write]
    rfl
  | .tuple items, depth + 1, within, rest
  | .variant items, depth + 1, within, rest => by
    simp only [Ty.pieces, Ty.piecesAll_eq, Pieces.writes, List.length_append,
      List.append_assoc] at within ⊢
    simp only [Ty.readWithin, StateT.run_bind, natural_write, ok_bind, StateT.run_map]
    rw [Pieces.list_write items
      (fun item member shorter => Ty.readWithin_write item depth (by omega))
      (fun item _ => Ty.write_ne_nil item) rest]
    rfl
  | .parameter position arguments, depth + 1, _, rest => by
    simp only [Ty.readWithin, Ty.pieces, Pieces.writes, StateT.run_bind, List.append_assoc,
      natural_write, ok_bind]
    rw [list_write arguments (fun size _ rest => Size.read_write size rest)
      (fun size _ => Size.write_ne_nil size)]
    rfl
  | .handle kind sizes types, depth + 1, within, rest => by
    simp only [Ty.pieces, Ty.piecesAll_eq, Pieces.writes, List.length_append,
      List.append_assoc] at within ⊢
    simp only [Ty.readWithin, StateT.run_bind, natural_write, ok_bind, Key.read_write,
      list_readsBack Size.read_write Size.write_ne_nil]
    rw [Pieces.list_write types
      (fun item member shorter => Ty.readWithin_write item depth (by omega))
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
