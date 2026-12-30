module

public import Quod.Datum.Resolved
public import Quod.Codec.Def

/-!
# The canonical bytes of code in hand

Code in hand is a definition with its naturals, its families, what its interfaces' parameters
are bound to, and what fills its slots and its packages, each at its leading naturals: a
tree, with no digest in it. Its canonical bytes are the definition's, then the number of its
naturals, its families, its bindings, and each filler with its leading naturals, in order; a
package in hand alike. Code in hand is read back from its bytes (`Resolved.read_write`), so
two pieces of code in hand with the same bytes are the same code (`Resolved.write_injective`):
these bytes tell any two apart, a filler deep in the tree too.
-/

namespace Quod.Datum

open Bytes

@[expose] public section

mutual

/-- The pieces of code in hand. -/
def Resolved.pieces : Resolved → Pieces
  | .mk code naturals families interfaces slots packages =>
    code.pieces ++ .natural naturals ++ .listOf Ty.pieces families ++
      .listOf (.listOf OperationKey.pieces) interfaces ++
      .list (Resolved.piecesAll slots) ++ .list (ResolvedPackage.piecesAll packages)
termination_by structural code => code

/-- The pieces of the filler of each slot, with its leading naturals. -/
def Resolved.piecesAll : List (Resolved × List Size) → List Pieces
  | [] => []
  | (filler, leading) :: rest =>
    (filler.pieces ++ .listOf Size.pieces leading) :: Resolved.piecesAll rest
termination_by structural slots => slots

/-- The pieces of a package in hand. -/
def ResolvedPackage.pieces : ResolvedPackage → Pieces
  | .mk code naturals families interfaces slots packages =>
    code.pieces ++ .natural naturals ++ .listOf Ty.pieces families ++
      .listOf (.listOf OperationKey.pieces) interfaces ++
      .list (Resolved.piecesAll slots) ++ .list (ResolvedPackage.piecesAll packages)
termination_by structural code => code

/-- The pieces of the filler of each package, with its leading naturals. -/
def ResolvedPackage.piecesAll : List (ResolvedPackage × List Size) → List Pieces
  | [] => []
  | (filler, leading) :: rest =>
    (filler.pieces ++ .listOf Size.pieces leading) :: ResolvedPackage.piecesAll rest
termination_by structural packages => packages

end

/-- The canonical bytes of code in hand. -/
abbrev Resolved.write (code : Resolved) : List UInt8 := code.pieces.write

/-- The canonical bytes of a package in hand. -/
abbrev ResolvedPackage.write (code : ResolvedPackage) : List UInt8 := code.pieces.write

/-- A filler with its leading naturals, the filler read by `filler`. -/
def readFiller {α : Type} (filler : Reader α) : Reader (α × List Size) := do
  let read ← filler
  return (read, ← list Size.read)

mutual

/-- Code in hand that is nested at most `depth` deep. -/
def Resolved.readWithin : (depth : Nat) → Reader Resolved
  | 0 => throw .truncated
  | depth + 1 => do
    let code ← Def.read
    let naturals ← natural
    let families ← list Ty.read
    let interfaces ← list (list OperationKey.read)
    let slots ← list (readFiller (Resolved.readWithin depth))
    let packages ← list (readFiller (ResolvedPackage.readWithin depth))
    return .mk code naturals families interfaces slots packages

/-- A package in hand that is nested at most `depth` deep. -/
def ResolvedPackage.readWithin : (depth : Nat) → Reader ResolvedPackage
  | 0 => throw .truncated
  | depth + 1 => do
    let code ← Package.read
    let naturals ← natural
    let families ← list Ty.read
    let interfaces ← list (list OperationKey.read)
    let slots ← list (readFiller (Resolved.readWithin depth))
    let packages ← list (readFiller (ResolvedPackage.readWithin depth))
    return .mk code naturals families interfaces slots packages

end

/-- Code in hand. It is nested less deep than it has bytes. -/
def Resolved.read : Reader Resolved := do
  Resolved.readWithin (← get).length

/-- A package in hand. It is nested less deep than it has bytes. -/
def ResolvedPackage.read : Reader ResolvedPackage := do
  ResolvedPackage.readWithin (← get).length

end

/-! ## The bytes read back -/

public section

/-- The pieces of a filler with its leading naturals. -/
@[expose] def fillerPieces {α : Type} (item : α → Pieces) (slot : α × List Size) : Pieces :=
  item slot.1 ++ .listOf Size.pieces slot.2

theorem Resolved.piecesAll_eq (slots : List (Resolved × List Size)) :
    Resolved.piecesAll slots = slots.map (fillerPieces Resolved.pieces) := by
  induction slots with
  | nil => rfl
  | cons slot rest ih => rw [Resolved.piecesAll, ih, List.map_cons, fillerPieces]

theorem ResolvedPackage.piecesAll_eq (packages : List (ResolvedPackage × List Size)) :
    ResolvedPackage.piecesAll packages = packages.map (fillerPieces ResolvedPackage.pieces) := by
  induction packages with
  | nil => rfl
  | cons slot rest ih => rw [ResolvedPackage.piecesAll, ih, List.map_cons, fillerPieces]

theorem Resolved.write_ne_nil (code : Resolved) : code.write ≠ [] := by
  cases code; simp [Resolved.write, Resolved.pieces, Pieces.writes, Def.write_ne_nil]

theorem ResolvedPackage.write_ne_nil (code : ResolvedPackage) : code.write ≠ [] := by
  cases code; simp [ResolvedPackage.write, ResolvedPackage.pieces, Pieces.writes,
    Package.write_ne_nil]

theorem filler_ne_nil {α : Type} {item : α → Pieces} (nonempty : ∀ value, (item value).write ≠ [])
    (slot : α × List Size) : (fillerPieces item slot).write ≠ [] := by
  simp [fillerPieces, Pieces.writes, nonempty]

/-- A filler is read back where its reader reads it back. -/
theorem readFiller_write {α : Type} {filler : Reader α} {item : α → Pieces} (slot : α × List Size)
    (reads : ∀ rest, filler.run ((item slot.1).write ++ rest) = .ok (slot.1, rest))
    (rest : List UInt8) :
    (readFiller filler).run ((fillerPieces item slot).write ++ rest) = .ok (slot, rest) := by
  simp [readFiller, fillerPieces, Pieces.writes, StateT.run_bind, reads, ok_bind,
    list_readsBack Size.read_write Size.write_ne_nil]
  rfl

theorem length_filler_le {α : Type} (item : α → Pieces) (slot : α × List Size) :
    (item slot.1).write.length ≤ (fillerPieces item slot).write.length := by
  simp only [fillerPieces, Pieces.writes, List.length_append]
  omega

mutual

/-- Code in hand is read back from its bytes at any depth that its bytes are within. -/
theorem Resolved.readWithin_write : (code : Resolved) → (depth : Nat) →
    code.pieces.write.length ≤ depth → ∀ rest,
      (Resolved.readWithin depth).run (code.pieces.write ++ rest) = .ok (code, rest)
  | code, 0, within, _ =>
    absurd (List.length_pos_iff.mpr (Resolved.write_ne_nil code)) (Nat.not_lt.mpr within)
  | .mk code naturals families interfaces slots packages, depth + 1, within, rest => by
    have := List.length_pos_iff.mpr (Def.write_ne_nil code)
    simp only [Resolved.pieces, Resolved.piecesAll_eq, ResolvedPackage.piecesAll_eq, Pieces.writes,
      List.length_append, List.append_assoc] at within ⊢
    simp only [Resolved.readWithin, StateT.run_bind, Def.read_write, ok_bind, natural_write,
      list_readsBack Ty.read_write Ty.write_ne_nil,
      list_readsBack (list_readsBack OperationKey.read_write OperationKey.write_ne_nil)
        (writeList_ne_nil _)]
    rw [Pieces.list_write slots
        (fun slot member shorter rest => readFiller_write slot
          (Resolved.readWithin_write slot.1 depth
            (by have := length_filler_le Resolved.pieces slot; omega)) rest)
        (fun slot _ => filler_ne_nil Resolved.write_ne_nil slot) _]
    simp only [ok_bind]
    rw [Pieces.list_write packages
        (fun slot member shorter rest => readFiller_write slot
          (ResolvedPackage.readWithin_write slot.1 depth
            (by have := length_filler_le ResolvedPackage.pieces slot; omega)) rest)
        (fun slot _ => filler_ne_nil ResolvedPackage.write_ne_nil slot) _]
    rfl
termination_by code => sizeOf code
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem member
    obtain ⟨filler, leading⟩ := slot
    simp_wf
    simp only [Prod.mk.sizeOf_spec] at this
    omega

/-- A package in hand is read back from its bytes at any depth that its bytes are within. -/
theorem ResolvedPackage.readWithin_write : (code : ResolvedPackage) → (depth : Nat) →
    code.pieces.write.length ≤ depth → ∀ rest,
      (ResolvedPackage.readWithin depth).run (code.pieces.write ++ rest) = .ok (code, rest)
  | code, 0, within, _ =>
    absurd (List.length_pos_iff.mpr (ResolvedPackage.write_ne_nil code)) (Nat.not_lt.mpr within)
  | .mk code naturals families interfaces slots packages, depth + 1, within, rest => by
    have := List.length_pos_iff.mpr (Package.write_ne_nil code)
    simp only [ResolvedPackage.pieces, Resolved.piecesAll_eq, ResolvedPackage.piecesAll_eq,
      Pieces.writes, List.length_append, List.append_assoc] at within ⊢
    simp only [ResolvedPackage.readWithin, StateT.run_bind, Package.read_write, ok_bind,
      natural_write, list_readsBack Ty.read_write Ty.write_ne_nil,
      list_readsBack (list_readsBack OperationKey.read_write OperationKey.write_ne_nil)
        (writeList_ne_nil _)]
    rw [Pieces.list_write slots
        (fun slot member shorter rest => readFiller_write slot
          (Resolved.readWithin_write slot.1 depth
            (by have := length_filler_le Resolved.pieces slot; omega)) rest)
        (fun slot _ => filler_ne_nil Resolved.write_ne_nil slot) _]
    simp only [ok_bind]
    rw [Pieces.list_write packages
        (fun slot member shorter rest => readFiller_write slot
          (ResolvedPackage.readWithin_write slot.1 depth
            (by have := length_filler_le ResolvedPackage.pieces slot; omega)) rest)
        (fun slot _ => filler_ne_nil ResolvedPackage.write_ne_nil slot) _]
    rfl
termination_by code => sizeOf code
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem member
    obtain ⟨filler, leading⟩ := slot
    simp_wf
    simp only [Prod.mk.sizeOf_spec] at this
    omega

end

/-- Code in hand is read back from its bytes, followed by any bytes. -/
theorem Resolved.read_write : ReadsBack Resolved.read Resolved.write := by
  intro code rest
  simp only [Resolved.read, StateT.run_bind, StateT.run_get]
  exact Resolved.readWithin_write code _ (by simp) rest

/-- A package in hand is read back from its bytes, followed by any bytes. -/
theorem ResolvedPackage.read_write : ReadsBack ResolvedPackage.read ResolvedPackage.write := by
  intro code rest
  simp only [ResolvedPackage.read, StateT.run_bind, StateT.run_get]
  exact ResolvedPackage.readWithin_write code _ (by simp) rest

/-- Two pieces of code in hand with the same canonical bytes are the same code. -/
theorem Resolved.write_injective : Function.Injective Resolved.write :=
  Resolved.read_write.injective

theorem ResolvedPackage.write_injective : Function.Injective ResolvedPackage.write :=
  ResolvedPackage.read_write.injective

end

end Quod.Datum
