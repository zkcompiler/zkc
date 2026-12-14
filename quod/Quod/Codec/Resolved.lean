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

open Codec
open Bytes (writeNatural)

@[expose] public section

mutual

/-- The canonical bytes of code in hand. -/
def Resolved.write : Resolved → List UInt8
  | .mk code naturals families interfaces slots packages =>
    code.write ++ writeNatural naturals ++ writeList Ty.write families ++
      writeList (writeList OperationKey.write) interfaces ++
      writeNatural slots.length ++ Resolved.writeSlots slots ++
      writeNatural packages.length ++ ResolvedPackage.writeSlots packages
termination_by structural code => code

/-- The bytes of the fillers of slots, each with its leading naturals, without their count. -/
def Resolved.writeSlots : List (Resolved × List Size) → List UInt8
  | [] => []
  | (filler, leading) :: rest =>
    filler.write ++ writeList Size.write leading ++ Resolved.writeSlots rest
termination_by structural slots => slots

/-- The canonical bytes of a package in hand. -/
def ResolvedPackage.write : ResolvedPackage → List UInt8
  | .mk code naturals families interfaces slots packages =>
    code.write ++ writeNatural naturals ++ writeList Ty.write families ++
      writeList (writeList OperationKey.write) interfaces ++
      writeNatural slots.length ++ Resolved.writeSlots slots ++
      writeNatural packages.length ++ ResolvedPackage.writeSlots packages
termination_by structural code => code

/-- The bytes of the fillers of packages, each with its leading naturals, without their
count. -/
def ResolvedPackage.writeSlots : List (ResolvedPackage × List Size) → List UInt8
  | [] => []
  | (filler, leading) :: rest =>
    filler.write ++ writeList Size.write leading ++ ResolvedPackage.writeSlots rest
termination_by structural packages => packages

end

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

/-- The bytes of a filler with its leading naturals. -/
def writeFiller {α : Type} (write : α → List UInt8) (slot : α × List Size) : List UInt8 :=
  write slot.1 ++ writeList Size.write slot.2

theorem Resolved.writeSlots_eq (slots : List (Resolved × List Size)) :
    Resolved.writeSlots slots = slots.flatMap (writeFiller Resolved.write) := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    obtain ⟨filler, leading⟩ := slot; simp [Resolved.writeSlots, ih, writeFiller]

theorem ResolvedPackage.writeSlots_eq (packages : List (ResolvedPackage × List Size)) :
    ResolvedPackage.writeSlots packages = packages.flatMap (writeFiller ResolvedPackage.write) := by
  induction packages with
  | nil => rfl
  | cons slot rest ih =>
    obtain ⟨filler, leading⟩ := slot; simp [ResolvedPackage.writeSlots, ih, writeFiller]

theorem Resolved.write_ne_nil (code : Resolved) : code.write ≠ [] := by
  cases code; simp [Resolved.write, Def.write_ne_nil]

theorem ResolvedPackage.write_ne_nil (code : ResolvedPackage) : code.write ≠ [] := by
  cases code; simp [ResolvedPackage.write, Package.write_ne_nil]

theorem writeFiller_ne_nil {α : Type} {write : α → List UInt8}
    (nonempty : ∀ value, write value ≠ []) (slot : α × List Size) :
    writeFiller write slot ≠ [] := by
  simp [writeFiller, nonempty]

/-- A filler is read back where its reader reads it back. -/
theorem readFiller_write {α : Type} {filler : Reader α} {write : α → List UInt8}
    (slot : α × List Size) (reads : ∀ rest, filler.run (write slot.1 ++ rest) = .ok (slot.1, rest))
    (rest : List UInt8) :
    (readFiller filler).run (writeFiller write slot ++ rest) = .ok (slot, rest) := by
  simp [readFiller, writeFiller, StateT.run_bind, reads, ok_bind,
    list_readsBack Size.read_write Size.write_ne_nil]
  rfl

/-- The filler of a member of a list writes fewer bytes than the list. -/
theorem length_filler_le {α : Type} {write : α → List UInt8} {slot : α × List Size}
    {slots : List (α × List Size)} (member : slot ∈ slots) :
    (write slot.1).length ≤ (slots.flatMap (writeFiller write)).length := by
  have := length_le_flatMap_of_mem (write := writeFiller write) member
  simp only [writeFiller, List.length_append] at this
  omega

mutual

/-- Code in hand is read back from its bytes at any depth that its bytes are within. -/
theorem Resolved.readWithin_write : (code : Resolved) → (depth : Nat) →
    code.write.length ≤ depth → ∀ rest,
      (Resolved.readWithin depth).run (code.write ++ rest) = .ok (code, rest)
  | code, 0, within, _ => absurd within (by
      have := List.length_pos_iff.mpr (Resolved.write_ne_nil code); omega)
  | .mk code naturals families interfaces slots packages, depth + 1, within, rest => by
    have := length_writeNatural_pos naturals
    have := List.length_pos_iff.mpr (Def.write_ne_nil code)
    simp only [Resolved.write, List.length_append, Resolved.writeSlots_eq,
      ResolvedPackage.writeSlots_eq] at within
    simp only [Resolved.readWithin, Resolved.write, StateT.run_bind, List.append_assoc,
      Resolved.writeSlots_eq, ResolvedPackage.writeSlots_eq, Def.read_write, ok_bind,
      natural_write, list_readsBack Ty.read_write Ty.write_ne_nil,
      list_readsBack (list_readsBack OperationKey.read_write OperationKey.write_ne_nil)
        (writeList_ne_nil _)]
    rw [show writeNatural slots.length ++ (slots.flatMap (writeFiller Resolved.write) ++
        (writeNatural packages.length ++ (packages.flatMap (writeFiller ResolvedPackage.write) ++
          rest))) =
      writeList (writeFiller Resolved.write) slots ++ (writeList (writeFiller
        ResolvedPackage.write) packages ++ rest) by simp [writeList],
      list_write slots
        (fun slot member rest => readFiller_write slot
          (Resolved.readWithin_write slot.1 depth
            (by have := length_filler_le (write := Resolved.write) member; omega)) rest)
        (fun slot _ => writeFiller_ne_nil Resolved.write_ne_nil slot) _]
    simp only [ok_bind]
    rw [list_write packages
        (fun slot member rest => readFiller_write slot
          (ResolvedPackage.readWithin_write slot.1 depth
            (by have := length_filler_le (write := ResolvedPackage.write) member; omega)) rest)
        (fun slot _ => writeFiller_ne_nil ResolvedPackage.write_ne_nil slot) _]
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
    code.write.length ≤ depth → ∀ rest,
      (ResolvedPackage.readWithin depth).run (code.write ++ rest) = .ok (code, rest)
  | code, 0, within, _ => absurd within (by
      have := List.length_pos_iff.mpr (ResolvedPackage.write_ne_nil code); omega)
  | .mk code naturals families interfaces slots packages, depth + 1, within, rest => by
    have := length_writeNatural_pos naturals
    have := List.length_pos_iff.mpr (Package.write_ne_nil code)
    simp only [ResolvedPackage.write, List.length_append, Resolved.writeSlots_eq,
      ResolvedPackage.writeSlots_eq] at within
    simp only [ResolvedPackage.readWithin, ResolvedPackage.write, StateT.run_bind,
      List.append_assoc, Resolved.writeSlots_eq, ResolvedPackage.writeSlots_eq,
      Package.read_write, ok_bind, natural_write, list_readsBack Ty.read_write Ty.write_ne_nil,
      list_readsBack (list_readsBack OperationKey.read_write OperationKey.write_ne_nil)
        (writeList_ne_nil _)]
    rw [show writeNatural slots.length ++ (slots.flatMap (writeFiller Resolved.write) ++
        (writeNatural packages.length ++ (packages.flatMap (writeFiller ResolvedPackage.write) ++
          rest))) =
      writeList (writeFiller Resolved.write) slots ++ (writeList (writeFiller
        ResolvedPackage.write) packages ++ rest) by simp [writeList],
      list_write slots
        (fun slot member rest => readFiller_write slot
          (Resolved.readWithin_write slot.1 depth
            (by have := length_filler_le (write := Resolved.write) member; omega)) rest)
        (fun slot _ => writeFiller_ne_nil Resolved.write_ne_nil slot) _]
    simp only [ok_bind]
    rw [list_write packages
        (fun slot member rest => readFiller_write slot
          (ResolvedPackage.readWithin_write slot.1 depth
            (by have := length_filler_le (write := ResolvedPackage.write) member; omega)) rest)
        (fun slot _ => writeFiller_ne_nil ResolvedPackage.write_ne_nil slot) _]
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
