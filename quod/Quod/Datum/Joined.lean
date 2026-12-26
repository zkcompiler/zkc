module

public import Quod.Datum.Check.Vocabulary
public import Quod.Datum.Selection

/-!
# What units declare together

The units of a deployment declare one vocabulary together (`UnitData.vocabulary`): what each
declares of its own, in increasing order of keys, as a vocabulary is asked to be: each key below the
next (`Quod.Datum.increasing`). So two units that declare one key are refused by the check of what
they declare together, in either order. An operation of a kind has no place in that order, and the
check refuses it where a unit declares it.
-/

namespace Quod.Datum

@[expose] public section

/-- An entry put into a list before the first entry whose number is not below its own. -/
def insertBy {α : Type} (number : α → Nat) (entry : α) : List α → List α
  | [] => [entry]
  | first :: rest =>
    if number entry ≤ number first then entry :: first :: rest
    else first :: insertBy number entry rest

/-- The entries of a list by the numbers of them, the lowest first. -/
def orderBy {α : Type} (number : α → Nat) (entries : List α) : List α :=
  entries.foldr (insertBy number) []

/-- **The vocabulary that units declare together**: what each declares of its own, in increasing
order of keys. -/
def UnitData.vocabulary (units : List UnitData) : Vocabulary where
  types := orderBy (·.key.code) (units.flatMap (·.owned.types))
  functions := orderBy (·.key.code) (units.flatMap (·.owned.functions))
  operations := orderBy (fun operation => (operation.key.listed?.map (·.code)).getD 0)
    (units.flatMap (·.owned.operations))
  kinds := orderBy (·.key.code) (units.flatMap (·.owned.kinds))

/-- Whether what units declare together passes the check of a vocabulary. -/
def UnitData.together (units : List UnitData) : Bool :=
  (UnitData.vocabulary units).check matches .ok _

end

public section

theorem mem_insertBy {α : Type} {number : α → Nat} {entry other : α} {entries : List α} :
    other ∈ insertBy number entry entries ↔ other = entry ∨ other ∈ entries := by
  induction entries with
  | nil => simp [insertBy]
  | cons first rest ih =>
    unfold insertBy
    split
    · simp
    · rw [List.mem_cons, ih, List.mem_cons, or_left_comm]

/-- Ordering a list changes no entry of it. -/
theorem mem_orderBy {α : Type} {number : α → Nat} {entry : α} {entries : List α} :
    entry ∈ orderBy number entries ↔ entry ∈ entries := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
    rw [orderBy, List.foldr_cons, mem_insertBy, List.mem_cons]
    exact or_congr Iff.rfl ih

end

end Quod.Datum
