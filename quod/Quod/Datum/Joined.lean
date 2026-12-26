module

public import Quod.Datum.Check.Vocabulary
public import Quod.Datum.Selection

/-!
# What units declare together

The units of a deployment declare one vocabulary together beside the kinds of its commitments
(`UnitData.vocabulary`): what each declares of its own, in increasing order of keys, as a vocabulary
is asked to be: each key below the next (`Quod.Datum.increasing`). So two units that declare one key
are refused by the check of what they declare together, in either order. An operation of a kind has
no place in that order, and the check refuses it where a unit declares it.

**Units stand together** beside some kinds (`UnitData.together`) where that vocabulary passes its
check, no two of them have one name, and each fits it (`UnitData.fits`): the fragment that a unit is
written over is a vocabulary, it has what the unit declares, in its order, each declaration of it is
declared together in the same words, and the unit declares no kind. So no unit says of another's
declaration what the other does not. A valid assembly asks the same of the units of its library,
where each declaration but a kind has one owner (`Demonstrandum.Ownership.valid_vocabulary`).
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

/-- **The vocabulary that units declare together beside some kinds**: what each declares of its own,
in increasing order of keys, and the kinds as they are given. -/
def UnitData.vocabulary (kinds : List KindDecl) (units : List UnitData) : Vocabulary where
  types := orderBy (·.key.code) (units.flatMap (·.owned.types))
  functions := orderBy (·.key.code) (units.flatMap (·.owned.functions))
  operations := orderBy (fun operation => (operation.key.listed?.map (·.code)).getD 0)
    (units.flatMap (·.owned.operations))
  kinds

/-- Whether entries stand in a list unchanged, each once and in the order of the list. -/
def inOrder {α : Type} [DecidableEq α] (part all : List α) : Bool :=
  all.filter part.contains == part

/-- **Whether a unit fits a vocabulary**: the fragment that the unit is written over passes the
check of a vocabulary, each declaration of it is the vocabulary's own at its key, what the unit
declares stands in it, in its order, and the unit declares no kind. -/
def UnitData.fits (whole : Vocabulary) (unit : UnitData) : Bool :=
  passed unit.fragment.check && whole.holds unit.fragment &&
    inOrder unit.owned.types unit.fragment.types &&
    inOrder unit.owned.functions unit.fragment.functions &&
    inOrder unit.owned.operations unit.fragment.operations &&
    unit.owned.kinds.isEmpty

/-- **Whether units stand together beside some kinds**: what they declare together passes the check of
a vocabulary, no two have one name, and each fits what they declare together. -/
def UnitData.together (kinds : List KindDecl) (units : List UnitData) : Bool :=
  passed (UnitData.vocabulary kinds units).check && decide (units.map (·.name.key)).Nodup &&
    units.all (UnitData.fits (UnitData.vocabulary kinds units))

end

public section

theorem insertBy_perm {α : Type} (number : α → Nat) (entry : α) : (entries : List α) →
    (insertBy number entry entries).Perm (entry :: entries)
  | [] => .refl _
  | first :: rest => by
    unfold insertBy
    split
    · exact .refl _
    · exact ((insertBy_perm number entry rest).cons first).trans (.swap ..)

/-- Ordering a list keeps its entries, each as often as it is there. -/
theorem orderBy_perm {α : Type} (number : α → Nat) : (entries : List α) →
    (orderBy number entries).Perm entries
  | [] => .refl _
  | first :: rest =>
    (insertBy_perm number first _).trans ((orderBy_perm number rest).cons first)

/-- Ordering a list changes no entry of it. -/
theorem mem_orderBy {α : Type} {number : α → Nat} {entry : α} {entries : List α} :
    entry ∈ orderBy number entries ↔ entry ∈ entries := (orderBy_perm number entries).mem_iff

end

end Quod.Datum
