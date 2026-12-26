module

public import QuodLibrary.Clear.Datum
public import Demonstrandum.Statement.Catalogue

/-!
# The payload in the clear in the catalogue

The meaning of the unit of the payload in the clear at a use of its record
(`QuodLibrary.Clear.record`). There the unit supplies no function and no service. To each kind with
no type parameter it is the payload as its own commitment (`QuodLibrary.Clear.commitmentUnit`),
whose check asks nothing.
-/

namespace QuodLibrary.Clear

open Quod.Datum Demonstrandum

@[expose] public section

/-- What the payload in the clear supplies at the key of a use. -/
def placed (key : Key) : PlacedUnit where
  declarations := declarations key
  spec _ _ := { declarations := declarations key, functions := () }
  services _ := some []
  commits format := commitmentUnit.code? key format []

/-- **The meaning of the unit** at a use. -/
def meaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [] => some (placed use.key)
  | _ => none

/-- The unit supplies the same at each use that it takes, but for the key. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    use.arguments = [] ∧ supplied = placed use.key := by
  unfold meaning at means
  split at means <;> cases means
  exact ⟨‹_›, rfl⟩

/-- The check asks nothing. -/
theorem asks_of_commits {format : Nat} {key : Key} {types : List TypeDecl}
    {functions : List FunctionDecl} {kind : KindDecl} {code : CommitmentCode}
    (gives : (placed key).commits format types functions kind = some code) :
    code.check.signature.interface.keys = [] := by
  simp only [placed, commitmentUnit] at gives
  split at gives <;> cases gives
  rfl

/-- The unit with its meaning. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  lawful use capacity supplied means := by
    obtain ⟨given, rfl⟩ := placed_of_meaning means
    exact {
      declared := by simp only [record, given]; rfl
      counted := by rintro _ _ _ ⟨⟩; rfl
      provided := by rintro _ _ _ - _ ⟨⟩
      apart := by rintro _ _ _ ⟨⟩ _ ⟨⟩
      checks := by
        intro _ _ _ _ _ gives _ asked
        rw [asks_of_commits gives] at asked
        cases asked }

end

end QuodLibrary.Clear
