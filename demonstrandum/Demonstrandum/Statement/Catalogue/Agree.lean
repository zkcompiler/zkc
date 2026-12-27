module

public import Demonstrandum.Statement.Catalogue.Verifier

/-!
# What a deployment means is of the units that it names

A use names a version of a unit, and a catalogue has a unit under each of some names. Two catalogues
**agree** at some uses where both have the same unit under the name of each, or neither has one
(`Catalogue.Agree`). Of a deployment nothing else of a catalogue matters. Two catalogues that agree
at its uses find the same for each of them (`Catalogue.Agree.found`), so they close it alike. They
give it one assembly (`Catalogue.Agree.assembly`), and make for it one verifier of the programs of a
scheme (`Catalogue.Agree.verifier`), so it carries the same verifiers at both
(`Catalogue.Agree.carries`).

So what is stated of a deployment at a catalogue can be stated at the units that it names, and be
read without the others.
-/

namespace Demonstrandum.Catalogue

open Quod.Datum

public section

/-- Two catalogues have the same unit under the name of each of some uses, or neither has one. -/
@[expose] def Agree (first second : Catalogue) (uses : List UnitUse) : Prop :=
  ∀ use ∈ uses, first.find? (·.record.name = use.unit) = second.find? (·.record.name = use.unit)

namespace Agree

variable {first second : Catalogue}

theorem symm {uses : List UnitUse} (agree : first.Agree second uses) : second.Agree first uses :=
  fun use inside => (agree use inside).symm

/-- Both place the same at a use. -/
theorem place {uses : List UnitUse} (agree : first.Agree second uses) (capacity : Nat)
    {use : UnitUse} (inside : use ∈ uses) :
    first.place capacity use = second.place capacity use := by
  rw [Catalogue.place, Catalogue.place, agree use inside]

/-- Both have the same record under the name of a use. -/
theorem record {uses : List UnitUse} (agree : first.Agree second uses) {use : UnitUse}
    (inside : use ∈ uses) :
    UnitRecord.find? first.records use.unit = UnitRecord.find? second.records use.unit := by
  rw [UnitRecord.find?, UnitRecord.find?, records, records, List.find?_map, List.find?_map]
  exact congrArg (Option.map _) (agree use inside)

/-- Two partial functions that give the same of each item of a list give the same of the list. -/
theorem mapM_eq {α β : Type*} {f g : α → Option β} : {items : List α} →
    (∀ item ∈ items, f item = g item) → items.mapM f = items.mapM g
  | [], _ => rfl
  | item :: _, same => by
    rw [List.mapM_cons, List.mapM_cons, same item List.mem_cons_self,
      mapM_eq fun other inside => same other (List.mem_cons_of_mem item inside)]

/-! ## At a deployment -/

variable {choices : DeploymentChoices} (agree : first.Agree second choices.all) (capacity : Nat)
include agree

/-- **Both find the same for the uses of the deployment**: the records of its units, and what the
units declare there. -/
theorem found :
    choices.found first.records capacity = choices.found second.records capacity :=
  mapM_eq fun (part, use) inside => by
    have there : use ∈ choices.all := List.mem_map.mpr ⟨_, inside, rfl⟩
    simp only [UnitUse.find, agree.record there]

/-- Both place the same units at its uses. -/
theorem placed :
    choices.all.mapM (first.place capacity) = choices.all.mapM (second.place capacity) :=
  mapM_eq fun _ inside => agree.place capacity inside

/-- **Both mean one assembly by the deployment.** -/
theorem assembly : first.assembly choices capacity = second.assembly choices capacity := by
  rw [Catalogue.assembly, Catalogue.assembly, agree.placed]

omit agree in
/-- The unit of each commitment of a deployment is one of its uses. -/
theorem commitment_mem {use : CommitmentUse} (inside : use ∈ choices.commitments) :
    use.use ∈ choices.all := by
  simp only [DeploymentChoices.all, DeploymentChoices.parts, List.map_append, List.map_map]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨use, inside, rfl⟩))

omit agree in
/-- The transport of a deployment over a line is one of its uses. -/
theorem transport_mem {purpose : List UInt8} {transport : UnitUse}
    (over : choices.carrier = .line purpose transport) : transport ∈ choices.all := by
  simp [DeploymentChoices.all, DeploymentChoices.parts, over, Carrier.transport?]

/-- Its commitments give the same uses at both. -/
theorem uses (whole : Vocabulary) :
    first.uses whole choices capacity = second.uses whole choices capacity :=
  mapM_eq fun use inside => by
    simp only [useOf, agree.place capacity (commitment_mem inside)]

/-- **Both make one verifier of the programs of a scheme.** -/
theorem verifier (programs : Programs) :
    first.verifier choices capacity programs = second.verifier choices capacity programs := by
  unfold Catalogue.verifier
  split
  · next over =>
    simp only [agree.placed, agree.uses, agree.place capacity (transport_mem over)]
  · rfl
  · rfl

/-- Both find the same programs in a verifier. -/
theorem inside (made : Resolved) :
    first.inside choices capacity made = second.inside choices capacity made := by
  unfold Catalogue.inside
  split
  · next over => simp only [agree.place capacity (transport_mem over)]
  · rfl
  · rfl

/-- **The deployment carries the same verifiers at both.** -/
theorem carries (made : Resolved) :
    first.carries choices capacity made = second.carries choices capacity made := by
  simp only [Catalogue.carries, agree.inside, agree.verifier]

end Agree

end

end Demonstrandum.Catalogue
