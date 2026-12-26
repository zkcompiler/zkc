module

public import Demonstrandum.Bridge.World.Held
public import Demonstrandum.Statement.Published.Laws
import Demonstrandum.Bridge.World.Assembly

/-!
# The units of a deployment and its services

What a deployment means is the assembly of the units that a catalogue places at its uses
(`Catalogue.placed_of_assembly`), and its services are those that these units supply
(`Catalogue.services_of_assembly`).

- **Every service of every deployment remembers what it answered, and is free where it answered
  nothing** (`Catalogue.remembers_of_assembly`), where each service that a unit of the catalogue
  supplies does and is (`Catalogue.Remembers`). A library proves that once for each of its units.
- **An operation of a service is declared by the unit of some use** (`Catalogue.exists_declares`),
  and it is the operation that this unit declares (`Catalogue.declaration_eq`): the assembly is
  valid, so no two units declare one operation.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {catalogue : Catalogue} {v : Vocabulary} {a : Assembly v}

/-- **The services of a catalogue remember what they answered, and are free where they answered
nothing** (`World.Remembers`): each service that a unit supplies at a use, in whatever
vocabulary. -/
@[expose] def Catalogue.Remembers (catalogue : Catalogue) : Prop :=
  ∀ unit ∈ catalogue, ∀ use capacity placed, unit.meaning use capacity = some placed →
    ∀ (v : Vocabulary) (I : Interpretation v) (services : List (Ideal.Recipe I)),
      placed.services I = some services → ∀ service ∈ services, service.install.world.Remembers

namespace Catalogue

/-- A service of units placed is supplied by one of them. -/
theorem mem_allServices {I : Interpretation v} : {placed : List PlacedUnit} →
    {services : List (Ideal.Recipe I)} → PlacedUnit.allServices I placed = some services →
    ∀ service ∈ services, ∃ unit ∈ placed, ∃ here, unit.services I = some here ∧ service ∈ here
  | [], _, supplied, service, inside => by cases supplied; cases inside
  | unit :: rest, services, supplied, service, inside => by
    unfold PlacedUnit.allServices at supplied
    split at supplied
    · next here there first later =>
      cases supplied
      rcases List.mem_append.mp inside with of | of
      · exact ⟨unit, List.mem_cons_self, here, first, of⟩
      · obtain ⟨other, among, those, gives, found⟩ := mem_allServices later service of
        exact ⟨other, List.mem_cons_of_mem _ among, those, gives, found⟩
    · cases supplied

/-- A unit that is placed is what one of the uses supplies. -/
theorem mem_placed {capacity : Nat} : {uses : List UnitUse} → {placed : List PlacedUnit} →
    uses.mapM (catalogue.place capacity) = some placed →
    ∀ unit ∈ placed, ∃ use ∈ uses, catalogue.place capacity use = some unit
  | [], _, found, unit, inside => by cases found; cases inside
  | use :: rest, placed, found, unit, inside => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨first, here, others, later, rfl⟩ := found
    rcases List.mem_cons.mp inside with rfl | of
    · exact ⟨use, List.mem_cons_self, here⟩
    · obtain ⟨other, among, there⟩ := mem_placed later unit of
      exact ⟨other, List.mem_cons_of_mem _ among, there⟩

/-- What a use supplies is among the units that are placed. -/
theorem placed_mem {capacity : Nat} : {uses : List UnitUse} → {placed : List PlacedUnit} →
    uses.mapM (catalogue.place capacity) = some placed → {use : UnitUse} → {unit : PlacedUnit} →
    use ∈ uses → catalogue.place capacity use = some unit → unit ∈ placed
  | [], _, _, _, _, listed, _ => by cases listed
  | first :: rest, placed, found, use, unit, listed, places => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨here, supplies, others, later, rfl⟩ := found
    rcases List.mem_cons.mp listed with rfl | among
    · exact List.mem_cons.mpr (.inl (Option.some.inj (places.symm.trans supplies)))
    · exact List.mem_cons_of_mem _ (placed_mem later among places)

variable {choices : DeploymentChoices} {capacity : Nat}

/-- What a deployment means has the vocabulary and the services of the units that the catalogue
places at its uses. -/
theorem services_of_assembly (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {placed : List PlacedUnit} (here : choices.all.mapM (catalogue.place capacity) = some placed) :
    v = PlacedUnit.vocabulary placed ∧
      PlacedUnit.allServices a.library.interpretation placed = some a.services := by
  unfold assembly at means
  rw [here] at means
  dsimp only at means
  split at means
  · cases means
  · next made =>
    split at means <;> cases means
    unfold PlacedUnit.assembly? at made
    split at made
    · cases made
    · split at made
      · cases made
      · next services supplied =>
        cases made
        exact ⟨rfl, supplied⟩

/-- The services of what a deployment means remember, where those of the catalogue do. -/
theorem remembers_of_assembly (remembers : catalogue.Remembers)
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∀ service ∈ a.model.ideals, service.world.Remembers := by
  obtain ⟨placed, found, -⟩ := placed_of_assembly means
  have supplied := (services_of_assembly means found).2
  intro service inside
  obtain ⟨recipe, among, rfl⟩ := List.mem_map.mp inside
  obtain ⟨unit, there, here, supplies, one⟩ := mem_allServices supplied recipe among
  obtain ⟨use, -, means⟩ := mem_placed found unit there
  obtain ⟨entry, listed, meaning⟩ := Option.bind_eq_some_iff.mp means
  exact remembers entry (List.mem_of_find?_eq_some listed) use capacity unit meaning _ _ here
    supplies recipe one

/-- **An operation of a service is declared by the unit of some use.** -/
theorem exists_declares (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {key : OperationKey} (provided : key ∈ a.model.ideals.flatMap (·.provides)) :
    ∃ use ∈ choices.all, ∃ unit, catalogue.place capacity use = some unit ∧
      ∃ declaration ∈ unit.declarations.owned.operations, declaration.key = key := by
  obtain ⟨placed, found, -, declares⟩ := placed_of_assembly means
  obtain ⟨service, inside, provides⟩ := List.mem_flatMap.mp provided
  obtain ⟨port, one, rfl⟩ := List.mem_map.mp provides
  have routed := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Assembly.routes (valid_of_assembly means))).2 _
    (List.mem_map_of_mem (f := Ideal.service) inside)
  have owned := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routed).2 port one)).2
  obtain ⟨data, among, has⟩ := List.any_eq_true.mp owned
  obtain ⟨declaration, own, same⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp has).2
  rw [declares] at among
  obtain ⟨unit, there, rfl⟩ := List.mem_map.mp among
  obtain ⟨use, listed, places⟩ := mem_placed found unit there
  exact ⟨use, listed, unit, places, declaration, own, beq_iff_eq.mp same⟩

/-- **An operation is the one that a unit declares** under its key, where the key is that of an
operation of a unit. -/
theorem declaration_eq (means : catalogue.assembly choices capacity = some ⟨v, a⟩) {use : UnitUse}
    (listed : use ∈ choices.all) {unit : PlacedUnit}
    (places : catalogue.place capacity use = some unit) {declaration : OperationDecl}
    (own : declaration ∈ unit.declarations.owned.operations)
    {operation : Operation a.model.interpretation}
    (same : declaration.key = operation.declaration.key)
    (available : Ownership.available operation.declaration.key = true) :
    operation.declaration = declaration := by
  obtain ⟨placed, found, -, declares⟩ := placed_of_assembly means
  have among : unit.declarations ∈ a.library.declarations := by
    rw [declares]
    exact List.mem_map_of_mem (placed_mem found listed places)
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (valid_of_assembly means)).1).1
  simp only [Ownership.valid, Bool.and_eq_true] at valid
  have fits := List.all_eq_true.mp valid.1.1.1.1.2 _ among
  simp only [UnitData.fits, Bool.and_eq_true] at fits
  have inside : declaration ∈ unit.declarations.fragment.operations := by
    have ordered := beq_iff_eq.mp fits.1.2
    rw [← ordered] at own
    exact List.mem_of_mem_filter own
  have named : ∃ key, declaration.key = .declared key := by
    rw [← same] at available
    cases kind : declaration.key with
    | declared key => exact ⟨key, rfl⟩
    | ofKind => rw [kind] at available; cases available
  obtain ⟨key, named⟩ := named
  exact declaration_of_key declaration operation.declaration operation.naturals operation.types
    operation.admitted
    (Vocabulary.operationInScope?_of_check a.library.checked fits.1.1.1.1.2 inside named)
    (by simp [same])

end Catalogue

end

end Demonstrandum
