module

public import Demonstrandum.Bridge.World.Held
public import Demonstrandum.Statement.Published.Laws
public import Demonstrandum.Statement.Published.Scheme
import Demonstrandum.Bridge.World.Assembly

/-!
# The units of a deployment and its services

What a deployment means is the units that a catalogue places at its uses, together
(`Catalogue.exists_together`), so its services are those that these units supply. What is asked of
each unit (`PlacedUnit.Lawful`) gives, at every catalogue and every deployment:

- **Every service remembers what it answered, and is free where it answered nothing**
  (`Catalogue.remembers_of_assembly`), since no two operations of it ask its function at one input.
- **A verifier that a deployment carries asks the services alone** (`Catalogue.asks_services`): its
  transport's operations and what the checks of its commitments ask, each an operation that some
  unit of the deployment declares and answers.
- **A prover that a deployment makes asks** these services too, and beside them what the program that
  speaks asks, and nothing else (`Catalogue.asks_of_prover`): what the programs of a commitment ask
  is what its unit declares. This is of what makes provers beside the catalogue
  (`Demonstrandum.Provers`), and no statement reads it.
- **An operation of a service is declared by the unit of some use** (`Catalogue.exists_declares`),
  and it is the operation that this unit declares (`Catalogue.declaration_eq`): the assembly is
  valid, so no two units declare one operation.
- **The formats of the primitive types read back what they write and accept nothing else**
  (`Catalogue.formats_of_assembly`), at every format, since each supplied type does.
- **The classes that the services charge are the names that closing keeps apart**
  (`Catalogue.charges_of_assembly`), in the order of the uses: so no two services of a closed
  deployment count their queries under one name.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {catalogue : Catalogue} {v : Vocabulary} {a : Assembly v}

/-- **A service of which no two operations ask its function at one input remembers what it answered,
and is free where it answered nothing.** -/
theorem Ideal.Recipe.Apart.remembers {I : Interpretation v} :
    {recipe : Ideal.Recipe I} → recipe.Apart → recipe.install.world.Remembers
  | @Ideal.Recipe.oracle _ _ _ _ _ _ _ equal draw projection, apart =>
    letI := equal
    letI := draw
    projection.remembers apart

/-- A service of units placed is supplied by one of them. -/
theorem PlacedUnit.mem_allServices {I : Interpretation v} : {placed : List PlacedUnit} →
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
      · obtain ⟨other, among, those, gives, found⟩ := PlacedUnit.mem_allServices later service of
        exact ⟨other, List.mem_cons_of_mem _ among, those, gives, found⟩
    · cases supplied

/-- The services of a unit placed stand side by side among those of all. -/
theorem PlacedUnit.services_infix {I : Interpretation v} : {placed : List PlacedUnit} →
    {services : List (Ideal.Recipe I)} → PlacedUnit.allServices I placed = some services →
    ∀ unit ∈ placed, ∃ here, unit.services I = some here ∧ here <:+: services
  | [], _, _, unit, inside => by cases inside
  | first :: rest, services, supplied, unit, inside => by
    unfold PlacedUnit.allServices at supplied
    split at supplied
    · next here there own later =>
      cases supplied
      rcases List.mem_cons.mp inside with rfl | among
      · exact ⟨here, own, (List.prefix_append _ _).isInfix⟩
      · obtain ⟨those, gives, within⟩ := PlacedUnit.services_infix later unit among
        exact ⟨those, gives, within.trans (List.suffix_append _ _).isInfix⟩
    · cases supplied

/-- What a function gives of each item of a list is what it gives of some item. -/
private theorem mem_mapM_iff {α β : Type*} {f : α → Option β} {items : List α} {values : List β}
    (found : items.mapM f = some values) {value : β} :
    value ∈ values ↔ ∃ item ∈ items, f item = some value := by
  have each := List.mapM_eq_some_iff_forall₂.mp found
  clear found
  induction each with
  | nil => simp
  | cons first _ others => simp [first, others, eq_comm (a := value)]

namespace Catalogue

/-- The units placed are what the uses supply, and no other. -/
theorem mem_placed_iff {capacity : Nat} {uses : List UnitUse} {placed : List PlacedUnit}
    (found : uses.mapM (catalogue.place capacity) = some placed) {unit : PlacedUnit} :
    unit ∈ placed ↔ ∃ use ∈ uses, catalogue.place capacity use = some unit :=
  mem_mapM_iff found

/-- Each use of some that are placed is placed. -/
theorem exists_placed {capacity : Nat} {uses : List UnitUse} {placed : List PlacedUnit}
    (found : uses.mapM (catalogue.place capacity) = some placed) {use : UnitUse}
    (listed : use ∈ uses) : ∃ unit ∈ placed, catalogue.place capacity use = some unit := by
  have each := List.mapM_eq_some_iff_forall₂.mp found
  clear found
  induction each with
  | nil => cases listed
  | cons first _ others =>
    rcases List.mem_cons.mp listed with rfl | among
    · exact ⟨_, List.mem_cons_self, first⟩
    · obtain ⟨unit, inside, places⟩ := others among
      exact ⟨unit, List.mem_cons_of_mem _ inside, places⟩

variable {choices : DeploymentChoices} {capacity : Nat}

/-- **The services of what a deployment means remember what they answered, and are free where they
answered nothing.** -/
theorem remembers_of_assembly (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∀ service ∈ a.model.ideals, service.world.Remembers := by
  obtain ⟨placed, found, _, rfl, services, supplied, rfl⟩ := exists_together means
  intro service inside
  obtain ⟨recipe, among, rfl⟩ := List.mem_map.mp inside
  obtain ⟨unit, there, here, supplies, one⟩ := PlacedUnit.mem_allServices supplied recipe among
  obtain ⟨use, -, places⟩ := (mem_placed_iff found).mp there
  obtain ⟨_, -, lawful⟩ := lawful_of_place places
  exact (lawful.apart _ here supplies recipe one).remembers

/-- **The formats of what a deployment means read back what they write and accept nothing else**, at
every format. -/
theorem formats_of_assembly (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    (profile : Nat) : a.library.formats.readsBack profile ∧
      a.library.formats.canonical profile := by
  obtain ⟨_, -, _, rfl, _, -, rfl⟩ := exists_together means
  exact ⟨SuppliedType.formats_readsBack _ profile, SuppliedType.formats_canonical _ profile⟩

/-- **Every operation that a unit of a deployment declares is one of a service.** -/
theorem provided_of_assembly (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {use : UnitUse} (listed : use ∈ choices.all) {unit : PlacedUnit}
    (places : catalogue.place capacity use = some unit) {key : OperationKey}
    (declared : key ∈ unit.operations) : key ∈ a.model.ideals.flatMap (·.provides) := by
  obtain ⟨placed, found, _, rfl, services, supplied, rfl⟩ := exists_together means
  obtain ⟨here, supplies, within⟩ :=
    PlacedUnit.services_infix supplied unit ((mem_placed_iff found).mpr ⟨use, listed, places⟩)
  obtain ⟨_, -, lawful⟩ := lawful_of_place places
  obtain ⟨service, own, provides⟩ :=
    List.mem_flatMap.mp (lawful.provided _ here supplies key declared)
  exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (within.subset own), provides⟩

/-- **A verifier that a deployment carries asks the services alone.** -/
theorem asks_services (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {verifier : Resolved} (carried : catalogue.carries choices capacity verifier = true) :
    ∀ key ∈ verifier.signature.interface.keys, key ∈ a.model.ideals.flatMap (·.provides) := by
  intro key asked
  obtain ⟨programs, makes⟩ := carries_iff.mp carried
  unfold Catalogue.verifier at makes
  split at makes
  · next purpose transport over =>
    obtain ⟨placed, found, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨uses, commitments, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨wraps, transports, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨unit, places, transports⟩ := Option.bind_eq_some_iff.mp transports
    obtain ⟨_, -, lawful⟩ := lawful_of_place places
    rcases lawful.asks wraps transports _ uses _ _ _ _ makes key asked with
      own | ⟨use, inside, checked⟩
    · refine provided_of_assembly means ?_ places own
      simp [DeploymentChoices.all, DeploymentChoices.parts, over, Carrier.transport?]
    · obtain ⟨chosen, listed, gives⟩ := (mem_mapM_iff commitments).mp inside
      obtain ⟨-, -, unit, places, gives⟩ := of_useOf gives
      obtain ⟨_, -, lawful⟩ := lawful_of_place places
      refine provided_of_assembly means (use := chosen.use) ?_ places
        (lawful.checks _ _ _ _ _ gives key checked)
      simp only [DeploymentChoices.all, DeploymentChoices.parts, List.map_append, List.mem_append,
        List.map_map]
      exact .inl (.inr (List.mem_map.mpr ⟨chosen, listed, rfl⟩))
  · cases makes
  · cases makes

/-- An operation that a unit declares by its record, at a use of a deployment, is one of a service,
where the record is the one that the catalogue has under the name of the unit. -/
private theorem provided_of_declaredBy
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) {use : UnitUse}
    (listed : use ∈ choices.all) {record : UnitRecord}
    (named : UnitRecord.find? catalogue.records use.unit = some record) {key : OperationKey}
    (declared : DeclaredBy record use capacity key) :
    key ∈ a.model.ideals.flatMap (·.provides) := by
  obtain ⟨placed, found, -, -⟩ := exists_together means
  obtain ⟨unit, -, places⟩ := exists_placed found listed
  obtain ⟨other, here, lawful⟩ := lawful_of_place places
  have again : UnitRecord.find? catalogue.records use.unit = some other.record := by
    rw [UnitRecord.find?, records, List.find?_map]
    exact congrArg (Option.map _) here
  cases Option.some.inj (named.symm.trans again)
  obtain ⟨_, declares, own⟩ := declared
  rw [lawful.declared] at declares
  cases declares
  exact provided_of_assembly means listed places own

/-- **A prover that a deployment makes asks** the services and what the program that speaks asks,
and nothing else, where the units that make provers are those of the catalogue. -/
theorem asks_of_prover {provers : Provers} (beside : provers.Beside catalogue)
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) {signature : DescriptionSignature}
    {decision speaker made : Resolved}
    (makes : catalogue.prover provers choices capacity signature decision speaker = some made) :
    ∀ key ∈ made.signature.interface.keys, key ∈ a.model.ideals.flatMap (·.provides) ∨
      key ∈ speaker.signature.interface.keys := by
  intro key asked
  unfold Catalogue.prover at makes
  split at makes
  · next purpose transport over =>
    obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨uses, commitments, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨proves, transports, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨unit, places, transports⟩ := Option.bind_eq_some_iff.mp transports
    obtain ⟨entry, inside, named, lawful⟩ := Provers.lawful_of_place places
    rcases lawful.asks _ transports _ _ _ _ _ _ _ _ makes key asked with
      own | ⟨use, among, committed⟩ | spoken
    · refine .inl (provided_of_declaredBy means ?_ (named ▸ beside entry inside) own)
      simp [DeploymentChoices.all, DeploymentChoices.parts, over, Carrier.transport?]
    · obtain ⟨chosen, listed, gives⟩ := (mem_mapM_iff commitments).mp among
      obtain ⟨-, -, unit, places, commits⟩ := of_committingUseOf gives
      obtain ⟨entry, inside, named, lawful⟩ := Provers.lawful_of_place places
      refine .inl (provided_of_declaredBy means (use := chosen.use) ?_
        (named ▸ beside entry inside) (lawful.commits _ _ _ _ _ commits key committed))
      simp only [DeploymentChoices.all, DeploymentChoices.parts, List.map_append, List.mem_append,
        List.map_map]
      exact .inl (.inr (List.mem_map.mpr ⟨chosen, listed, rfl⟩))
    · exact .inr spoken
  · cases makes
  · cases makes

/-- The classes that the services of units placed charge, each unit at the names of the classes of
its record under the key of its use. -/
private theorem charges_of_placed {I : Interpretation v} : (parts : List (UnitPart × UnitUse)) →
    {found : List (UnitRecord × UnitData)} → {placed : List PlacedUnit} →
    {services : List (Ideal.Recipe I)} →
    parts.mapM (fun (part, use) => use.find catalogue.records capacity part) = some found →
    (parts.map (·.2)).mapM (catalogue.place capacity) = some placed →
    PlacedUnit.allServices I placed = some services →
      services.map (·.install.service.charge) =
        ((parts.map (·.2)).zip (found.map (·.1))).flatMap fun (use, record) =>
          record.classes.map use.key.counted
  | [], _, _, _, finds, places, served => by
    cases finds
    cases places
    cases served
    rfl
  | (part, use) :: rest, _, _, _, finds, places, served => by
    simp only [List.map_cons, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at finds places
    obtain ⟨_, finds, _, later, same⟩ := finds
    obtain ⟨_, places, _, after, equal⟩ := places
    cases same
    cases equal
    unfold PlacedUnit.allServices at served
    split at served
    · next here there own more =>
      cases served
      obtain ⟨entry, named, lawful⟩ := lawful_of_place places
      have record : UnitRecord.find? catalogue.records use.unit = some entry.record := by
        rw [UnitRecord.find?, records, List.find?_map]
        exact congrArg (Option.map _) named
      rw [UnitUse.find, record, Option.bind_some] at finds
      split at finds
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp finds
        simp only [List.map_append, List.map_cons, List.zip_cons_cons, List.flatMap_cons]
        rw [lawful.counted I _ own, charges_of_placed rest later after more]
      · cases finds
    · cases served

/-- **The classes that the services of a deployment charge are the names that closing keeps apart**:
those of the record of each unit, under the key of its use, in the order of the uses. -/
theorem charges_of_assembly (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {found : List (UnitRecord × UnitData)}
    (finds : choices.found catalogue.records capacity = some found) :
    a.model.ideals.map (·.service.charge) = choices.counted (found.map (·.1)) := by
  obtain ⟨placed, places, _, rfl, services, served, rfl⟩ := exists_together means
  have charged := charges_of_placed choices.parts finds places served
  simpa [Assembly.model, List.map_map, Function.comp_def, DeploymentChoices.counted,
    DeploymentChoices.all] using charged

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
  obtain ⟨use, listed, places⟩ := (mem_placed_iff found).mp there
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
    exact List.mem_map_of_mem ((mem_placed_iff found).mpr ⟨use, listed, places⟩)
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (valid_of_assembly means)).1).1
  simp only [Ownership.valid, Bool.and_eq_true] at valid
  have fits := List.all_eq_true.mp valid.1.1.1.2 _ among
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
