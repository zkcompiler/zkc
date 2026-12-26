module

public import Quod.Datum.Deployment
public import Quod.Datum.Joined
public import Demonstrandum.Statement.Assembly
public import Demonstrandum.Statement.Supplied

/-!
# A catalogue of units, and what a deployment means

A catalogue (`Catalogue`) is a list of versions of units, each with its record and its meaning
(`CatalogueUnit`). The meaning is a function of a use and of the capacity of a block of coins: what
the unit supplies there (`PlacedUnit`), which is its declarations with the primitive types and the
functions among them, that its kinds are read by the functions that they name, its ideal services,
and, of a transport, which code is its verifier. What the meaning declares is what the record
declares (`CatalogueUnit.declared`), and its services are counted under the classes that the record
names (`CatalogueUnit.counted`).

**What a deployment means** is computed from its uses alone (`Catalogue.assembly`): the vocabulary
that the uses declare together, and the assembly over it. Its library has the uses' units at the
carriers that their primitive types give together (`SuppliedType.carriers`), its services are
theirs, and the draw of a coin type is the value at a uniform rank. No part of it is of one scheme.
It is none where a use names no unit of the catalogue, where a unit does not take its use, where the
units give no library (`Together`), or where the assembly is not valid, as where two services answer
one operation (`Assembly.valid`). It does not look at the part in which a use stands, nor at
what answers what a unit leaves open: that a use stands where its unit has its part is a check of
closing (`Quod.Datum.ClosedDeployment.closed`), which a published statement asks for beside the
meaning. What closing finds of the uses is what the units of that library declare
(`Catalogue.found_of_assembly`).

**Which verifier a deployment carries** (`Catalogue.carries`): over a line, one that the transport
makes at the purpose and the format of the deployment. A verifier made at another purpose, or with
no line, is not carried, though it may run at the same assembly.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- **What a unit supplies at a use.** It is given at the carriers of a whole deployment, and has of
them that they hold its primitive types at their keys. What it makes of the type at another key is a
part of its meaning, and nothing refuses it. -/
structure PlacedUnit where
  declarations : UnitData
  /-- The primitive types that the unit declares, each supplied. -/
  types : List SuppliedType := []
  typed : types.map (·.declaration) = declarations.owned.types := by rfl
  /-- The unit, at carriers that hold its types. -/
  spec : (carrier : Carriers) → (∀ type ∈ types, type.carrier = carrier type.key) →
    UnitSpec carrier
  specified : ∀ carrier held, (spec carrier held).declarations = declarations := by
    intros; rfl
  /-- In a vocabulary, that the kinds of the unit are read by the functions that they name there;
  none where the unit does not know them. -/
  aligned : (v : Vocabulary) → Option (PLift (∀ kind ∈ declarations.owned.kinds,
    ∀ declaration, v.functionInScope? kind.read = some declaration →
      ReaderAlignment kind declaration))
  /-- The ideal services of the unit, each found in the vocabulary; none where one is not there. -/
  services : {v : Vocabulary} → (I : Interpretation v) → Option (List (Ideal.Recipe I))
  /-- Whether code is the verifier that the unit makes, as a transport, of the programs of a scheme
  at a purpose and a format. A unit that is no transport makes none. -/
  carries : (purpose : List UInt8) → (format : Nat) → (verifier : Resolved) → Bool :=
    fun _ _ _ => false

/-- **A version of a unit with its meaning.** -/
structure CatalogueUnit where
  record : UnitRecord
  meaning : (use : UnitUse) → (capacity : Nat) → Option PlacedUnit
  /-- The meaning declares what the record declares. -/
  declared : ∀ use capacity placed, meaning use capacity = some placed →
    record.declares use.key use.arguments capacity = some placed.declarations
  /-- The services of the meaning are counted, each under one of the classes that the record names,
  in their order, at the key of the use. -/
  counted : ∀ use capacity placed, meaning use capacity = some placed →
    ∀ (v : Vocabulary) (I : Interpretation v) services, placed.services I = some services →
      (services.map fun service => service.install.service.charge) =
        record.classes.map use.key.counted

/-- A catalogue: versions of units, each with its meaning. -/
abbrev Catalogue := List CatalogueUnit

/-! ## Units placed together -/

namespace PlacedUnit

/-- The vocabulary that units placed declare together. -/
def vocabulary (placed : List PlacedUnit) : Vocabulary :=
  UnitData.vocabulary (placed.map (·.declarations))

/-- The primitive types of units placed, in their order. -/
def supplied (placed : List PlacedUnit) : List SuppliedType := placed.flatMap (·.types)

/-- A type that the vocabulary declares is supplied, and it is a coin type where it is ranked. -/
theorem supplied_of_declared {placed : List PlacedUnit} {declared : TypeDecl}
    (inside : declared ∈ (vocabulary placed).types) :
    ∃ type ∈ supplied placed, type.declaration = declared := by
  obtain ⟨data, here, owned⟩ := List.mem_flatMap.mp (mem_orderBy.mp inside)
  obtain ⟨unit, member, rfl⟩ := List.mem_map.mp here
  rw [← unit.typed] at owned
  obtain ⟨type, own, same⟩ := List.mem_map.mp owned
  exact ⟨type, List.mem_flatMap.mpr ⟨unit, member, own⟩, same⟩

/-- The units placed, each at carriers that hold the types of all. -/
def specs (carrier : Carriers) : (placed : List PlacedUnit) →
    (∀ type ∈ supplied placed, type.carrier = carrier type.key) → List (UnitSpec carrier)
  | [], _ => []
  | unit :: rest, held =>
    unit.spec carrier (fun type inside => held type (List.mem_append_left _ inside)) ::
      specs carrier rest fun type inside => held type (List.mem_append_right _ inside)

/-- The units placed at some carriers declare what they declare in the deployment. -/
theorem declarations_specs {carrier : Carriers} : (placed : List PlacedUnit) →
    (held : ∀ type ∈ supplied placed, type.carrier = carrier type.key) →
    (specs carrier placed held).map UnitSpec.declarations = placed.map (·.declarations)
  | [], _ => rfl
  | unit :: rest, _ => by
    rw [specs, List.map_cons, List.map_cons, unit.specified, declarations_specs rest]

/-- That the kinds of all the units placed are read by the functions that they name. -/
def allAligned (v : Vocabulary) : (placed : List PlacedUnit) →
    Option (PLift (∀ unit ∈ placed, ∀ kind ∈ unit.declarations.owned.kinds, ∀ declaration,
      v.functionInScope? kind.read = some declaration → ReaderAlignment kind declaration))
  | [] => some ⟨by simp⟩
  | unit :: rest =>
    match unit.aligned v, allAligned v rest with
    | some ⟨here⟩, some ⟨there⟩ => some ⟨by
        intro other inside
        rcases List.mem_cons.mp inside with rfl | later
        · exact here
        · exact there other later⟩
    | _, _ => none

/-- **What is asked of units placed together**: that no two supply one type, that what they declare
is a vocabulary, that its kinds are read, and that every function of it is supplied. This gives a
library. What closing asks of units beside, that each has a name of its own and fits what they
declare (`Quod.Datum.UnitData.together`), is asked of an assembly over it (`Assembly.valid`). -/
structure Together (placed : List PlacedUnit) : Prop where
  distinct : ((supplied placed).map (·.key)).Nodup
  checked : (vocabulary placed).check = .ok ()
  aligned : ∀ unit ∈ placed, ∀ kind ∈ unit.declarations.owned.kinds, ∀ declaration,
    (vocabulary placed).functionInScope? kind.read = some declaration →
      ReaderAlignment kind declaration
  whole : (FunctionMeanings.ofUnits ((specs (SuppliedType.carriers (supplied placed)) placed
    (SuppliedType.carriers_key _ distinct)).map UnitSpec.meanings)
      (vocabulary placed).functions).isSome = true

/-- Whether units placed together give a library. -/
def together? (placed : List PlacedUnit) : Option (PLift (Together placed)) :=
  match allAligned (vocabulary placed) placed with
  | none => none
  | some ⟨aligned⟩ =>
    if distinct : ((supplied placed).map (·.key)).Nodup then
      if checked : passed (vocabulary placed).check = true then
        if whole : (FunctionMeanings.ofUnits
            ((specs (SuppliedType.carriers (supplied placed)) placed
              (SuppliedType.carriers_key _ distinct)).map UnitSpec.meanings)
            (vocabulary placed).functions).isSome = true then
          some ⟨distinct, by revert checked; cases (vocabulary placed).check <;> simp [passed],
            aligned, whole⟩
        else none
      else none
    else none

/-- Units that are found to give a library do. -/
theorem Together.of_found {placed : List PlacedUnit}
    (found : (together? placed).isSome = true) : Together placed :=
  ((together? placed).get found).down

/-- Units that give a library, and know the readers of their kinds, are found to. -/
theorem together?_eq {placed : List PlacedUnit} (together : Together placed)
    (read : (allAligned (vocabulary placed) placed).isSome = true) :
    together? placed = some ⟨together⟩ := by
  unfold together?
  split
  · rename_i none
    rw [none] at read
    cases read
  · rw [dite_eq_left together.distinct,
      dite_eq_left (by rw [together.checked]; rfl), dite_eq_left together.whole]

/-- The library of units placed together. -/
def library {placed : List PlacedUnit} (together : Together placed) :
    Library (vocabulary placed) where
  checked := together.checked
  carrier := SuppliedType.carriers (supplied placed)
  inhabited := SuppliedType.inhabited_carriers (supplied placed)
  units := specs _ placed (SuppliedType.carriers_key _ together.distinct)
  equal := SuppliedType.equals (supplied placed)
  formats := SuppliedType.formats (supplied placed)
  ranks := SuppliedType.ranks (supplied placed)
  readers := by
    intro key kind declaration here found
    obtain ⟨data, inside, owned⟩ :=
      List.mem_flatMap.mp (mem_orderBy.mp (List.mem_of_find?_eq_some here))
    obtain ⟨unit, member, rfl⟩ := List.mem_map.mp inside
    exact together.aligned unit member kind owned declaration found
  supplied := together.whole

/-- The draws of the coin types of units placed: each the value at a uniform rank. -/
def sampling {placed : List PlacedUnit} (together : Together placed) :
    Sampling (library together).interpretation where
  primitive key coin := SuppliedType.draw (supplied placed) key (by
    unfold Vocabulary.coinType Vocabulary.type? at coin
    split at coin
    · rename_i declared found
      obtain ⟨type, inside, rfl⟩ := supplied_of_declared (List.mem_of_find?_eq_some found)
      have here : type.declaration.key = key := by simpa using List.find?_some found
      obtain rfl : type.key = key := here
      exact SuppliedType.isSome_ranks _ together.distinct type inside coin
    · exact absurd coin Bool.false_ne_true)

/-- Where no coin type is declared there is one family of draws. -/
theorem sampling_eq {placed : List PlacedUnit} (together : Together placed)
    (plain : ∀ key, (vocabulary placed).coinType key = false)
    (other : Sampling (library together).interpretation) : sampling together = other := by
  obtain ⟨draws⟩ := other
  exact congrArg Sampling.mk (funext fun key => funext fun coin =>
    absurd (coin.symm.trans (plain key)) Bool.true_eq_false_eq_False.elim)

/-- The services of all the units placed, in their order. -/
def allServices {v : Vocabulary} (I : Interpretation v) :
    List PlacedUnit → Option (List (Ideal.Recipe I))
  | [] => some []
  | unit :: rest =>
    match unit.services I, allServices I rest with
    | some here, some there => some (here ++ there)
    | _, _ => none

theorem allServices_cons {v : Vocabulary} {I : Interpretation v} {unit : PlacedUnit}
    {rest : List PlacedUnit} {here there : List (Ideal.Recipe I)}
    (first : unit.services I = some here) (others : allServices I rest = some there) :
    allServices I (unit :: rest) = some (here ++ there) := by
  rw [allServices, first, others]

/-- The assembly of units placed: their library, the draws of their types, and their services. -/
def assembly? (placed : List PlacedUnit) : Option (Assembly (vocabulary placed)) :=
  match together? placed with
  | none => none
  | some ⟨together⟩ =>
    match allServices (library together).interpretation placed with
    | none => none
    | some services => some ⟨library together, sampling together, services⟩

end PlacedUnit

/-! ## What a deployment means -/

namespace Catalogue

/-- The records of a catalogue. -/
def records (catalogue : Catalogue) : List UnitRecord := catalogue.map (·.record)

/-- What a use supplies: the meaning of the unit that it names, at the use. -/
def place (catalogue : Catalogue) (capacity : Nat) (use : UnitUse) : Option PlacedUnit :=
  (catalogue.find? (·.record.name = use.unit)).bind (·.meaning use capacity)

/-- **What a deployment means** at a capacity: a vocabulary, and a valid assembly over it. -/
def assembly (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat) :
    Option ((v : Vocabulary) × Assembly v) :=
  match choices.all.mapM (catalogue.place capacity) with
  | none => none
  | some placed =>
    match PlacedUnit.assembly? placed with
    | none => none
    | some assembly =>
      if assembly.valid = true then some ⟨PlacedUnit.vocabulary placed, assembly⟩ else none

/-- **What a deployment means, from what its uses supply**: the units placed, their library, the
draws of their types and their services, where these are valid. -/
theorem assembly_of_together {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {placed : List PlacedUnit}
    (here : choices.all.mapM (catalogue.place capacity) = some placed)
    (together : PlacedUnit.Together placed)
    (read : (PlacedUnit.allAligned (PlacedUnit.vocabulary placed) placed).isSome = true)
    {services : List (Ideal.Recipe (PlacedUnit.library together).interpretation)}
    (served : PlacedUnit.allServices (PlacedUnit.library together).interpretation placed =
      some services)
    {draws : Sampling (PlacedUnit.library together).interpretation}
    (drawn : PlacedUnit.sampling together = draws)
    (valid : (Assembly.mk (PlacedUnit.library together) draws services).valid = true) :
    catalogue.assembly choices capacity =
      some ⟨PlacedUnit.vocabulary placed, ⟨PlacedUnit.library together, draws, services⟩⟩ := by
  subst drawn
  have made : PlacedUnit.assembly? placed =
      some ⟨PlacedUnit.library together, PlacedUnit.sampling together, services⟩ := by
    unfold PlacedUnit.assembly?
    rw [PlacedUnit.together?_eq together read]
    change (match PlacedUnit.allServices (PlacedUnit.library together).interpretation placed with
      | none => none
      | some services => some (Assembly.mk (PlacedUnit.library together)
          (PlacedUnit.sampling together) services)) = _
    rw [served]
  simp only [assembly, here, made, valid, ite_true]

/-- **What a deployment means is a function of its uses in their order.** So it does not say in
which part of the deployment a use stands. -/
theorem assembly_of_all {catalogue : Catalogue} {first second : DeploymentChoices}
    (same : first.all = second.all) (capacity : Nat) :
    catalogue.assembly first capacity = catalogue.assembly second capacity := by
  rw [assembly, assembly, same]

/-- What a deployment means is a valid assembly. -/
theorem valid_of_assembly {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) : a.valid = true := by
  unfold assembly at means
  split at means
  · cases means
  · split at means
    · cases means
    · split at means
      · next valid =>
        cases means
        exact valid
      · cases means

/-- What a deployment means is over the vocabulary that its uses declare together, and the units of
its library declare what the uses supply. -/
theorem placed_of_assembly {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∃ placed, choices.all.mapM (catalogue.place capacity) = some placed ∧
      v = PlacedUnit.vocabulary placed ∧
      a.library.declarations = placed.map (·.declarations) := by
  unfold assembly at means
  split at means
  · cases means
  · rename_i placed here
    refine ⟨placed, here, ?_⟩
    split at means
    · cases means
    · rename_i made
      split at means <;> cases means
      unfold PlacedUnit.assembly? at made
      split at made
      · cases made
      · split at made <;> cases made
        exact ⟨rfl, PlacedUnit.declarations_specs placed _⟩

/-- What closing finds of a use is what the catalogue places there. -/
theorem found_place {catalogue : Catalogue} {use : UnitUse} {capacity : Nat} {part : UnitPart}
    {found : UnitRecord × UnitData} {placed : PlacedUnit}
    (finds : use.find catalogue.records capacity part = some found)
    (places : catalogue.place capacity use = some placed) : found.2 = placed.declarations := by
  obtain ⟨entry, here, means⟩ := Option.bind_eq_some_iff.mp places
  have record : UnitRecord.find? catalogue.records use.unit = some entry.record := by
    rw [UnitRecord.find?, records, List.find?_map]
    exact congrArg (Option.map _) here
  rw [UnitUse.find, record, Option.bind_some] at finds
  split at finds
  · obtain ⟨data, declares, rfl⟩ := Option.map_eq_some_iff.mp finds
    exact Option.some.inj (declares.symm.trans (entry.declared use capacity placed means))
  · cases finds

/-- What closing finds of the uses is what the catalogue places at them, in their order. -/
theorem found_placed {catalogue : Catalogue} {capacity : Nat} :
    (parts : List (UnitPart × UnitUse)) →
    {found : List (UnitRecord × UnitData)} → {placed : List PlacedUnit} →
    parts.mapM (fun (part, use) => use.find catalogue.records capacity part) = some found →
    (parts.map (·.2)).mapM (catalogue.place capacity) = some placed →
    found.map (·.2) = placed.map (·.declarations)
  | [], _, _, finds, places => by
    cases finds
    cases places
    rfl
  | (part, use) :: rest, _, _, finds, places => by
    simp only [List.map_cons, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at finds places
    obtain ⟨first, finds, others, later, same⟩ := finds
    obtain ⟨unit, places, units, after, equal⟩ := places
    cases same
    cases equal
    rw [List.map_cons, List.map_cons, found_place finds places, found_placed rest later after]

/-- **What closing finds of the uses is what the units of the library declare**, in their order. -/
theorem found_of_assembly {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {found : List (UnitRecord × UnitData)}
    (finds : choices.found catalogue.records capacity = some found) :
    found.map (·.2) = a.library.declarations := by
  obtain ⟨placed, places, -, declared⟩ := placed_of_assembly means
  rw [found_placed _ finds places, declared]

/-- **Whether a deployment carries a verifier**: it is over a line, and the verifier is one that its
transport makes at its purpose and format. The verifiers of a transcript and of a channel drop the
tag of a run, so none of them is carried. -/
def carries (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (verifier : Resolved) : Bool :=
  match choices.carrier with
  | .line purpose transport =>
    (catalogue.place capacity transport).any (·.carries purpose choices.format verifier)
  | .transcript | .channel => false

end Catalogue

end

end Demonstrandum
