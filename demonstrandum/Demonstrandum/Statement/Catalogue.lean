module

public import Quod.Datum.Deployment
public import Demonstrandum.Statement.Assembly

/-!
# A catalogue of units, and what a deployment means

A catalogue (`Catalogue`) is a list of versions of units, each with its record and its meaning
(`CatalogueUnit`). The meaning is a function of a use and of the capacity of a block of coins: what
the unit supplies there (`PlacedUnit`), which is its declarations with their functions, that its
kinds are read by the functions that they name, its ideal services, and, of a transport, which code
is its verifier. What the meaning declares is what the record declares (`CatalogueUnit.declared`),
and its services are counted under the classes that the record names (`CatalogueUnit.counted`).

**What a deployment means** is computed from its uses alone (`Catalogue.assembly`): the vocabulary
that the uses declare, in their order, and the assembly over it whose library has the uses' units
and whose services are theirs. No part of it is of one scheme. It is none where a use names no
unit of the catalogue, where a unit does not take its use, where the declarations together are no
vocabulary, or where the assembly is not valid, as where two services answer one operation
(`Assembly.valid`). It does not look at the part in which a use stands, nor at what answers what a
unit leaves open: that a use stands where its unit has its part is a check of closing
(`Quod.Datum.ClosedDeployment.closed`), which a published statement asks for beside the meaning.

**Which verifier a deployment carries** (`Catalogue.carries`): over a line, one that the transport
makes at the purpose and the format of the deployment. A verifier made at another purpose, or with
no line, is not carried, though it may run at the same assembly.

The units placed here open no type: every carrier is the type with one value, and a vocabulary
that declares a primitive type has no assembly.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The carriers of a vocabulary with no primitive type. -/
abbrev plainCarriers : Carriers := fun _ => Unit

/-- What a unit supplies at a use. -/
structure PlacedUnit where
  spec : UnitSpec plainCarriers
  /-- In a vocabulary, that the kinds of the unit are read by the functions that they name there;
  none where the unit does not know them. -/
  aligned : (v : Vocabulary) → Option (PLift (∀ kind ∈ spec.declarations.owned.kinds,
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
    record.declares use.key use.arguments capacity = some placed.spec.declarations
  /-- The services of the meaning are counted, each under one of the classes that the record names,
  in their order, at the key of the use. -/
  counted : ∀ use capacity placed, meaning use capacity = some placed →
    ∀ (v : Vocabulary) (I : Interpretation v) services, placed.services I = some services →
      (services.map fun service => service.install.service.charge) =
        record.classes.map use.key.counted

/-- A catalogue: versions of units, each with its meaning. -/
abbrev Catalogue := List CatalogueUnit

namespace Catalogue

/-- The records of a catalogue. -/
def records (catalogue : Catalogue) : List UnitRecord := catalogue.map (·.record)

/-- What a use supplies: the meaning of the unit that it names, at the use. -/
def place (catalogue : Catalogue) (capacity : Nat) (use : UnitUse) : Option PlacedUnit :=
  (catalogue.find? (·.record.name = use.unit)).bind (·.meaning use capacity)

/-- The vocabulary of units placed: what they declare, in their order. -/
def joined (placed : List PlacedUnit) : Vocabulary :=
  ⟨placed.flatMap (·.spec.declarations.owned.types),
    placed.flatMap (·.spec.declarations.owned.functions),
    placed.flatMap (·.spec.declarations.owned.operations),
    placed.flatMap (·.spec.declarations.owned.kinds)⟩

/-- That the kinds of all the units placed are read by the functions that they name. -/
def allAligned (v : Vocabulary) : (placed : List PlacedUnit) →
    Option (PLift (∀ unit ∈ placed, ∀ kind ∈ unit.spec.declarations.owned.kinds, ∀ declaration,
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

/-- The formats where no primitive type is declared: none of them is read. -/
def noFormats : Formats plainCarriers := ⟨fun _ _ _ => .empty, fun _ _ _ => none⟩

/-- The library of units placed. -/
def library? (placed : List PlacedUnit) : Option (Library (joined placed)) :=
  match allAligned (joined placed) placed with
  | none => none
  | some ⟨aligned⟩ =>
    if checked : passed (joined placed).check = true then
      if supplied : (FunctionMeanings.ofUnits ((placed.map (·.spec)).map UnitSpec.meanings)
          (joined placed).functions).isSome = true then some {
        checked := by revert checked; cases (joined placed).check <;> simp [passed]
        carrier := plainCarriers
        inhabited := fun _ => ⟨()⟩
        units := placed.map (·.spec)
        formats := noFormats
        readers := by
          intro key kind declaration here found
          obtain ⟨unit, inside, owned⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some here)
          exact aligned unit inside kind owned declaration found
        supplied := supplied }
      else none
    else none

/-- The services of all the units placed, in their order. -/
def allServices {v : Vocabulary} (I : Interpretation v) :
    List PlacedUnit → Option (List (Ideal.Recipe I))
  | [] => some []
  | unit :: rest =>
    match unit.services I, allServices I rest with
    | some here, some there => some (here ++ there)
    | _, _ => none

/-- The assembly of units placed: their library and their services. There is no primitive coin
type to draw. -/
def assembly? (placed : List PlacedUnit) : Option (Assembly (joined placed)) :=
  match library? placed with
  | none => none
  | some library =>
    if plain : (joined placed).types.isEmpty = true then
      match allServices library.interpretation placed with
      | none => none
      | some services => some ⟨library,
          ⟨fun key declared => absurd declared (by
            simp [Vocabulary.coinType, Vocabulary.type?, List.isEmpty_iff.mp plain])⟩, services⟩
    else none

/-- **What a deployment means** at a capacity: a vocabulary, and a valid assembly over it. -/
def assembly (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat) :
    Option ((v : Vocabulary) × Assembly v) :=
  match choices.all.mapM (catalogue.place capacity) with
  | none => none
  | some placed =>
    match assembly? placed with
    | none => none
    | some assembly => if assembly.valid = true then some ⟨joined placed, assembly⟩ else none

/-- What a deployment means, from what its uses supply: the assembly of the units placed, where it
is valid. -/
theorem assembly_of_valid {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {placed : List PlacedUnit}
    (found : choices.all.mapM (catalogue.place capacity) = some placed)
    {together : Assembly (joined placed)} (joins : assembly? placed = some together)
    (valid : together.valid = true) :
    catalogue.assembly choices capacity = some ⟨joined placed, together⟩ := by
  simp only [assembly, found, joins, valid, ite_true]

/-- **What a deployment means is a function of its uses in their order.** So it does not say in which
part of the deployment a use stands. -/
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

/-- **Whether a deployment carries a verifier**: it is over a line, and the verifier is one that its
transport makes at its purpose and format. The verifiers of a transcript and of a channel drop the
tag of a run, so none of them is carried. -/
def carries (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (verifier : Resolved) : Bool :=
  match choices.carrier with
  | .line purpose transport =>
    (catalogue.place capacity transport).any (·.carries purpose choices.format verifier)
  | .transcript | .channel => false

/-- What a catalogue places at a use declares what the record of the unit declares there. -/
theorem place_declared {catalogue : Catalogue} {capacity : Nat} {use : UnitUse}
    {placed : PlacedUnit} (found : catalogue.place capacity use = some placed) :
    ∃ record, UnitRecord.find? catalogue.records use.unit = some record ∧
      record.declares use.key use.arguments capacity = some placed.spec.declarations := by
  obtain ⟨unit, here, means⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨unit.record, ?_, unit.declared use capacity placed means⟩
  rw [UnitRecord.find?, records, List.find?_map, Option.map_eq_some_iff]
  exact ⟨unit, here, rfl⟩

end Catalogue

end

end Demonstrandum
