module

public import Quod.Datum.Commitment
public import Quod.Datum.Deployment
public import Quod.Datum.Joined
public import Demonstrandum.Statement.Assembly
public import Demonstrandum.Statement.Supplied
import Demonstrandum.Semantics.Function

/-!
# A catalogue of units, and what a deployment means

A catalogue (`Catalogue`) is a list of versions of units, each with its record and its meaning
(`CatalogueUnit`). The meaning is a function of a use and of the capacity of a block of coins: what
the unit supplies there (`PlacedUnit`). That is its declarations, with the primitive types and the
functions among them, its problems and its ideal services; of a commitment, the code that it is to a
kind; and of a transport, what it makes of the programs of a scheme (`Wraps`).

**What is asked of a unit** (`PlacedUnit.Lawful`) is asked of what it supplies at a use, beside its
record, and is proved once, where the unit is written. The meaning declares what the record
declares. Its services are counted under the classes that the record names, they answer what the
unit declares, and no two operations of one ask its function at one input. The check of a commitment
asks what its unit declares. A verifier that a transport makes asks that and what these checks ask,
the programs that it is made of are found in it, and no other purpose, format or list of checks
gives the same verifier. So what holds of the services and of the verifier of a deployment is proved
at every catalogue, whichever units it has (`Demonstrandum.Publication.Services`).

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

Which verifier and which prover a deployment makes of the programs of a scheme is in
`Demonstrandum.Statement.Catalogue.Verifier`.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- **What a transport makes of the programs of a scheme**, given the commitment to each kind of
oracle message. -/
structure Wraps where
  /-- The verifier in a vocabulary, at the commitments, a purpose and a format; none where the
  transport makes none of these programs. -/
  verifier : (whole : Vocabulary) → (uses : List Use) → (purpose : List UInt8) → (format : Nat) →
    Programs → Option Resolved
  /-- The prover in the same place, of the decision and of the program of the group that speaks, at
  the signature of the stage; none where the transport makes none of these. -/
  prover : (whole : Vocabulary) → (uses : List Use) → (purpose : List UInt8) → (format : Nat) →
    DescriptionSignature → (decision speaker : Resolved) → Option Resolved
  /-- Whether the transport draws a coin of a type, given the number of values of each primitive
  type. -/
  decodes : (Key → Option Nat) → GroundTy → Bool
  /-- The programs in a verifier that the transport makes. -/
  inside : Resolved → Option Programs

/-- **What a unit supplies at a use.** Its functions have their meanings at the carriers of a whole
deployment, of which the unit has that they hold its primitive types at their keys. What it makes of
the type at another key is a part of its meaning, and nothing refuses it. -/
structure PlacedUnit where
  declarations : UnitData
  /-- The primitive types that the unit declares, each supplied. -/
  types : List SuppliedType := []
  typed : types.map (·.declaration) = declarations.owned.types := by rfl
  /-- The meanings of the functions that the unit declares, at carriers that hold its types. -/
  functions : (carrier : Carriers) → (∀ type ∈ types, type.carrier = carrier type.key) →
    FunctionMeanings carrier declarations.owned.functions
  /-- The games of the problems that a claim may be reduced to, by key. -/
  problems : List (Key × Game) := []
  /-- The ideal services of the unit, each found in the vocabulary; none where one is not there. -/
  services : {v : Vocabulary} → (I : Interpretation v) → Option (List (Ideal.Recipe I))
  /-- The code of the commitment that the unit is to a kind, in a format, from the types and the
  functions that the kind mentions; none where it does not serve the kind. A unit that is no
  commitment serves none. -/
  commits : (format : Nat) → (types : List TypeDecl) → (functions : List FunctionDecl) →
    KindDecl → Option CommitmentCode := fun _ _ _ _ => none
  /-- What the unit makes, as a transport, of the programs of a scheme. A unit that is no transport
  makes nothing. -/
  wraps : Option Wraps := none

/-- **The unit of a library that a unit placed is**, at carriers that hold its types. It supplies no
reader of deployments: which verifier a deployment makes at a catalogue is what its transport makes
(`Wraps`), and is said nowhere beside. -/
def PlacedUnit.spec (placed : PlacedUnit) (carrier : Carriers)
    (held : ∀ type ∈ placed.types, type.carrier = carrier type.key) : UnitSpec carrier where
  declarations := placed.declarations
  functions := placed.functions carrier held
  problems := placed.problems

/-- The operations that a unit declares at a use. -/
def PlacedUnit.operations (placed : PlacedUnit) : List OperationKey :=
  placed.declarations.owned.operations.map (·.key)

/-- **What is asked of what a unit supplies at a use**, beside the record of the unit.

**What is not asked.** Of a verifier that a transport makes, it is not asked that it hashes the tag
of a run, that it reads the claim or the proof, or that it runs the programs that it is made of. Of
the prover that a transport makes (`Wraps.prover`) and of the coins that it draws (`Wraps.decodes`)
nothing is asked. No false statement about an instance follows where a transport lacks these, since
soundness and completeness are proved of the programs of each instance: a verifier that accepts
every claim is sound at no relation and no bound (`Instance.not_sound_of_accepts`). That a proof is
bound to the tag of its run is said by no statement, and is read off the transport. -/
structure PlacedUnit.Lawful (placed : PlacedUnit) (record : UnitRecord) (use : UnitUse)
    (capacity : Nat) : Prop where
  /-- It declares what the record declares. -/
  declared : record.declares use.key use.arguments capacity = some placed.declarations
  /-- Its services are counted, each under one of the classes that the record names, in their order,
  at the key of the use. -/
  counted : ∀ {v : Vocabulary} (I : Interpretation v) services, placed.services I = some services →
    (services.map fun service => service.install.service.charge) =
      record.classes.map use.key.counted
  /-- Its services answer every operation that it declares. -/
  provided : ∀ {v : Vocabulary} (I : Interpretation v) services, placed.services I = some services →
    ∀ key ∈ placed.operations, key ∈ services.flatMap (·.install.provides)
  /-- No two operations of one of its services ask the function of the service at one input. -/
  apart : ∀ {v : Vocabulary} (I : Interpretation v) services, placed.services I = some services →
    ∀ service ∈ services, service.Apart
  /-- The check of a commitment asks operations that the unit declares, and no other: not a hash
  that another unit of the deployment declares. -/
  checks : ∀ format types functions kind code,
    placed.commits format types functions kind = some code →
      ∀ key ∈ code.check.signature.interface.keys, key ∈ placed.operations := by
    intro _ _ _ _ _ gives
    cases gives
  /-- A verifier that a transport makes holds the programs that it is made of. -/
  kept : ∀ wraps, placed.wraps = some wraps → ∀ whole uses purpose format programs made,
    wraps.verifier whole uses purpose format programs = some made →
      wraps.inside made = some programs := by
    intro _ transports
    cases transports
  /-- It is made at one purpose, in one format and with one list of checks of commitments. -/
  told : ∀ wraps, placed.wraps = some wraps →
    ∀ whole uses purpose format programs whole' uses' purpose' format' programs' made,
      wraps.verifier whole uses purpose format programs = some made →
      wraps.verifier whole' uses' purpose' format' programs' = some made →
        purpose = purpose' ∧ format = format' ∧
          uses.map (·.code.check) = uses'.map (·.code.check) := by
    intro _ transports
    cases transports
  /-- It asks operations that the unit declares and what the checks of the commitments ask, and no
  other. -/
  asks : ∀ wraps, placed.wraps = some wraps → ∀ whole uses purpose format programs made,
    wraps.verifier whole uses purpose format programs = some made →
      ∀ key ∈ made.signature.interface.keys, key ∈ placed.operations ∨
        ∃ use ∈ uses, key ∈ use.code.check.signature.interface.keys := by
    intro _ transports
    cases transports

/-- **Of a unit of types and functions alone nothing is asked but what it declares**: it declares no
operation, has no service, and is no commitment and no transport. -/
theorem PlacedUnit.Lawful.of_functions {placed : PlacedUnit} {record : UnitRecord} {use : UnitUse}
    {capacity : Nat}
    (declared : record.declares use.key use.arguments capacity = some placed.declarations)
    (uncounted : record.classes = []) (silent : placed.operations = [])
    (unserved : ∀ {v : Vocabulary} (I : Interpretation v), placed.services I = some [])
    (commits : placed.commits = fun _ _ _ _ => none) (wraps : placed.wraps = none) :
    placed.Lawful record use capacity where
  declared := declared
  counted I _ served := by
    cases (unserved I).symm.trans served
    rw [uncounted]
    rfl
  provided _ _ _ _ inside := by
    rw [silent] at inside
    cases inside
  apart I _ served _ inside := by
    cases (unserved I).symm.trans served
    cases inside
  checks _ _ _ _ _ gives := by
    rw [commits] at gives
    cases gives
  kept _ transports := by
    rw [wraps] at transports
    cases transports
  told _ transports := by
    rw [wraps] at transports
    cases transports
  asks _ transports := by
    rw [wraps] at transports
    cases transports

/-- **A version of a unit with its meaning.** -/
structure CatalogueUnit where
  record : UnitRecord
  meaning : (use : UnitUse) → (capacity : Nat) → Option PlacedUnit
  /-- What the meaning supplies at a use is what is asked beside the record. -/
  lawful : ∀ use capacity placed, meaning use capacity = some placed →
    placed.Lawful record use capacity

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
    rw [specs, List.map_cons, List.map_cons, declarations_specs rest]
    rfl

/-- **What is asked of units placed together**: that no two supply one type, that what they declare
is a vocabulary, and that every function of it is supplied. This gives a library: that each kind is
read by the function that it names is a part of the check of a vocabulary. What closing asks of
units beside, that each has a name of its own and fits what they declare
(`Quod.Datum.UnitData.together`), is asked of an assembly over it (`Assembly.valid`). -/
structure Together (placed : List PlacedUnit) : Prop where
  distinct : ((supplied placed).map (·.key)).Nodup
  checked : (vocabulary placed).check = .ok ()
  whole : (FunctionMeanings.ofUnits ((specs (SuppliedType.carriers (supplied placed)) placed
    (SuppliedType.carriers_key _ distinct)).map UnitSpec.meanings)
      (vocabulary placed).functions).isSome = true

/-- Whether units placed together give a library. -/
def together? (placed : List PlacedUnit) : Option (PLift (Together placed)) :=
  if distinct : ((supplied placed).map (·.key)).Nodup then
    if checked : passed (vocabulary placed).check = true then
      if whole : (FunctionMeanings.ofUnits
          ((specs (SuppliedType.carriers (supplied placed)) placed
            (SuppliedType.carriers_key _ distinct)).map UnitSpec.meanings)
          (vocabulary placed).functions).isSome = true then
        some ⟨distinct, by revert checked; cases (vocabulary placed).check <;> simp [passed], whole⟩
      else none
    else none
  else none

/-- Units that are found to give a library do. -/
theorem Together.of_found {placed : List PlacedUnit}
    (found : (together? placed).isSome = true) : Together placed :=
  ((together? placed).get found).down

/-- Units that give a library are found to. -/
theorem together?_eq {placed : List PlacedUnit} (together : Together placed) :
    together? placed = some ⟨together⟩ := by
  unfold together?
  rw [dite_eq_left together.distinct,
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
  readers := by exact ReadersAligned.of_check together.checked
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

/-- What a use supplies is what is asked beside the record of the unit that it names. -/
theorem lawful_of_place {catalogue : Catalogue} {capacity : Nat} {use : UnitUse}
    {placed : PlacedUnit} (places : catalogue.place capacity use = some placed) :
    ∃ entry, catalogue.find? (·.record.name = use.unit) = some entry ∧
      placed.Lawful entry.record use capacity := by
  obtain ⟨entry, here, means⟩ := Option.bind_eq_some_iff.mp places
  exact ⟨entry, here, entry.lawful use capacity placed means⟩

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
    rw [PlacedUnit.together?_eq together]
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

/-- **What a deployment means is the units placed at its uses, together**: their library, the draws
of their types and their services. -/
theorem exists_together {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∃ placed, choices.all.mapM (catalogue.place capacity) = some placed ∧
      ∃ (together : PlacedUnit.Together placed) (same : PlacedUnit.vocabulary placed = v),
        ∃ services, PlacedUnit.allServices (PlacedUnit.library together).interpretation placed =
            some services ∧
          a = same ▸ (⟨PlacedUnit.library together, PlacedUnit.sampling together, services⟩ :
            Assembly (PlacedUnit.vocabulary placed)) := by
  unfold assembly at means
  split at means
  · cases means
  · next placed here =>
    split at means
    · cases means
    · next made =>
      split at means <;> cases means
      unfold PlacedUnit.assembly? at made
      split at made
      · cases made
      · next together _ =>
        split at made
        · cases made
        · next services supplied =>
          cases made
          exact ⟨placed, here, together, rfl, services, supplied, rfl⟩

/-- What a deployment means is over the vocabulary that its uses declare together, and the units of
its library declare what the uses supply. -/
theorem placed_of_assembly {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∃ placed, choices.all.mapM (catalogue.place capacity) = some placed ∧
      v = PlacedUnit.vocabulary placed ∧
      a.library.declarations = placed.map (·.declarations) := by
  obtain ⟨placed, here, _, rfl, _, -, rfl⟩ := exists_together means
  exact ⟨placed, here, rfl, PlacedUnit.declarations_specs placed _⟩

/-- What closing finds of a use is what the catalogue places there. -/
theorem found_place {catalogue : Catalogue} {use : UnitUse} {capacity : Nat} {part : UnitPart}
    {found : UnitRecord × UnitData} {placed : PlacedUnit}
    (finds : use.find catalogue.records capacity part = some found)
    (places : catalogue.place capacity use = some placed) : found.2 = placed.declarations := by
  obtain ⟨entry, here, lawful⟩ := lawful_of_place places
  have record : UnitRecord.find? catalogue.records use.unit = some entry.record := by
    rw [UnitRecord.find?, records, List.find?_map]
    exact congrArg (Option.map _) here
  rw [UnitUse.find, record, Option.bind_some] at finds
  split at finds
  · obtain ⟨data, declares, rfl⟩ := Option.map_eq_some_iff.mp finds
    exact Option.some.inj (declares.symm.trans lawful.declared)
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

end Catalogue

end

end Demonstrandum
