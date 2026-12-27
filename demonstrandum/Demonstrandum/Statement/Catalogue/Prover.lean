module

public import Demonstrandum.Statement.Catalogue.Agree

/-!
# The prover that a deployment makes

A published statement goes through a catalogue: what a deployment means, and which verifiers it
carries. What makes a prover is no part of it. It stands beside a catalogue in a list of its own
(`Provers`), which has, for a version of a unit, what a prover runs of it at a use (`PlacedProver`):
of a commitment the programs that commit and present, and of a transport what it makes of the
program that speaks (`Proves`). No statement of soundness or of completeness reads this list, and no
record of a unit has a digest of it, so a change of the list moves the digest of no unit and of no
instance.

**Who reads the list.** The making of an instance reads it (`Demonstrandum.CheckedScheme.deployed`),
through the deployment that a catalogue and this list give the choices of an author
(`Catalogue.deployment`): a scheme is deployed where its prover is made too, and where the transport
draws each type of coin that the verifier asks (`Proves.decodes`). Of a transport that is not in the
list no prover is made, and no instance, and so of a commitment (`Catalogue.committingUses`).

**What says which prover it is.** A statement of completeness names its prover by the digest of the
whole program (`Demonstrandum.Complete`), so whoever reads one reads the prover in hand, and not
this list.

**It is of the units that the deployment names**, as its verifier is. Two catalogues that agree at
the uses of a deployment, each with a list that has the same for these uses, make one prover for it
and draw the same coins (`Catalogue.Agree.prover`, `Provers.Agree.decodes`).

**What is asked of what a prover runs** (`PlacedProver.Lawful`), beside the record of the unit: the
programs of a commitment ask what the unit declares; a prover that a transport makes speaks to
nobody while it runs, and it asks what the unit declares, what the programs of the commitments ask
to commit and to present, and what the program that speaks asks. That the verifier takes its proofs
is not asked, since completeness is proved of each instance. Nor is it asked that a transport draws
the coins that it is said to draw. No published statement goes through that word; where it is wrong,
a scheme can have no instance, or one whose verifier takes no proof.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- **What a transport makes of the program that speaks**, given the commitment to each kind of
oracle message with what a prover runs of it. -/
structure Proves where
  /-- The prover in a vocabulary, at the commitments, a purpose and a format, of the decision and of
  the program of the group that speaks, at the signature of the stage; none where the transport
  makes none of these. -/
  prover : (whole : Vocabulary) → (uses : List CommittingUse) → (purpose : List UInt8) →
    (format : Nat) → DescriptionSignature → (decision speaker : Resolved) → Option Resolved
  /-- Whether the transport draws a coin of a type, given the number of values of each primitive
  type. -/
  decodes : (Key → Option Nat) → GroundTy → Bool

/-- **What a prover runs of a unit at a use**, beside what the unit supplies there
(`Demonstrandum.PlacedUnit`). -/
structure PlacedProver where
  /-- What a prover runs of the commitment that the unit is to a kind, in a format, from the types
  and the functions that the kind mentions; none where it does not serve the kind. A unit that is no
  commitment serves none. -/
  commits : (format : Nat) → (types : List TypeDecl) → (functions : List FunctionDecl) →
    KindDecl → Option CommittingCode := fun _ _ _ _ => none
  /-- What the unit makes, as a transport, of the program that speaks. A unit that is no transport
  makes none. -/
  proves : Option Proves := none

/-- The key is that of an operation that a unit declares at a use and a capacity, by its record. -/
def DeclaredBy (record : UnitRecord) (use : UnitUse) (capacity : Nat) (key : OperationKey) :
    Prop :=
  ∃ data, record.declares use.key use.arguments capacity = some data ∧
    key ∈ data.owned.operations.map (·.key)

/-- **What is asked of what a prover runs of a unit**, beside the record of the unit, at a use and a
capacity. -/
structure PlacedProver.Lawful (placed : PlacedProver) (record : UnitRecord) (use : UnitUse)
    (capacity : Nat) : Prop where
  /-- What a prover runs of a commitment asks operations that the unit declares, and no other. -/
  commits : ∀ format types functions kind code,
    placed.commits format types functions kind = some code →
      ∀ key ∈ code.commit.signature.interface.keys ++ code.present.signature.interface.keys,
        DeclaredBy record use capacity key := by
    intro _ _ _ _ _ gives
    cases gives
  /-- A prover that a transport makes performs no interaction: whoever runs it has nobody to run it
  with. -/
  alone : ∀ proves, placed.proves = some proves →
    ∀ whole uses purpose format signature decision speaker made,
      proves.prover whole uses purpose format signature decision speaker = some made →
        ∀ key ∈ made.signature.interface.keys, Core.isInteraction key = false := by
    intro _ transports
    cases transports
  /-- It asks operations that the unit declares, what the programs of the commitments ask to commit
  and to present, and what the program that speaks asks, and no other. -/
  asks : ∀ proves, placed.proves = some proves →
    ∀ whole uses purpose format signature decision speaker made,
      proves.prover whole uses purpose format signature decision speaker = some made →
        ∀ key ∈ made.signature.interface.keys, DeclaredBy record use capacity key ∨
          (∃ use ∈ uses, key ∈ use.committing.commit.signature.interface.keys ++
            use.committing.present.signature.interface.keys) ∨
          key ∈ speaker.signature.interface.keys := by
    intro _ transports
    cases transports

/-- **A version of a unit with what a prover runs of it.** -/
structure ProvingUnit where
  /-- The record of the unit, which is the one that a catalogue has under its name. -/
  record : UnitRecord
  /-- What a prover runs of the unit at a use and a capacity; none where it does not take the
  use. -/
  runs : (use : UnitUse) → (capacity : Nat) → Option PlacedProver
  /-- What a prover runs of it at a use is what is asked beside the record. -/
  lawful : ∀ use capacity placed, runs use capacity = some placed →
    placed.Lawful record use capacity

/-- What makes provers, beside a catalogue: versions of units, each with what a prover runs of
it. -/
abbrev Provers := List ProvingUnit

/-- What a prover runs at a use: what it runs of the unit of its name there. -/
def Provers.place (provers : Provers) (capacity : Nat) (use : UnitUse) : Option PlacedProver :=
  (provers.find? (·.record.name = use.unit)).bind (·.runs use capacity)

/-- What a prover runs at a use is what is asked beside the record of the unit of its name. -/
theorem Provers.lawful_of_place {provers : Provers} {capacity : Nat} {use : UnitUse}
    {placed : PlacedProver} (places : provers.place capacity use = some placed) :
    ∃ entry ∈ provers, entry.record.name = use.unit ∧
      placed.Lawful entry.record use capacity := by
  obtain ⟨entry, here, runs⟩ := Option.bind_eq_some_iff.mp places
  have named := List.find?_some here
  exact ⟨entry, List.mem_of_find?_eq_some here, of_decide_eq_true named,
    entry.lawful use capacity placed runs⟩

/-- **The units of a list that makes provers are those of a catalogue**: the catalogue has under the
name of each the same record. -/
def Provers.Beside (provers : Provers) (catalogue : Catalogue) : Prop :=
  ∀ entry ∈ provers, UnitRecord.find? catalogue.records entry.record.name = some entry.record

namespace Catalogue

/-- What a commitment gives a prover: the use that it gives a verifier (`Catalogue.useOf`), with
what a prover runs of the same unit at the same kind; none where that does not serve the kind beside
the code. -/
def committingUseOf (catalogue : Catalogue) (provers : Provers) (whole : Vocabulary)
    (format capacity : Nat) (chosen : CommitmentUse) : Option CommittingUse :=
  let needed := whole.mentioned [.kind chosen.kind.key]
  (catalogue.useOf whole format capacity chosen).bind fun use =>
    (provers.place capacity chosen.use).bind fun unit =>
      (unit.commits format needed.types needed.functions chosen.kind).bind fun committing =>
        if committing.serves use.code whole chosen.kind then some ⟨use, committing⟩ else none

/-- **The commitments of a deployment as a prover has them**, in its order. -/
def committingUses (catalogue : Catalogue) (provers : Provers) (whole : Vocabulary)
    (choices : DeploymentChoices) (capacity : Nat) : Option (List CommittingUse) :=
  choices.commitments.mapM (catalogue.committingUseOf provers whole choices.format capacity)

/-- **The prover that a deployment makes** of the decision and of the program that speaks, in the
place of its verifier. -/
def prover (catalogue : Catalogue) (provers : Provers) (choices : DeploymentChoices)
    (capacity : Nat) (signature : DescriptionSignature) (decision speaker : Resolved) :
    Option Resolved :=
  match choices.carrier with
  | .line purpose transport =>
    (choices.all.mapM (catalogue.place capacity)).bind fun placed =>
      let whole := PlacedUnit.vocabulary choices.kinds placed
      (catalogue.committingUses provers whole choices capacity).bind fun uses =>
        ((provers.place capacity transport).bind (·.proves)).bind fun proves =>
          proves.prover whole uses purpose choices.format signature decision speaker
  | .transcript | .channel => none

end Catalogue

/-- Whether a deployment draws a coin of a type, given the number of values of each primitive
type. -/
def Provers.decodes (provers : Provers) (choices : DeploymentChoices) (capacity : Nat)
    (sizes : Key → Option Nat) (type : GroundTy) : Bool :=
  match choices.carrier with
  | .line _ transport =>
    ((provers.place capacity transport).bind (·.proves)).any (·.decodes sizes type)
  | .transcript | .channel => false

/-- **The deployment that choices over a line mean** at a catalogue and what makes provers beside
it, as the statement of a goal reads one (`Demonstrandum.Deployment`), at a capacity and at the
number of values of each primitive type. These numbers are taken as they are given, and an instance
is made at those of the assembly that its choices mean (`Demonstrandum.CheckedScheme.deployedAt`).
The kinds that are committed to are those of the choices. It makes no program of a stage that a
setup comes before: no transport takes the output of a setup.

Where the choices give the transcript whole or are over a channel, it makes no program and draws no
coin, and it does not say that the two programs run together. A goal is stated there at
`Demonstrandum.Deployment.transcript` or at `Demonstrandum.Deployment.channel`, which use no
unit. -/
def Catalogue.deployment (catalogue : Catalogue) (provers : Provers) (choices : DeploymentChoices)
    (capacity : Nat) (sizes : Key → Option Nat) : Deployment where
  verifier context programs :=
    if context.isEmpty then catalogue.verifier choices capacity programs else none
  prover context signature decision speaker :=
    if context.isEmpty then catalogue.prover provers choices capacity signature decision speaker
    else none
  capacity := some capacity
  decodes := provers.decodes choices capacity sizes
  kinds := choices.kinds.map (·.key)

end

public section

namespace Catalogue

variable {catalogue : Catalogue} {provers : Provers} {choices : DeploymentChoices} {capacity : Nat}

/-- What a commitment gives a prover is the use that it gives a verifier, with what a prover runs of
the unit named at the kind, which serves the kind beside the code. -/
theorem of_committingUseOf {whole : Vocabulary} {format : Nat} {chosen : CommitmentUse}
    {use : CommittingUse}
    (gives : catalogue.committingUseOf provers whole format capacity chosen = some use) :
    catalogue.useOf whole format capacity chosen = some use.toUse ∧
      use.committing.serves use.code whole use.kind = true ∧ ∃ unit,
        provers.place capacity chosen.use = some unit ∧
          let needed := whole.mentioned [.kind use.kind.key]
          unit.commits format needed.types needed.functions use.kind = some use.committing := by
  unfold committingUseOf at gives
  obtain ⟨checked, uses, gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨unit, places, gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨committing, commits, serves⟩ := Option.bind_eq_some_iff.mp gives
  split at serves <;> cases serves
  have kind : checked.kind = chosen.kind := (of_useOf uses).1
  exact ⟨uses, kind ▸ ‹_›, unit, places, by dsimp only; rw [kind]; exact commits⟩

/-- **The uses that a prover has are those that the verifier of the same deployment has**, each with
what a prover runs of the commitment. -/
theorem uses_of_committingUses {whole : Vocabulary} {uses : List CommittingUse}
    (found : catalogue.committingUses provers whole choices capacity = some uses) :
    catalogue.uses whole choices capacity = some (checkedUses uses) := by
  refine List.mapM_eq_some_iff_forall₂.mpr ?_
  rw [checkedUses, List.forall₂_map_right_iff]
  exact (List.mapM_eq_some_iff_forall₂.mp found).imp fun _ _ gives => (of_committingUseOf gives).1

/-- **What a prover is given of the commitments of a deployment is of the form that the laws of a
prover take** (`Quod.Datum.committingUses`): the uses that the verifier of the same deployment has,
with a function of what the prover runs of each, which serves the kind beside the code. The keys of
the deployment are in order, as closing asks. -/
theorem runs_of_committingUses {whole : Vocabulary} {uses : List CommittingUse}
    (ordered : choices.ordered = true)
    (found : catalogue.committingUses provers whole choices capacity = some uses) :
    ∃ (checked : List Use) (runs : Use → CommittingCode),
      catalogue.uses whole choices capacity = some checked ∧
        uses = Quod.Datum.committingUses runs checked ∧
          ∀ use ∈ checked, (runs use).serves use.code whole use.kind = true := by
  have checked := uses_of_committingUses found
  have apart : (uses.map (·.kind.key)).Nodup := by
    simp only [DeploymentChoices.ordered, Bool.and_eq_true, decide_eq_true_eq] at ordered
    have below := ordered.1.1.1
    rw [← kinds_of_uses checked, checkedUses, List.map_map, List.map_map, List.pairwise_map]
      at below
    exact List.pairwise_map.mpr (below.imp fun less same =>
      Nat.ne_of_lt less (congrArg Key.code same))
  obtain ⟨runs, same⟩ := exists_committingUses apart
  refine ⟨_, runs, checked, same.symm, fun use member => ?_⟩
  have here : (⟨use, runs use⟩ : CommittingUse) ∈ uses :=
    same ▸ List.mem_map_of_mem (f := fun use => (⟨use, runs use⟩ : CommittingUse)) member
  obtain ⟨place, below, there⟩ := List.mem_iff_getElem.mp here
  obtain ⟨long, each⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp found)
  have gives := each place (long ▸ below) below
  rw [List.get_eq_getElem, List.get_eq_getElem, there] at gives
  exact (of_committingUseOf gives).2.1

/-- **A prover that a deployment makes speaks to nobody**: nothing that it may ask is an
interaction. -/
theorem alone_of_prover {signature : DescriptionSignature} {decision speaker made : Resolved}
    (makes : catalogue.prover provers choices capacity signature decision speaker = some made) :
    ∀ key ∈ made.signature.interface.keys, Core.isInteraction key = false := by
  unfold Catalogue.prover at makes
  split at makes
  · obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨_, transports, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨_, places, transports⟩ := Option.bind_eq_some_iff.mp transports
    obtain ⟨_, -, -, lawful⟩ := Provers.lawful_of_place places
    exact lawful.alone _ transports _ _ _ _ _ _ _ _ makes
  · cases makes
  · cases makes

end Catalogue

/-! ## Of the units that a deployment names -/

/-- Two lists have the same version under the name of each of some uses, or neither has one. -/
@[expose] def Provers.Agree (first second : Provers) (uses : List UnitUse) : Prop :=
  ∀ use ∈ uses, first.find? (·.record.name = use.unit) = second.find? (·.record.name = use.unit)

/-- A prover runs the same at a use by both. -/
theorem Provers.Agree.place {first second : Provers} {uses : List UnitUse}
    (agree : first.Agree second uses) (capacity : Nat) {use : UnitUse} (inside : use ∈ uses) :
    first.place capacity use = second.place capacity use := by
  rw [Provers.place, Provers.place, agree use inside]

section Agree

variable {first second : Catalogue} {provers others : Provers} {choices : DeploymentChoices}
  (agree : first.Agree second choices.all) (beside : provers.Agree others choices.all)
  (capacity : Nat)
include beside

/-- **Both draw the same coins at a deployment.** -/
theorem Provers.Agree.decodes (sizes : Key → Option Nat) (type : GroundTy) :
    provers.decodes choices capacity sizes type = others.decodes choices capacity sizes type := by
  unfold Provers.decodes
  split
  · next over => simp only [beside.place capacity (Catalogue.Agree.transport_mem over)]
  · rfl
  · rfl

include agree

/-- The commitments of a deployment give a prover the same uses at both. -/
theorem Catalogue.Agree.committingUses (whole : Vocabulary) :
    first.committingUses provers whole choices capacity =
      second.committingUses others whole choices capacity :=
  Catalogue.Agree.mapM_eq fun use inside => by
    have there := Catalogue.Agree.commitment_mem inside
    simp only [Catalogue.committingUseOf, Catalogue.useOf, agree.place capacity there,
      beside.place capacity there]

/-- **Both make one prover for a deployment** of the programs of a scheme. -/
theorem Catalogue.Agree.prover (signature : DescriptionSignature)
    (decision speaker : Resolved) :
    first.prover provers choices capacity signature decision speaker =
      second.prover others choices capacity signature decision speaker := by
  unfold Catalogue.prover
  split
  · next over =>
    simp only [agree.placed, agree.committingUses beside,
      beside.place capacity (Catalogue.Agree.transport_mem over)]
  · rfl
  · rfl

/-- **Both give choices one deployment.** -/
theorem Catalogue.Agree.deployment (sizes : Key → Option Nat) :
    first.deployment provers choices capacity sizes =
      second.deployment others choices capacity sizes := by
  have decoded := funext fun type => beside.decodes capacity sizes type
  simp only [Catalogue.deployment, agree.verifier, agree.prover beside, decoded]

end Agree

end

end Demonstrandum
