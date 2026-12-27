module

public import Demonstrandum.Statement.Catalogue.Verifier

/-!
# The prover that a deployment makes

A published statement goes through a catalogue: what a deployment means, and which verifiers it
carries. What makes a prover is no part of it. It stands beside a catalogue in a list of its own
(`Provers`), which has, for a version of a transport, what the transport makes of the program that
speaks (`Proves`). No statement of soundness or of completeness reads this list, and no record of a
unit has a digest of it, so a change of the list moves the digest of no unit and of no instance.

**Who reads the list.** The making of an instance reads it (`Demonstrandum.CheckedScheme.deployed`),
through the registry of a deployment at a catalogue (`Catalogue.registry`): a scheme is deployed
where its prover is made too, and where the transport draws each type of coin that the verifier asks
(`Proves.decodes`). Of a transport that is not in the list no prover is made, and no instance.

**What says which prover it is.** A statement of completeness names its prover by the digest of the
whole program (`Demonstrandum.Complete`), so whoever reads one reads the prover in hand, and not
this list.

**What is asked of what makes a prover** (`Proves.Lawful`), beside the record of the unit: a prover
speaks to nobody while it runs, and it asks what the unit declares, what the programs of the
commitments ask to commit and to present, and what the program that speaks asks. That the verifier
takes its proofs is not asked, since completeness is proved of each instance. Nor is it asked that a
transport draws the coins that it is said to draw. No published statement goes through that word;
where it is wrong, a scheme can have no instance, or one whose verifier takes no proof.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- **What a transport makes of the program that speaks**, given the commitment to each kind of
oracle message. -/
structure Proves where
  /-- The prover in a vocabulary, at the commitments, a purpose and a format, of the decision and of
  the program of the group that speaks, at the signature of the stage; none where the transport
  makes none of these. -/
  prover : (whole : Vocabulary) → (uses : List Use) → (purpose : List UInt8) → (format : Nat) →
    DescriptionSignature → (decision speaker : Resolved) → Option Resolved
  /-- Whether the transport draws a coin of a type, given the number of values of each primitive
  type. -/
  decodes : (Key → Option Nat) → GroundTy → Bool

/-- **What is asked of what makes a prover**, beside the record of its unit, at a use and a
capacity. -/
structure Proves.Lawful (proves : Proves) (record : UnitRecord) (use : UnitUse)
    (capacity : Nat) : Prop where
  /-- A prover performs no interaction: whoever runs it has nobody to run it with. -/
  alone : ∀ whole uses purpose format signature decision speaker made,
    proves.prover whole uses purpose format signature decision speaker = some made →
      ∀ key ∈ made.signature.interface.keys, Core.isInteraction key = false
  /-- It asks operations that the unit declares, what the programs of the commitments ask to commit
  and to present, and what the program that speaks asks, and no other. -/
  asks : ∀ whole uses purpose format signature decision speaker made,
    proves.prover whole uses purpose format signature decision speaker = some made →
      ∀ key ∈ made.signature.interface.keys,
        (∃ data, record.declares use.key use.arguments capacity = some data ∧
          key ∈ data.owned.operations.map (·.key)) ∨
        (∃ use ∈ uses, key ∈ use.code.commit.signature.interface.keys ∨
          key ∈ use.code.present.signature.interface.keys) ∨
        key ∈ speaker.signature.interface.keys

/-- **A version of a transport with what it makes of the program that speaks.** -/
structure ProvingUnit where
  /-- The record of the unit, which is the one that a catalogue has under its name. -/
  record : UnitRecord
  /-- What the unit makes at a use and a capacity; none where it does not take the use. -/
  proves : (use : UnitUse) → (capacity : Nat) → Option Proves
  /-- What it makes at a use is what is asked beside the record. -/
  lawful : ∀ use capacity made, proves use capacity = some made → made.Lawful record use capacity

/-- What makes provers, beside a catalogue: versions of transports, each with what it makes. -/
abbrev Provers := List ProvingUnit

/-- What makes the provers at a use: what the unit of its name makes there. -/
def Provers.place (provers : Provers) (capacity : Nat) (use : UnitUse) : Option Proves :=
  (provers.find? (·.record.name = use.unit)).bind (·.proves use capacity)

/-- What makes the provers at a use is what is asked beside the record of the unit of its name. -/
theorem Provers.lawful_of_place {provers : Provers} {capacity : Nat} {use : UnitUse}
    {proves : Proves} (places : provers.place capacity use = some proves) :
    ∃ entry ∈ provers, entry.record.name = use.unit ∧
      proves.Lawful entry.record use capacity := by
  obtain ⟨entry, here, makes⟩ := Option.bind_eq_some_iff.mp places
  have named := List.find?_some here
  exact ⟨entry, List.mem_of_find?_eq_some here, of_decide_eq_true named,
    entry.lawful use capacity proves makes⟩

/-- **The units of a list that makes provers are those of a catalogue**: the catalogue has under the
name of each the same record. -/
def Provers.Beside (provers : Provers) (catalogue : Catalogue) : Prop :=
  ∀ entry ∈ provers, UnitRecord.find? catalogue.records entry.record.name = some entry.record

namespace Catalogue

/-- **The prover that a deployment makes** of the decision and of the program that speaks, in the
place of its verifier. -/
def prover (catalogue : Catalogue) (provers : Provers) (choices : DeploymentChoices)
    (capacity : Nat) (signature : DescriptionSignature) (decision speaker : Resolved) :
    Option Resolved :=
  match choices.carrier with
  | .line purpose transport =>
    (choices.all.mapM (catalogue.place capacity)).bind fun placed =>
      let whole := PlacedUnit.vocabulary choices.kinds placed
      (catalogue.uses whole choices capacity).bind fun uses =>
        (provers.place capacity transport).bind fun proves =>
          proves.prover whole uses purpose choices.format signature decision speaker
  | .transcript | .channel => none

end Catalogue

/-- Whether a deployment draws a coin of a type, given the number of values of each primitive
type. -/
def Provers.decodes (provers : Provers) (choices : DeploymentChoices) (capacity : Nat)
    (sizes : Key → Option Nat) (type : GroundTy) : Bool :=
  match choices.carrier with
  | .line _ transport => (provers.place capacity transport).any (·.decodes sizes type)
  | .transcript | .channel => false

/-- **The registry of a deployment at a catalogue** and what makes provers beside it, through which
the statement of a goal reads a deployment (`Demonstrandum.Deployments`): one reader, which gives
what the deployment makes of the programs of a scheme, and reads nothing of the deployment that a
scheme says. It makes no program of a stage that a setup comes before: no transport takes the output
of a setup. -/
def Catalogue.registry (catalogue : Catalogue) (provers : Provers) (choices : DeploymentChoices)
    (capacity : Nat) (sizes : Key → Option Nat) : Deployments where
  readers := [{
    reads := fun _ => true
    verifier := fun _ _ context signature hearer decision =>
      if context.isEmpty then
        catalogue.verifier choices capacity (.ofStage signature hearer decision) else none
    prover := fun _ _ context signature decision speaker =>
      if context.isEmpty then
        catalogue.prover provers choices capacity signature decision speaker else none
    decodes := fun _ sizes type => provers.decodes choices capacity sizes type
    serves := fun _ _ => true }]
  sizes

end

public section

/-- **A prover that a deployment makes speaks to nobody**: nothing that it may ask is an
interaction. -/
theorem Catalogue.alone_of_prover {catalogue : Catalogue} {provers : Provers}
    {choices : DeploymentChoices} {capacity : Nat} {signature : DescriptionSignature}
    {decision speaker made : Resolved}
    (makes : catalogue.prover provers choices capacity signature decision speaker = some made) :
    ∀ key ∈ made.signature.interface.keys, Core.isInteraction key = false := by
  unfold Catalogue.prover at makes
  split at makes
  · obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨_, places, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨_, -, -, lawful⟩ := Provers.lawful_of_place places
    exact lawful.alone _ _ _ _ _ _ _ _ makes
  · cases makes
  · cases makes

end

end Demonstrandum
