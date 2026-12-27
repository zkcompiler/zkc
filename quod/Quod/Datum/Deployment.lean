module

public import Quod.Datum.Unit

/-!
# A deployment as data

What an author chooses of a deployment (`DeploymentChoices`): the profile of the formats, how the
proof is carried, and the uses of units. A use has a key, so one unit can be used twice, where what
it declares and the name that it declares it as (`UnitData.name`) are under the key of the use, as
those of a tree are. Of what a unit leaves open a use names the implementation. A use stands where
its unit has its part (`UnitPart`):

- a line holds the use of its transport, so there is no line without a transport and no transport
  without a line;
- a commitment holds the kind of messages that it serves (`CommitmentUse`), and its key is the key
  of the kind. A kind is names and types and has no meaning of its own, so no unit declares one: the
  function that reads it has a meaning, and that is of the core or of a unit;
- a unit of the protocol itself is used under any other key.

A key names one use of the deployment, and the empty key none. Closing refuses two uses under one
key, uses whose units do not stand together beside the kinds (`UnitData.together`), and a profile of
formats that is not known (`formats`).

The closed deployment (`ClosedDeployment`) is the choices with the capacity of a block of coins and
the pin of each use (`Pin`), which fixes the content of the unit's version: the digest of what the
unit declares there and the digest of the unit's meaning. The pins follow from the choices and the
capacity. The capacity does not follow from the choices: it is that of the largest block of coins
that the verifier draws, and closing takes it as given. Any value of the type can be written.
Whether one is what closing its choices gives is a check (`Quod.Codec.Deployment`), since a pin is
taken over canonical bytes.
-/

namespace Quod.Datum

@[expose] public section

/-- What answers something that a unit leaves open. -/
inductive Implementation where
  /-- The implementation that is known by a name. -/
  | named (function : Key)
  deriving DecidableEq

/-- A use of a unit in a deployment. -/
structure UnitUse where
  key : Key
  unit : UnitName
  arguments : List Nat
  /-- What answers each thing that the unit leaves open, in the unit's order. -/
  implementations : List Implementation
  deriving DecidableEq

/-- **A commitment in a deployment, with the kind of messages that it serves.** -/
structure CommitmentUse where
  kind : KindDecl
  unit : UnitName
  arguments : List Nat
  /-- What answers each thing that the unit leaves open, in the unit's order. -/
  implementations : List Implementation
  deriving DecidableEq

/-- The use of the unit of a commitment, under the key of the kind. -/
def CommitmentUse.use (commitment : CommitmentUse) : UnitUse :=
  ⟨commitment.kind.key, commitment.unit, commitment.arguments, commitment.implementations⟩

/-- How a proof is carried and where the coins of the verifier come from. -/
inductive Carrier where
  /-- The proof is the transcript, given whole, and the verifier draws no coin. -/
  | transcript
  /-- The verifier hears the prover as it speaks. -/
  | channel
  /-- The line, at a purpose: a proof is chunks, and the use of a transport draws the coins. -/
  | line (purpose : List UInt8) (transport : UnitUse)
  deriving DecidableEq

/-- The profiles of formats that are known: one, in which the values of a type are written as its
unit writes them. No unit reads the number. -/
def formats : List Nat := [0]

/-- **What an author chooses of a deployment.** -/
structure DeploymentChoices where
  /-- The profile of the format of every value that is written as bytes. -/
  format : Nat
  carrier : Carrier
  /-- The commitments, each with the kind that it serves, in increasing order of the keys of the
  kinds. -/
  commitments : List CommitmentUse
  /-- The uses of the units of the protocol itself, in increasing order of their keys. -/
  uses : List UnitUse
  deriving DecidableEq

/-- What fixes the content of a unit's version at a use. -/
structure Pin where
  /-- The digest of what the unit declares at the use. -/
  declarations : DigestNumber
  /-- The digest of the unit's meaning, as the record of the unit has it. -/
  meaning : DigestNumber
  deriving DecidableEq

/-- **A closed deployment**: the choices, the capacity of a block of coins, and a pin for each
use, in the order of `DeploymentChoices.parts`. -/
structure ClosedDeployment where
  choices : DeploymentChoices
  capacity : Nat
  pins : List Pin
  deriving DecidableEq

/-- The use of the transport, where the proof is carried by a line. -/
def Carrier.transport? : Carrier → Option UnitUse
  | .line _ transport => some transport
  | _ => none

/-- **The kinds of messages of a deployment**: those that its commitments serve. -/
def DeploymentChoices.kinds (choices : DeploymentChoices) : List KindDecl :=
  choices.commitments.map (·.kind)

/-- Every use of a deployment with the part that its unit has there: the transport's first, then
the commitments', then the protocol's. -/
def DeploymentChoices.parts (choices : DeploymentChoices) : List (UnitPart × UnitUse) :=
  choices.carrier.transport?.toList.map (UnitPart.transport, ·) ++
    choices.commitments.map (UnitPart.commitment, ·.use) ++ choices.uses.map (UnitPart.protocol, ·)

/-- Every use of a deployment, in the order of `DeploymentChoices.parts`. -/
def DeploymentChoices.all (choices : DeploymentChoices) : List UnitUse :=
  choices.parts.map (·.2)

/-- Whether the keys of the uses are in order: those of the commitments in increasing order, those
of the protocol's units too, no two uses under one key, and none under the empty key. This is asked
of the choices alone, as a text gives them before a unit is looked up. Closing asks the order of the
kinds again, since every vocabulary is asked it (`UnitData.together`). -/
def DeploymentChoices.ordered (choices : DeploymentChoices) : Bool :=
  decide ((choices.kinds.map (·.key.code)).Pairwise (· < ·)) &&
    decide ((choices.uses.map (·.key.code)).Pairwise (· < ·)) &&
    decide (choices.all.map (·.key)).Nodup && choices.all.all (0 < ·.key.code)

/-- Whether a use stands where its unit has its part, answers what the unit leaves open and gives it
as many arguments as it names. -/
def UnitUse.fits (use : UnitUse) (record : UnitRecord) (part : UnitPart) : Bool :=
  record.part == part && use.implementations.length == record.opens.length &&
    use.arguments.length == record.settings.length

/-- The record of the unit of a use and what the unit declares there, at a list of records, a
capacity and the part of the deployment in which the use stands: none where the records do not have
the unit, where the use does not fit the record, and where the unit does not take the arguments. -/
def UnitUse.find (records : List UnitRecord) (capacity : Nat) (part : UnitPart) (use : UnitUse) :
    Option (UnitRecord × UnitData) :=
  (UnitRecord.find? records use.unit).bind fun record =>
    if use.fits record part then
      (record.declares use.key use.arguments capacity).map fun data => (record, data)
    else none

/-- What `UnitUse.find` gives of every use, in the order of `DeploymentChoices.parts`: none where it
gives none of one. -/
def DeploymentChoices.found (choices : DeploymentChoices) (records : List UnitRecord)
    (capacity : Nat) : Option (List (UnitRecord × UnitData)) :=
  choices.parts.mapM fun (part, use) => use.find records capacity part

/-- The names under which the uses count their classes of queries, at the records of their units in
the same order. -/
def DeploymentChoices.counted (choices : DeploymentChoices) (records : List UnitRecord) :
    List Key :=
  (choices.all.zip records).flatMap fun (use, record) => record.classes.map use.key.counted

end

end Quod.Datum
