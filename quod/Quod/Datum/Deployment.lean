module

public import Quod.Datum.Unit

/-!
# A deployment as data

What an author chooses of a deployment (`DeploymentChoices`): the profile of the formats, how the
proof is carried, and the uses of units. A use has a key of its own, so one unit can be used twice.
Of what a unit leaves open a use names the implementation. A line holds the use of its transport,
so there is no line without a transport and no transport without a line.

The closed deployment (`ClosedDeployment`) is the choices with the capacity of a block of coins and
the pin of each use (`Pin`), which fixes the content of the unit's version: the digest of what the
unit declares there and the digest of the unit's meaning. The pins follow from the choices and the
capacity. The capacity does not follow from the choices: it is that of the largest block of coins
that the verifier draws, and closing takes it as given. Any value of the type can be written.
Whether one is what closing its choices gives is a check (`Quod.Codec.Deployment`), since a pin is
taken over canonical bytes.

A digest in a record is a natural below `2 ^ 256` (`DigestNumber`): the number of its 32 bytes, the
first byte highest.
-/

namespace Quod.Datum

@[expose] public section

/-- A digest as a number: that of its 32 bytes, the first byte highest. -/
abbrev DigestNumber := Fin (2 ^ 256)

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

/-- How a proof is carried and where the coins of the verifier come from. -/
inductive Carrier where
  /-- The proof is the transcript, given whole, and the verifier draws no coin. -/
  | transcript
  /-- The verifier hears the prover as it speaks. -/
  | channel
  /-- The line, at a purpose: a proof is chunks, and the use of a transport draws the coins. -/
  | line (purpose : List UInt8) (transport : UnitUse)
  deriving DecidableEq

/-- **What an author chooses of a deployment.** -/
structure DeploymentChoices where
  /-- The profile of the format of every value that is written as bytes. -/
  format : Nat
  carrier : Carrier
  /-- The uses beside the transport of a line, in increasing order of their keys. -/
  uses : List UnitUse
  deriving DecidableEq

/-- What fixes the content of a unit's version at a use. -/
structure Pin where
  /-- The digest of what the unit declares at the use. -/
  declarations : DigestNumber
  /-- The digest of the unit's meaning, as the record of the unit has it. -/
  meaning : Nat
  deriving DecidableEq

/-- **A closed deployment**: the choices, the capacity of a block of coins, and a pin for each
use, the transport's first. -/
structure ClosedDeployment where
  choices : DeploymentChoices
  capacity : Nat
  pins : List Pin
  deriving DecidableEq

/-- The use of the transport, where the proof is carried by a line. -/
def Carrier.transport? : Carrier → Option UnitUse
  | .line _ transport => some transport
  | _ => none

/-- Every use of a deployment, the transport's first. -/
def DeploymentChoices.all (choices : DeploymentChoices) : List UnitUse :=
  choices.carrier.transport?.toList ++ choices.uses

/-- Whether the keys of the uses are in order: those beside the transport in increasing order, and
the transport's none of them. -/
def DeploymentChoices.ordered (choices : DeploymentChoices) : Bool :=
  decide ((choices.uses.map (·.key.code)).Pairwise (· < ·)) &&
    choices.carrier.transport?.all fun transport =>
      !(choices.uses.map (·.key)).contains transport.key

/-- Whether a use answers what the unit leaves open and gives it as many arguments as it names, for
a part of the deployment. -/
def UnitUse.fits (use : UnitUse) (record : UnitRecord) (transport : Bool) : Bool :=
  use.implementations.length == record.opens.length &&
    use.arguments.length == record.settings.length &&
    (record.part == .transport) == transport

end

end Quod.Datum
