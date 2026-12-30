module

public import Quod.Datum.Vocabulary

/-!
# Units and their records

A unit has a name and a version (`UnitName`), and what it declares is data (`UnitData`).

One version of a unit has one record (`UnitRecord`): what a text names, what a deployment uses and
what a meaning is given to. It is data and holds no meaning. The meaning of a unit is a function of
Lean, and the record holds the digest of its term (`UnitRecord.meaning`), a literal. No theorem ties
the literal to the function: an audit compares the two in the environment. So a deployment that
holds the literal says which meaning it was made for.

What a version of a unit declares is a function of its use: the key of the use, the arguments that
the deployment gives and the capacity of the deployment's blocks of coins. The arguments have
names (`UnitRecord.settings`), in the order in which a deployment lists them. A record also says
which functions of the unit a text writes as operators (`UnitRecord.operators`). The names and the
operators serve a text alone and are in no bytes.

A digest in a record is a natural below `2 ^ 256` (`DigestNumber`): the number of its 32 bytes, the
first byte highest. As bytes it is those 32, with no length (`Quod.Codec.Deployment`).
-/

namespace Quod.Datum

@[expose] public section

/-- The name of a unit and its version. -/
structure UnitName where
  key : Key
  version : Nat
  deriving DecidableEq

/-- The fragment includes dependencies. Only the declarations in
`owned` are supplied by this unit. -/
structure UnitData where
  name : UnitName
  fragment : Vocabulary
  owned : Vocabulary
  deriving DecidableEq

/-- A digest as a number: that of its 32 bytes, the first byte highest. -/
abbrev DigestNumber := Fin (2 ^ 256)

/-- What a unit leaves open, for a deployment to answer by the name of an implementation. -/
inductive Opened where
  /-- A function from bytes and a length to that many bytes. -/
  | bytes
  deriving DecidableEq

/-- What a unit is for in a deployment. -/
inductive UnitPart where
  /-- It carries the proof and draws the coins of the verifier. -/
  | transport
  /-- It commits to the messages of a kind. -/
  | commitment
  /-- It declares what the protocol itself computes with or asks. -/
  | protocol
  deriving DecidableEq

/-- An operator that a text writes between two values and that a unit gives a function. -/
inductive UnitOperator where
  /-- `+`. -/
  | plus
  /-- `-`. -/
  | minus
  /-- `*`. -/
  | times
  /-- `^`. -/
  | power
  deriving DecidableEq

/-- **The record of a version of a unit.** -/
structure UnitRecord where
  name : UnitName
  part : UnitPart
  /-- What the unit leaves open, in the order in which a use answers it. -/
  opens : List Opened
  /-- The names of the arguments of a use, in order. -/
  settings : List Key
  /-- The operators of the unit, each with the function of the unit that it stands for. -/
  operators : List (UnitOperator × Key) := []
  /-- The classes of queries of a player that the unit counts. A deployment counts each under the
  key of the use. -/
  classes : List Key
  /-- What the unit declares at the key of a use, its arguments and the capacity of a block of
  coins; none where the unit does not take them. -/
  declares : (use : Key) → (arguments : List Nat) → (capacity : Nat) → Option UnitData
  /-- The digest of the meaning of the unit in Lean. -/
  meaning : DigestNumber

/-- The class under which a deployment counts the queries of a class of a unit: the key of the
use, a full stop and the class, as `line.queries`. -/
def Key.counted (use kind : Key) : Key :=
  .ofBytes ⟨use.bytes.data ++ ".".toUTF8.data ++ kind.bytes.data⟩

/-- The record of a version of a unit, by its name: the first, where two have it. -/
def UnitRecord.find? (records : List UnitRecord) (name : UnitName) : Option UnitRecord :=
  records.find? (·.name = name)

end

end Quod.Datum
