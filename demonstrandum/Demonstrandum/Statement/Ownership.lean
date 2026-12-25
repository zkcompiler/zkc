module

public import Quod.Datum.Selection
public import Demonstrandum.Game
public import Quod.Datum.Check.Code
public import Demonstrandum.Semantics.Spec.Cost
public import Demonstrandum.Semantics.Spec.Interpretation
public import Demonstrandum.Statement.Deployment

/-!
# Ownership in one checked vocabulary

A unit may mention another unit's declarations. Only the owner supplies the
meaning of a function. Check each fragment against the whole vocabulary and
require a unique owner of every declaration in the opposite direction.
The order in the vocabulary is authoritative.

A unit also supplies the readers of deployments that it knows (`UnitSpec.deploymentReaders`):
the line's unit supplies the reader of the line. The readers of a library are those of its
units in order (`Library.deploymentReaders`), and the registry of an assembly is read off them
(`Demonstrandum.Assembly.deployments`), as its model is read off what its units supply.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- All meanings of a unit refer to exactly its own declarations. -/
structure UnitSpec (carrier : Carriers) where
  declarations : UnitData
  functions : FunctionMeanings carrier declarations.owned.functions
  problems : List (Key × Game) := []
  /-- The readers of deployments that the unit supplies. -/
  deploymentReaders : List DeploymentReader := []

variable {carrier : Carriers} {v : Vocabulary}

def UnitSpec.meanings (unit : UnitSpec carrier) : Meanings carrier :=
  ⟨unit.declarations.owned.functions, unit.functions⟩

/-- Function calls in code keep their ordinary per-key counters, independent
of how requests to an ideal service are charged in a game. -/
def UnitSpec.counters (unit : UnitSpec carrier) : List Counted :=
  unit.declarations.owned.functions.map fun f => .function f.key

namespace Ownership

/-- A supplied list has no duplicates, omissions or extras. Its order
can differ from the order in the checked vocabulary. -/
def exactly {α : Type} [DecidableEq α] (expected supplied : List α) : Bool :=
  decide supplied.Nodup && expected.all supplied.contains && supplied.all expected.contains

/-- Owned declarations may depend on the rest of a fragment. They must
occur unchanged, exactly once and in its checked order. -/
def inOrder {α : Type} [DecidableEq α] (part all : List α) : Bool :=
  all.filter part.contains == part

def fits (whole : Vocabulary) (unit : UnitData) : Bool :=
  passed unit.fragment.check && whole.holds unit.fragment &&
    inOrder unit.owned.types unit.fragment.types &&
    inOrder unit.owned.functions unit.fragment.functions &&
    inOrder unit.owned.operations unit.fragment.operations &&
    inOrder unit.owned.kinds unit.fragment.kinds

def valid (whole : Vocabulary) (units : List UnitData) : Bool :=
  passed whole.check && decide (units.map (·.name.key)).Nodup &&
  units.all (fits whole) &&
  exactly (whole.types.map (·.key)) (units.flatMap fun u => u.owned.types.map (·.key)) &&
  exactly (whole.functions.map (·.key)) (units.flatMap fun u => u.owned.functions.map (·.key)) &&
  exactly (whole.operations.map (·.key)) (units.flatMap fun u => u.owned.operations.map (·.key)) &&
  exactly (whole.kinds.map (·.key)) (units.flatMap fun u => u.owned.kinds.map (·.key))

/-- Require the actual owner at this version. A dependency is insufficient. -/
def owns (units : List UnitData) (port : PortName) : Bool :=
  units.any fun unit => unit.name == port.owner &&
    unit.owned.operations.any (fun d => d.key == port.operation)

/-- Core communication, sampling and all kind operations have fixed routes. -/
def available : OperationKey → Bool
  | .ofKind .. => false
  | .declared k => (Core.vocabulary.operation? (.declared k)).isNone

def service (units : List UnitData) (s : ServiceName) : Bool :=
  !s.ports.isEmpty && available (.declared s.charge) &&
    s.ports.all fun port => available port.operation && owns units port

/-- A name denotes one state, each class has one counter, and no operation
can be routed by two services or by two ports of the same service. -/
def routes (units : List UnitData) (services : List ServiceName) : Bool :=
  decide (services.map (·.instanceName)).Nodup &&
    decide (services.map (·.charge)).Nodup &&
    decide (services.flatMap (·.operations)).Nodup && services.all (service units)

end Ownership

/-- A library fixes the common carriers, all unit definitions and the
formats used by the core. The only source of functions is the unit list. -/
structure Library (v : Vocabulary) where
  checked : v.check = .ok ()
  carrier : Carriers
  inhabited : ∀ key, Nonempty (carrier key)
  units : List (UnitSpec carrier)
  /-- Whether two values of a primitive type are equal is decided; any two decisions agree. -/
  equal : (key : Key) → DecidableEq (carrier key) := by intro key; infer_instance
  formats : Formats carrier
  /-- The primitive types whose values are counted. -/
  ranks : Ranks carrier := Ranks.none carrier
  readers : ReadersAligned v
  supplied : (FunctionMeanings.ofUnits (units.map UnitSpec.meanings) v.functions).isSome = true

def Library.interpretation (library : Library v) : Interpretation v where
  checked := library.checked
  carrier := library.carrier
  inhabited := library.inhabited
  functions := (FunctionMeanings.ofUnits (library.units.map UnitSpec.meanings) v.functions).get
    library.supplied
  equal := library.equal
  formats := library.formats
  ranks := library.ranks
  readers := library.readers

def Library.declarations (library : Library v) : List UnitData :=
  library.units.map UnitSpec.declarations

/-- The readers of deployments that the units of a library supply, unit by unit in order. -/
def Library.deploymentReaders (library : Library v) : List DeploymentReader :=
  library.units.flatMap UnitSpec.deploymentReaders

end

end Demonstrandum
