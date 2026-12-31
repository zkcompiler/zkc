module

public import Quod.Datum.Joined
public import Quod.Datum.Selection
public import Demonstrandum.Game
public import Demonstrandum.Semantics.Spec.Cost
public import Demonstrandum.Semantics.Spec.Interpretation

/-!
# Ownership in one checked vocabulary

A unit may mention another unit's declarations. Only the owner supplies the
meaning of a function. Check each fragment against the whole vocabulary and
require a unique owner of every declaration in the opposite direction. A kind
has no meaning, and no unit owns one (`Quod.Datum.UnitData.fits`).
The order in the vocabulary is authoritative.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- All meanings of a unit refer to exactly its own declarations. -/
structure UnitSpec (carrier : Carriers) where
  declarations : UnitData
  functions : FunctionMeanings carrier declarations.owned.functions
  problems : List (Key × Game) := []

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

/-- Whether units own a vocabulary: it passes its check, no two units have one name, each fits it
(`Quod.Datum.UnitData.fits`), and each of its declarations but a kind is of one unit. -/
def valid (whole : Vocabulary) (units : List UnitData) : Bool :=
  passed whole.check && decide (units.map (·.name.key)).Nodup &&
  units.all (UnitData.fits whole) &&
  exactly (whole.types.map (·.key)) (units.flatMap fun u => u.owned.types.map (·.key)) &&
  exactly (whole.functions.map (·.key)) (units.flatMap fun u => u.owned.functions.map (·.key)) &&
  exactly (whole.operations.map (·.key)) (units.flatMap fun u => u.owned.operations.map (·.key))

/-- Require the actual owner at this version. A dependency is insufficient. -/
def owns (units : List UnitData) (port : PortName) : Bool :=
  units.any fun unit => unit.name == port.owner &&
    unit.owned.operations.any (fun d => d.key == port.operation)

/-- Core communication, sampling and all kind operations have fixed routes. -/
def available : OperationKey → Bool
  | .ofKind .. => false
  | .declared k => (Core.vocabulary.operation? (.declared k)).isNone

/-- Whether units provide a service: it has a port, no operation of the core has the key of its
class, and each port is of an operation that a service may answer (`available`) and names the unit
that owns it. -/
def service (units : List UnitData) (s : ServiceName) : Bool :=
  !s.ports.isEmpty && available (.declared s.charge) &&
    s.ports.all fun port => available port.operation && owns units port

/-- **Whether services are routed**: units provide each (`service`), no two have one state or one
class, and no operation has two ports, of one service or of two. -/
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

end

end Demonstrandum
