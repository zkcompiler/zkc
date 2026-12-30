module

public import Quod.Datum.Unit

/-!
# Names used to select a model

The vocabulary gives types. Ownership determines which library supplies a
meaning. An operation and the service to which it is routed have different
identities. Ports of one service share state even if they have different
owners, argument types and input projections.

The request contains only data. It is supplied alongside the scheme and
goal position, and has no effect on the canonical bytes of code.
-/

namespace Quod.Datum

@[expose] public section

/-- A versioned owner fixes the input projection of its operation. -/
structure PortName where
  owner : UnitName
  operation : OperationKey
  projection : Key
  deriving DecidableEq

/-- All ports of a service share the same state. The instance selects that
state. The charge key selects the counter in the player's budget. -/
structure ServiceName where
  instanceName : Key
  ideal : Key
  charge : Key
  ports : List PortName
  deriving DecidableEq

def ServiceName.operations (service : ServiceName) : List OperationKey :=
  service.ports.map (·.operation)

/-- Exact ordered references, with no place to supply an implementation. -/
structure ModelRequest where
  units : List UnitName
  services : List ServiceName
  problems : List Key
  deriving DecidableEq

end

end Quod.Datum
