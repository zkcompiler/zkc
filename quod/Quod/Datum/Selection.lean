module

public import Quod.Datum.Unit

/-!
# The names of a port and of a service

The vocabulary gives types. Ownership determines which library supplies a
meaning. An operation and the service to which it is routed have different
identities. Ports of one service share state even if they have different
owners, argument types and input projections.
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

end

end Quod.Datum
