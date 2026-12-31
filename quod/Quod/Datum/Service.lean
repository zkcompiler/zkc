module

public import Quod.Datum.Unit

/-!
# A service and its ports

A service answers operations of units. An operation reaches it through a port, which names the unit
that owns the operation. The ports of one service share its state, whatever their owners, their
arguments and what each asks the service at.
-/

namespace Quod.Datum

@[expose] public section

/-- The name of a port: an operation, and the unit that owns it at its version. -/
structure PortName where
  owner : UnitName
  operation : OperationKey
  /-- A name of what the operation asks the service at, for a reader. The function itself is
  `Demonstrandum.Ideal.Port.project`, and no check reads this name. -/
  projection : Key
  deriving DecidableEq

/-- The name of a service: that of its state, that of the class which counts a player's requests to
it, and its ports. -/
structure ServiceName where
  instanceName : Key
  charge : Key
  ports : List PortName
  deriving DecidableEq

/-- The operations that a service answers, one of each port. -/
def ServiceName.operations (service : ServiceName) : List OperationKey :=
  service.ports.map (·.operation)

end

end Quod.Datum
