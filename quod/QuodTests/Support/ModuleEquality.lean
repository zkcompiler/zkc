module

public import Quod.Datum.Equality
public import Quod.Description.Description
public import Quod.Frontend.File

/-!
Whether two texts give the same, for tests that the compiled code decides: everything that a text
gives is compared, and nothing is left out by hand.
-/

public section

namespace Quod.Datum

deriving instance BEq for Resolved, ResolvedPackage
deriving instance BEq for Holders
deriving instance BEq for Bound
deriving instance BEq for Carried
deriving instance BEq for Action
deriving instance BEq for Step, Protocol
deriving instance BEq for Role
deriving instance BEq for DescriptionSignature
deriving instance BEq for Description
deriving instance BEq for ResolvedDescription

end Quod.Datum

namespace Quod.Frontend

deriving instance BEq for NamedType
deriving instance BEq for Definition
deriving instance BEq for Called
deriving instance BEq for HeldPort
deriving instance BEq for ProtocolDefinition
deriving instance BEq for Module

end Quod.Frontend

end
