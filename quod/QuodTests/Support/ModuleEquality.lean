module

public import Quod.Datum.Equality
public import Quod.Frontend.File
public import QuodTests.Support.DescriptionEquality

/-!
Whether two texts give the same, for tests that the compiled code decides: everything that a text
gives is compared, and nothing is left out by hand.
-/

public section

namespace Quod.Datum

deriving instance BEq for Resolved, ResolvedPackage
deriving instance BEq for ResolvedDescription
deriving instance BEq for Error
deriving instance BEq for Count
deriving instance BEq for Constructed
deriving instance BEq for Reduction
deriving instance BEq for Goal

end Quod.Datum

namespace Quod.Frontend

deriving instance BEq for NamedType
deriving instance BEq for Definition
deriving instance BEq for Called
deriving instance BEq for HeldPort
deriving instance BEq for ProtocolDefinition
deriving instance BEq for Relation
deriving instance BEq for SchemeDefinition
deriving instance BEq for Module

end Quod.Frontend

end
