module

public import Quod.Datum.Equality
public import Quod.Frontend.File

/-!
Whether two texts give the same, for tests that the compiled code decides: everything that a text
gives is compared, and nothing is left out by hand.
-/

public section

namespace Quod.Datum

deriving instance BEq for Resolved, ResolvedPackage

end Quod.Datum

namespace Quod.Frontend

deriving instance BEq for NamedType
deriving instance BEq for Definition
deriving instance BEq for Module

end Quod.Frontend

end
