module

public import Zkc.Tools.Audit.Controls.DupUncheckedA
public import Zkc.Tools.Audit.Controls.DupUncheckedB

/-! A control of the audit: imports `DupUncheckedA` (clean `dupUncheckedThm`) before
`DupUncheckedB` (unchecked bogus `dupUncheckedThm`). The audit must independently verify
`DupUncheckedB`'s duplicate proof and refuse `DupUncheckedB` under the kernel rule. -/

namespace Zkc.Tools.Audit.Controls

public theorem usesDupUnchecked : True := dupUncheckedThm

end Zkc.Tools.Audit.Controls
