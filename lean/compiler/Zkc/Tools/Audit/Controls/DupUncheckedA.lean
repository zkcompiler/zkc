module

/-! First half of the duplicate-theorem unchecked-proof shadowing control: proves
`dupUncheckedThm : True` cleanly so `Kernel.Environment.replay` checks this copy first and would
otherwise skip `DupUncheckedB`'s unchecked copy. -/

namespace Zkc.Tools.Audit.Controls

public theorem dupUncheckedThm : True := True.intro

end Zkc.Tools.Audit.Controls
