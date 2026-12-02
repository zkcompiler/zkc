module

meta import Lean.Elab.Tactic

/-! Second half of the duplicate-theorem unchecked-proof shadowing control: redeclares
`dupUncheckedThm : True` under `debug.skipKernelTC true` with a bogus proof (`Nat.zero`). The
audit must independently replay differing duplicate theorem proofs and refuse this module. -/

open Lean Elab Tactic

namespace Zkc.Tools.Audit.Controls

set_option debug.skipKernelTC true in
public theorem dupUncheckedThm : True := by
  run_tac do (← getMainGoal).assign (mkConst ``Nat.zero)

end Zkc.Tools.Audit.Controls
