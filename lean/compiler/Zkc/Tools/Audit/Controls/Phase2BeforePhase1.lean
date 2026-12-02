module

meta import Lean.Elab.Tactic
import Zkc.Tools.Audit.Controls.Unchecked

/-! A control of the audit: imports `Controls.Unchecked` (a pure theorem skipped by the kernel,
which replays in Phase 2) and declares an unrelated `noncomputable def` skipped by the kernel
(which replays in Phase 1). Phase 1 fails here at position 1, while Phase 2 must still inspect
position 0 and report the earliest failing module (`Controls.Unchecked`). -/

open Lean Elab Tactic

namespace Zkc.Tools.Audit.Controls

set_option debug.skipKernelTC true in
public noncomputable def uncheckedSpine : Nat := by
  run_tac do (← getMainGoal).assign (mkConst ``Bool.true)

end Zkc.Tools.Audit.Controls
