module

public import Zkc.Tools.Audit.Controls.DupAxiomA
public import Zkc.Tools.Audit.Controls.DupAxiomB

/-! A control of the audit: imports `DupAxiomA` (axiom-backed `dupAxiomThm`) before `DupAxiomB`
(clean `dupAxiomThm`). The audit must walk every module copy in `dependencies` and refuse
`usesDupAxiom` under the axiom rule. -/

namespace Zkc.Tools.Audit.Controls

public theorem usesDupAxiom : True := dupAxiomThm

end Zkc.Tools.Audit.Controls
