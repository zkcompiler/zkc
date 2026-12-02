module

/-! First half of the duplicate-theorem axiom-shadowing control: proves `dupAxiomThm : True`
from a forbidden private axiom. Imported before `DupAxiomB`, which redeclares `dupAxiomThm`
with a clean proof so `env.find?` sees only the clean proof unless all module copies are
inspected. -/

namespace Zkc.Tools.Audit.Controls

private axiom hiddenDupAxiom : True

public theorem dupAxiomThm : True := hiddenDupAxiom

end Zkc.Tools.Audit.Controls
