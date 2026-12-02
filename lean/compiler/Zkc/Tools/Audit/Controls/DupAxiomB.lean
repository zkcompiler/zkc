module

/-! Second half of the duplicate-theorem axiom-shadowing control: redeclares `dupAxiomThm : True`
with a clean proof (`True.intro`) to shadow `DupAxiomA`'s axiom-backed proof in `env.find?`. -/

namespace Zkc.Tools.Audit.Controls

public theorem dupAxiomThm : True := True.intro

end Zkc.Tools.Audit.Controls
