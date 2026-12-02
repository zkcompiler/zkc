module

public import Zkc.Core.World.Runs

@[expose] public section

/-!
How a run of the executor ends.
-/

namespace Zkc.Core

/-! ## How a run of the executor ends -/

/-- What the executor reports of the run of one role: how it ended (a return has the results
and what the role gives beside them: a prover's proof), that the budget of steps ran out, or a defect of the
harness of the run. -/
inductive Outcome (A G : Type) where
  | ended (ending : Ending (A × G) Stop)
  | limit
  | failed (defect : String)

end Zkc.Core
