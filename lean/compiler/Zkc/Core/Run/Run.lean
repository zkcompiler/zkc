module

public import Zkc.Core.World.Runs

@[expose] public section

/-!
How a run of the executor ends.
-/

namespace Zkc.Core

/-! ## How a run of the executor ends -/

/-- What the executor reports of the run of one role: how it ended, or that the budget of
steps ran out. -/
inductive Outcome (B : Type) where
  | ended (ending : Ending B Stop)
  | limit

end Zkc.Core
