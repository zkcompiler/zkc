module

public import Zkc.Core.Statements
public import Zkc.Core.Run.Execute

public section

/-!
The reference executor meets the statement about the executor's runs.
-/

namespace Zkc.Core

variable {V : Vocabulary}

/-- `runProcess` satisfies `Statements.executorRuns`. -/
theorem runProcess_executorRuns (c : Functions V)
    (hrun : ∀ (M : Model V) (r : Role) (A G : Type) (p : Process (RSig M) Stop (A × G))
      (source : Source M) (limit : Nat), c.run M r p source limit = runProcess M source r p limit) :
    Statements.executorRuns c := by
  intro M r A G p source
  refine ⟨fun limit => ?_, fun _ _ alone => ?_⟩
  · rw [hrun]
    have sound := runProcess_sound M source r limit p
    cases ran : runProcess M source r p limit with
    | mk out record =>
        rw [ran] at sound
        cases out <;> exact sound
  · obtain ⟨limit, found⟩ := runProcess_complete M alone
    exact ⟨limit, by rw [hrun]; exact found⟩

end Zkc.Core
