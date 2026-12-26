module

public import Demonstrandum.Theory.Provider
public import Demonstrandum.Theory.Speaking.Through
import Demonstrandum.Theory.Compose.Seq
import Demonstrandum.Theory.StateRestoration.Replay

/-!
# The answers of a primitive held in a larger one

Where a larger primitive answers as one function, a primitive that it holds answers as that function
at the queries lifted into it (`restrictAnswers`), and a computation over the smaller primitive,
lifted, is answered as the computation itself under those answers (`simulateQ_liftComp_restrict`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

public section

section Lift

variable {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {larger : OracleSpec.{0, 0} κ}
  [prim ⊂ₒ larger]

/-- The answers of a primitive held in a larger one, where the larger one answers as one
function: the answer to each query lifted into it. -/
@[expose] def restrictAnswers (answers : QueryImpl larger Id) : QueryImpl prim Id :=
  answers ∘ₛ ⟨fun asked => liftM (prim.query asked)⟩

/-- A computation lifted into a larger primitive, answered as one function, is the computation
answered by the restriction. -/
theorem simulateQ_liftComp_restrict (answers : QueryImpl larger Id) {α : Type}
    (computation : OracleComp prim α) :
    simulateQ answers (liftComp computation larger) =
      simulateQ (restrictAnswers answers) computation := by
  rw [liftComp_def, restrictAnswers, QueryImpl.simulateQ_compose]

end Lift

end

end Demonstrandum
