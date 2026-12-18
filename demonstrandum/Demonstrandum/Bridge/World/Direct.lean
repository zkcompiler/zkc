module

public import Demonstrandum.Bridge.World.Worlds

/-!
# What the generated prover says, in the model's world

A generated prover is the program of the speaking roles, and it says in public what those
roles say. The model's world answers a send on the wire: the value is added to what was said,
and nothing else of the state changes.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary}

namespace Model

variable (model : Model vocabulary)

/-- A send changes only what was said: the wire adds the sent value to it. -/
theorem send_step (op : Operation model.interpretation)
    (inside : within model.serviceKeys op = true)
    (inSend : within [Core.send.key] op = true)
    (said : List (Val model.interpretation.carrier)) (sent : List (Sent model.interpretation))
    (installed : (Ideal.together model.ideals).State) :
    (model.world.handler ⟨op, inside⟩).run (model.state said sent installed) =
      (fun answer => (answer.1, model.state answer.2 sent installed)) <$>
        ((World.wire model.interpretation).handler ⟨op, inSend⟩).run said := by
  unfold state world services
  erw [Execution.withTable_handler, World.or_handler_run_of_left]
  · erw [Functor.map_map]
    rfl

end Model

end

end Demonstrandum
