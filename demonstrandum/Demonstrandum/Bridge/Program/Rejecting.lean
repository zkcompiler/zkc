module

public import Demonstrandum.Bridge.World.Worlds
import Demonstrandum.Semantics.Signature

/-!
# A process with every end read as a rejection

A run that ends with a stop or a fault is no acceptance, and neither is one that ends with a
rejection. So where a statement observes acceptance, the kind of an end does not matter, and two
processes that differ only there are observed alike.

`rejecting` is the process with every end made a rejection: each operation is performed as it was,
and an end of any kind is the end `reject`. It is a map of monads, so it goes through a sequence
(`rejecting_bind`) and returns a value as it was (`rejecting_pure`). The run of a process in a world
accepts exactly as the run of the process with its ends rejected does, from every state and to the
same state (`Execution.run_rejecting`). An equation between two processes after `rejecting` is
therefore an equation of what any game of acceptance reads of them, and it asks nothing of how
either ends.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- The handler that performs each operation and ends every end as a rejection. -/
def rejectingEnds (I : Interpretation vocabulary) : QueryImpl (signature I) (Process I) :=
  ⟨fun asked =>
    match asked with
    | .inl operation => liftM ((signature I).query (.inl operation))
    | .inr _ => exit .reject⟩

/-- **A process with every end read as a rejection.** -/
def rejecting {α : Type} (process : Process I α) : Process I α :=
  simulateQ (rejectingEnds I) process

/-- Reading the ends as rejections goes through a sequence. -/
theorem rejecting_bind {α β : Type} (first : Process I α) (rest : α → Process I β) :
    rejecting (first >>= rest) = rejecting first >>= fun value => rejecting (rest value) :=
  simulateQ_bind _ _ _

/-- A value is returned as it was. -/
@[simp] theorem rejecting_pure {α : Type} (value : α) :
    rejecting (pure value : Process I α) = pure value := by
  unfold rejecting
  exact simulateQ_pure _ _

/-- Every end is the rejection. -/
@[simp] theorem rejecting_exit {α : Type} (which : Ending) :
    rejecting (exit which : Process I α) = exit .reject := by
  unfold rejecting
  rw [simulateQ_exit]
  exact exit_bind _ _

/-- An operation is performed as it was. -/
theorem rejecting_query_bind {α : Type} (operation : Operation I)
    (next : (signature I).Range (.inl operation) → Process I α) :
    rejecting (liftM ((signature I).query (.inl operation)) >>= next) =
      liftM ((signature I).query (.inl operation)) >>= fun reply => rejecting (next reply) := by
  rw [rejecting_bind]
  exact congrArg (· >>= _) (simulateQ_spec_query (rejectingEnds I) (.inl operation))

/-- A process that stands at an end, with its ends rejected, is the rejection. -/
theorem rejecting_end_bind {α : Type} (which : Ending)
    (next : (signature I).Range (.inr which) → Process I α) :
    rejecting (liftM ((signature I).query (.inr which)) >>= next) = exit .reject := by
  rw [rejecting_bind]
  have step : rejecting (liftM ((signature I).query (.inr which)) :
      Process I ((signature I).Range (.inr which))) = exit .reject :=
    simulateQ_spec_query (rejectingEnds I) (.inr which)
  rw [step]
  exact exit_bind _ _

namespace Execution

variable {keys : List OperationKey} (services : World I keys)

/-- **The run of a process accepts as the run of the process with its ends rejected**, from
every state of the world and to the same state. -/
theorem run_rejecting {α : Type} (process : Process I α) (state : State services) :
    (fun result => (accepts result.1, result.2)) <$> (run services (rejecting process)).run state =
      (fun result => (accepts result.1, result.2)) <$> (run services process).run state := by
  induction process using OracleComp.inductionOn generalizing state with
  | pure value => rfl
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      rw [rejecting_query_bind, run_bind, run_bind, StateT.run_bind, StateT.run_bind, map_bind,
        map_bind]
      refine bind_congr fun result => ?_
      rcases result with ⟨_ | reply, after⟩
      · rfl
      · exact ih reply after
    | inr which =>
      rw [rejecting_end_bind]
      rw [run_exit_bind services which next state, run_exit, StateT.run_pure, map_pure, map_pure]
      cases which <;> rfl

/-- The same of the acceptance alone, with the state after discarded. -/
theorem run'_rejecting {α : Type} (process : Process I α) (state : State services) :
    (accepts <$> run services (rejecting process)).run' state =
      (accepts <$> run services process).run' state := by
  have both := congrArg (Prod.fst <$> ·) (run_rejecting services process state)
  simpa only [StateT.run'_eq, StateT.run_map, Functor.map_map] using both

end Execution

end

end Demonstrandum
