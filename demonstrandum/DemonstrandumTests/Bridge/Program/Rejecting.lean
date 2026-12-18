module

import Demonstrandum.Bridge.Program.Rejecting

/-! A process with every end read as a rejection.

A value stays and a stop becomes a rejection, so the process changes; a run of it accepts
exactly as the run of the process does, at any services and from any state. The control: the
two runs end differently at a stop, so an equation after `rejecting` is an equation at
acceptance and not of the runs. -/

namespace DemonstrandumTests.Bridge.Program.Rejecting

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v}

example : rejecting (pure 3 : Process I Nat) = pure 3 := rejecting_pure 3
example : rejecting (exit .stop : Process I Nat) = exit .reject := rejecting_exit .stop
example : rejecting (exit .fault : Process I Nat) = exit .reject := rejecting_exit .fault

-- A stop after an operation becomes a rejection after the same operation.
example (operation : Operation I) :
    rejecting (liftM ((signature I).query (.inl operation)) >>= fun _ =>
      (exit .stop : Process I Nat)) =
      liftM ((signature I).query (.inl operation)) >>= fun _ => exit .reject := by
  rw [rejecting_query_bind]
  exact bind_congr fun _ => rejecting_exit .stop

-- The process changes: a stop is not a rejection.
example : (exit .stop : Process I Nat) ≠ exit .reject := fun same =>
  absurd (show some Ending.stop = some Ending.reject from congrArg exitAt same) (by decide)

-- Acceptance does not: the two runs accept alike, at any services and from any state.
example {keys : List OperationKey} (services : World I keys) (process : Process I Nat)
    (state : Execution.State services) :
    (accepts <$> Execution.run services (rejecting process)).run' state =
      (accepts <$> Execution.run services process).run' state :=
  Execution.run'_rejecting services process state

-- The control: the run of a stop ends with the stop, and the run of its rejection with a
-- rejection.
example {keys : List OperationKey} (services : World I keys) :
    Execution.run services (exit .stop : Process I Nat) = pure (.error .stop) :=
  Execution.run_exit _ _
example {keys : List OperationKey} (services : World I keys) :
    Execution.run services (rejecting (exit .stop : Process I Nat)) = pure (.error .reject) := by
  rw [rejecting_exit, Execution.run_exit]

end DemonstrandumTests.Bridge.Program.Rejecting
