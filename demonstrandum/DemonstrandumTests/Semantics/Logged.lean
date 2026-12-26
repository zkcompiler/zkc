module

import Demonstrandum.Semantics.Exits
import Demonstrandum.Semantics.Logged
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-! The log of a run has each operation that the code performed with the answer that it was given,
in the order in which it asked, up to the end of the run. An exit ends the log, and what was asked
before it stays there. The equations hold whatever answers the operations.

The library of oracles has a handler that logs (`QueryImpl.withLogging`), which the meaning of code
does not import. That it gives the same log of every process is a theorem
(`logged_eq_withLogging`), and no comparison of cases. -/

namespace DemonstrandumTests.Semantics.Logged

open Demonstrandum OracleSpec OracleComp

variable {v : Quod.Datum.Vocabulary} {I : Interpretation v} (first second : Operation I)

-- The code asks twice and stops, and would ask again after the stop. The log has the two operations
-- before the stop, in their order, and the run ends by the stop.
example : (do
      let _ ← perform first
      let _ ← perform second
      let _ : Unit ← exit .stop
      perform first : Process I _).logged = (do
    let one ← perform first
    let two ← perform second
    pure (.error .stop, [⟨first, one⟩, ⟨second, two⟩])) := rfl

-- A rejection ends the log too. What is asked twice is there twice, with both answers.
example : (do
      let _ ← perform first
      let _ ← perform first
      exit .reject : Process I Unit).logged = (do
    let one ← perform first
    let two ← perform first
    pure (.error .reject, [⟨first, one⟩, ⟨first, two⟩])) := rfl

-- Code that ends with a value has all that it asked in the log.
example : (do
      let _ ← perform first
      perform second : Process I _).logged = (do
    let one ← perform first
    let two ← perform second
    pure (.ok two, [⟨first, one⟩, ⟨second, two⟩])) := rfl

/-- **The log of every process is the one that the handler of the library of oracles gives.** -/
theorem logged_eq_withLogging {α : Type} (process : Process I α) :
    process.logged = (simulateQ (withExits (QueryImpl.withLogging (spec := operations I)
      ⟨perform⟩)) process).run.run := by
  induction process using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      rw [Process.logged_exit_bind]
      exact (congrArg WriterT.run (withExits_exit_bind (base := operations I)
        (n := WriterT (QueryLog (operations I)) (Process I)) _ which rest)).symm
    | inl operation =>
      rw [Process.logged_operation_bind]
      refine Eq.trans ?_ (congrArg WriterT.run
        (withExits_operation_bind (base := operations I)
          (n := WriterT (QueryLog (operations I)) (Process I)) _ operation rest)).symm
      simp [QueryImpl.withLogging_apply, ih]
      rfl

end DemonstrandumTests.Semantics.Logged
