module

public import Demonstrandum.Semantics.Checked.Effects
public import Demonstrandum.Semantics.Spec.Answered
import Demonstrandum.Semantics.Exits

/-!
# The log of a run

What code did in a run is told by its log: each operation that it performed, with the answer that it
was given, in the order in which it asked, up to its end.

- **A process with the log of its run** (`Process.logged`) performs the operations of the process,
  and gives how the process ends beside the log. It is the one reading of code (`withExits`), where
  an operation is performed and put in the log (`performLogged`). An exit ends the run and the log.
  The kernel computes the log of code at a function.
- **The log changes nothing** (`Process.run_logged`): whatever answers the operations, the run of a
  process is that of the process with its log, with the log left out. So what is said of
  `Process.logged` in the world of a game is said of the runs that the game has, and no game is
  stated with a log.
- **At a function that answers all that a process may ask, the process ends**
  (`Process.exists_answered`), and each answer in its log is the function's
  (`Process.answers_of_logged`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Quod.Datum.Vocabulary} {I : Interpretation vocabulary} {α β : Type}

/-- The log of a run: operations, each with the answer that it was given. -/
abbrev Log (I : Interpretation vocabulary) : Type :=
  List ((operation : Operation I) × El I.carrier operation.reply)

/-- Each operation is performed, and put at the end of the log with the answer that it was given. -/
@[expose] def performLogged : QueryImpl (operations I) (StateT (Log I) (Process I)) :=
  ⟨fun operation log => (fun reply => (reply, log ++ [⟨operation, reply⟩])) <$> perform operation⟩

/-- **A process with the log of its run**: it performs the operations of the process, and gives how
the process ends beside each operation that it performed with the answer that it was given, in the
order in which it asked. The log goes up to the end of the run, whether that is a value, a
rejection, a stop or a fault. -/
@[expose] def Process.logged (process : Process I α) : Process I (Except Ending α × Log I) :=
  (simulateQ (withExits performLogged) process).run.run []

namespace Process

theorem logged_pure (value : α) : logged (pure value : Process I α) = pure (.ok value, []) := rfl

theorem logged_exit_bind (which : Ending) (rest : (signature I).Range (.inr which) → Process I α) :
    logged (liftM ((signature I).query (.inr which)) >>= rest) = pure (.error which, []) :=
  congrArg (StateT.run · []) (withExits_exit_bind (base := operations I) _ which rest)

theorem run_performLogged (operation : Operation I) (log : Log I) :
    (performLogged operation).run log =
      (fun reply => (reply, log ++ [⟨operation, reply⟩])) <$> perform operation := rfl

/-- What is in the log when a process begins stays at its front. -/
theorem run_logged_from (process : Process I α) (log : Log I) :
    (simulateQ (withExits performLogged) process).run.run log =
      (fun ending => (ending.1, log ++ ending.2)) <$> process.logged := by
  induction process using OracleComp.inductionOn generalizing log with
  | pure value => simp [logged]
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      rw [logged_exit_bind]
      refine (congrArg (StateT.run · log)
        (withExits_exit_bind (base := operations I) performLogged which rest)).trans ?_
      simp
    | inl operation =>
      have step (log : Log I) := congrArg (StateT.run · log)
        (withExits_operation_bind (base := operations I) performLogged operation rest)
      refine (step log).trans (Eq.trans ?_ (congrArg (_ <$> ·) (step [])).symm)
      simp only [StateT.run_bind, run_performLogged, ih]
      erw [bind_map_left, bind_map_left, map_bind]
      simp

theorem logged_operation_bind (operation : Operation I)
    (rest : (signature I).Range (.inl operation) → Process I α) :
    logged (liftM ((signature I).query (.inl operation)) >>= rest) =
      liftM ((signature I).query (.inl operation)) >>= fun reply =>
        (fun ending => (ending.1, ⟨operation, reply⟩ :: ending.2)) <$> logged (rest reply) := by
  refine (congrArg (StateT.run · [])
    (withExits_operation_bind (base := operations I) performLogged operation rest)).trans ?_
  simp [run_performLogged, run_logged_from]
  rfl

/-- **The log changes nothing**: whatever answers the operations, the run of a process is that of
the process with its log, with the log left out. -/
theorem run_logged {n : Type → Type} [Monad n] [LawfulMonad n]
    (serve : QueryImpl (operations I) (ExceptT Ending n)) (process : Process I α) :
    (simulateQ (serve + exitControl n) process).run =
      (fun ended => ended.bind (·.1)) <$>
        (simulateQ (serve + exitControl n) process.logged).run := by
  induction process using OracleComp.inductionOn with
  | pure value => simp [logged_pure]; rfl
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      rw [logged_exit_bind, simulateQ_query_bind]
      simp [exitControl]
      rfl
    | inl operation =>
      rw [logged_operation_bind, simulateQ_query_bind, simulateQ_query_bind]
      simp only [ExceptT.run_bind, map_bind]
      congr 1
      funext reply
      cases reply with
      | error which => simp; rfl
      | ok reply =>
        simp only [simulateQ_map, ExceptT.run_map, Functor.map_map]
        refine (ih _).trans (congrArg (· <$> _) (funext fun ended => ?_))
        cases ended <;> rfl

/-- How a process ends at a function is how the process with its log does. -/
theorem answered_logged (answer : AnswerFunction I) (process : Process I α) :
    process.answered answer =
      (process.logged.answered answer).map fun ended => ended.bind (·.1) :=
  run_logged (passThrough ⟨answer⟩ (ExceptT Ending Option)) process

theorem answered_map (answer : AnswerFunction I) (change : α → β) (process : Process I α) :
    answered answer (change <$> process) = (process.answered answer).map (·.map change) :=
  (congrArg ExceptT.run (simulateQ_map (withExits ⟨answer⟩) process change)).trans
    (ExceptT.run_map _ _)

/-- At a function, the log of a process begins with what the function answers to the first
operation. -/
theorem answered_logged_operation_bind (answer : AnswerFunction I) (operation : Operation I)
    (rest : (signature I).Range (.inl operation) → Process I α) :
    (logged (liftM ((signature I).query (.inl operation)) >>= rest)).answered answer =
      (answer operation).bind fun reply => ((logged (rest reply)).answered answer).map
        (·.map fun ending => (ending.1, ⟨operation, reply⟩ :: ending.2)) := by
  rw [logged_operation_bind]
  refine (withExits_operation_bind (base := operations I) ⟨answer⟩ operation _).trans ?_
  exact congrArg (Option.bind (answer operation)) (funext fun reply => answered_map answer _ _)

/-- **A process ends at a function that answers all that it may ask.** -/
theorem exists_answered {keys : List OperationKey} {answer : AnswerFunction I}
    (answers : ∀ operation : Operation I, operation.declaration.key ∈ keys →
      (answer operation).isSome) {process : Process I α} (only : Effects.Only keys process) :
    ∃ ended log, process.logged.answered answer = some (.ok (ended, log)) := by
  induction process using OracleComp.inductionOn with
  | pure value => exact ⟨.ok value, [], rfl⟩
  | query_bind node rest ih =>
    cases node with
    | inr which => exact ⟨.error which, [], congrArg (answered answer) (logged_exit_bind _ _)⟩
    | inl operation =>
      obtain ⟨reply, answered⟩ := Option.isSome_iff_exists.mp (answers operation only.1)
      obtain ⟨ended, log, goes⟩ := ih reply (only.2 reply)
      exact ⟨ended, ⟨operation, reply⟩ :: log, by
        rw [answered_logged_operation_bind, answered, Option.bind_some, goes]; rfl⟩

/-- **Each answer in the log of a process at a function is the function's.** -/
theorem answers_of_logged {answer : AnswerFunction I} {process : Process I α}
    {ended : Except Ending α} {log : Log I}
    (goes : process.logged.answered answer = some (.ok (ended, log))) :
    ∀ entry ∈ log, answer entry.1 = some entry.2 := by
  induction process using OracleComp.inductionOn generalizing log with
  | pure value => cases goes; exact fun _ inside => absurd inside List.not_mem_nil
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      rw [logged_exit_bind] at goes
      cases goes
      exact fun _ inside => absurd inside List.not_mem_nil
    | inl operation =>
      rw [answered_logged_operation_bind] at goes
      obtain ⟨reply, answered, goes⟩ := Option.bind_eq_some_iff.mp goes
      obtain ⟨_ | ⟨ended, log⟩, there, same⟩ := Option.map_eq_some_iff.mp goes
      · cases same
      · cases same
        exact List.forall_mem_cons.mpr ⟨answered, ih reply there⟩

end Process

end

end Demonstrandum
