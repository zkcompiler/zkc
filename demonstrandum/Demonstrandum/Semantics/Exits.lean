module

public import Demonstrandum.Semantics.Spec.Exits

/-!
# The equations of a run with exits

An operation is answered and the run goes on; at an exit the run ends, whatever follows. So
a run with exits is two steps: the exits are taken out, then the operations are answered. The
probability library's rules for a handler are stated on the second step, and apply to a game
through this.
-/

namespace Demonstrandum

open OracleSpec OracleComp
open Quod.Datum (Exit)

public section

variable {ι : Type} {base : OracleSpec.{0, 0} ι} {n : Type → Type} [Monad n] [LawfulMonad n]
  (pass : QueryImpl base n)

/-- An operation is answered by `pass`, and the run goes on with the reply. -/
lemma withExits_operation_bind {α : Type} (operation : ι)
    (rest : base.Range operation → OracleComp (base + control) α) :
    (simulateQ (withExits pass) (liftM ((base + control).query (.inl operation)) >>= rest)).run =
      pass operation >>= fun reply => (simulateQ (withExits pass) (rest reply)).run := by
  rw [simulateQ_query_bind]
  simp [withExits, passThrough, ExceptT.run_bind]

/-- At an exit the run ends with that exit, whatever follows. -/
lemma withExits_exit_bind {α : Type} (exit : Exit)
    (rest : control.Range exit → OracleComp (base + control) α) :
    (simulateQ (withExits pass) (liftM ((base + control).query (.inr exit)) >>= rest)).run =
      pure (.error exit) := by
  rw [simulateQ_query_bind]
  simp [withExits, exitControl]

/-- A run with exits, in two steps: the exits are taken out over the handler that answers
nothing, then `pass` answers the operations. -/
theorem withExits_factor {α : Type} (program : OracleComp (base + control) α) :
    (simulateQ (withExits pass) program).run =
      simulateQ pass (simulateQ (withExits (QueryImpl.id' base)) program).run := by
  induction program using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query rest hypothesis =>
    rcases query with operation | exit
    · have step := withExits_operation_bind pass operation rest
      have stepId := withExits_operation_bind (QueryImpl.id' base) operation rest
      simp only [OracleSpec.query_def] at step stepId ⊢
      rw [step, stepId]
      simp [hypothesis]
    · have step := withExits_exit_bind pass exit rest
      have stepId := withExits_exit_bind (QueryImpl.id' base) exit rest
      simp only [OracleSpec.query_def] at step stepId ⊢
      rw [step, stepId]
      simp

end

end Demonstrandum
