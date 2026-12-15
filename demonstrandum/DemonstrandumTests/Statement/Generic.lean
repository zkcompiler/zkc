module

import Demonstrandum.Statement.Generic
import Quod.Datum.Equality

/-!
The count of calls of a generic part bounds the whole run that it composes. A part that runs
the adversary once and answers each of its queries by a call of the code part calls the code
part as often as the adversary asks: with the count zero its law fails, at an adversary within
a budget of one query; with the count the budget of the class that the adversary's queries are
of, it holds, and the part is a generic part.
-/

namespace DemonstrandumTests.Statement.Generic

open Demonstrandum OracleSpec OracleComp

/-- The class of every query of the adversary. -/
def asked : Quod.Datum.Key := key% "asked"

/-- The face of an adversary that asks one oracle at no input and gives nothing; the class
`asked` counts every query. -/
def asking : Face :=
  ⟨Unit, (fun _ => Unit : OracleSpec.{0, 0} Unit), Unit, Unit, [(asked, fun _ => true)]⟩

/-- The face of a target that asks nothing. -/
def silent : Face := ⟨Empty, (fun _ => Unit : OracleSpec.{0, 0} Empty), Unit, Unit, []⟩

/-- The handler that answers each query of the adversary by a call of the code part. -/
def callingAnswer :
    QueryImpl asking.oracles (StateT Unit (OracleComp (silent.oracles + Call Unit))) :=
  ⟨fun _ => StateT.lift do
    let _ ← liftM ((silent.oracles + Call Unit).query (.inr []))
    pure ()⟩

/-- The part's run: the adversary once, from the unit state. -/
def callingMain (_ : Budget) (input : silent.Input) :
    OracleComp ((silent.oracles + Call Unit) + Runs asking Unit) silent.Output := do
  let ran ← liftM (((silent.oracles + Call Unit) + Runs asking Unit).query (.inr (input, ())))
  pure ran.1

/-- The adversary that asks once. -/
def askOnce : asking.Player := fun _ => liftM (asking.oracles.query ())

/-- The budget of one query of the class `asked`. -/
def oneQuery : Budget := fun counted => if counted = asked then 1 else 0

theorem askOnce_within : asking.within oneQuery askOnce := by
  intro _ entry member
  obtain rfl : entry = (asked, fun _ => true) := List.mem_singleton.mp member
  unfold askOnce
  exact (isQueryBoundP_query_iff (p := fun index => (asked, fun _ => true).2 index = true)
    (spec := asking.oracles) () _).mpr fun _ => by simp [oneQuery]

/-- The composed run at the adversary that asks once calls the code part once. -/
theorem composed_askOnce :
    composedRun callingAnswer (callingMain oneQuery ()) askOnce =
      (do
        let _ ← liftM ((silent.oracles + Call Unit).query (.inr []))
        pure ()) := by
  unfold composedRun callingMain askOnce
  rw [simulateQ_bind, simulateQ_spec_query]
  simp [callingAnswer]
  rfl

/-- **The control**: the part with the count zero is no generic part. Its law fails at the
adversary that asks once, within a budget of one query: the composed run calls the code part
once. -/
theorem zero_refuted : ¬ CallsWithin callingAnswer callingMain fun _ => 0 := by
  intro counted
  have bound := counted oneQuery () askOnce askOnce_within
  rw [composed_askOnce, isQueryBoundP_query_bind_iff] at bound
  simp at bound

/-- The part with its count the budget of the class `asked`: as many calls as the adversary
asks. -/
def calling : Generic asking silent Unit where
  State := Unit
  answer := callingAnswer
  main := callingMain
  runs := fun _ => 1
  calls := fun budget => budget asked
  runs_within := fun _ _ => by
    unfold callingMain
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
  calls_within := fun budget input adversary within => by
    unfold composedRun callingMain
    dsimp only
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.add_zero (budget asked)]
    refine isQueryBoundP_bind ?_ fun _ _ => ?_
    · have asks := within input (asked, fun _ => true) (List.mem_singleton_self _)
      refine asks.simulateQ_run_StateT_of_step (fun _ _ => ?_) ()
      simp only [callingAnswer, ite_true, StateT.run_lift]
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
    · erw [simulateQ_pure]
      exact isQueryBoundP_pure _ _ _

example : calling.calls oneQuery = 1 := rfl

end DemonstrandumTests.Statement.Generic
