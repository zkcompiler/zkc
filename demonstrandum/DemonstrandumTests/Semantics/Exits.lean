module

import Demonstrandum.Probability
import Demonstrandum.Semantics.Exits

/-! A run ends at an exit with the exit as its outcome, and what answered the operations before
it stays as it is. -/

namespace DemonstrandumTests.Semantics.Exits

open Demonstrandum OracleSpec OracleComp
open Quod.Datum (Exit)

/-- The other operations: uniform naturals, passed through. -/
abbrev pass := QueryImpl.id' unifSpec

/-- The verifier rejects: nothing follows, whatever the type of the body. -/
def rejects : OracleComp (unifSpec + control) Nat := do
  let nothing ← liftM ((unifSpec + control).query (.inr .reject))
  nomatch nothing

/-- A domain condition fails. -/
def stops : OracleComp (unifSpec + control) (Fin 0) := do
  let nothing ← liftM ((unifSpec + control).query (.inr .stop))
  nomatch nothing

-- The run ends at an exit, with the exit as its outcome.
example : (simulateQ (withExits pass) rejects).run = pure (.error .reject) :=
  withExits_exit_bind pass .reject _
example : (simulateQ (withExits pass) stops).run = pure (.error .stop) :=
  withExits_exit_bind pass .stop _

-- A rejection is the verdict false, a value is an acceptance, and a stop or a fault is no
-- verdict: neither is a failure of the adversary, and neither is an acceptance.
example : verdict (.error .reject : Except Ending Nat) = some false := rfl
example : verdict (.ok 1 : Except Ending Nat) = some true := rfl
example : verdict (.error .stop : Except Ending Nat) = none := rfl
example : verdict (.error .fault : Except Ending Nat) = none := rfl
example : notRejected (.error .fault : Except Ending Nat) = true := rfl
example : accepts (.error .fault : Except Ending Nat) = false := rfl

-- An exit of the datum is the end of its name; no exit is a fault.
example : Ending.ofExit .stop = .stop ∧ Ending.ofExit .reject = .reject := ⟨rfl, rfl⟩

/-- A world with a state: it answers a coin and counts the coins that it answered. -/
def counting : QueryImpl unifSpec (StateT Nat ProbComp) :=
  ⟨fun bound => do
    modify (· + 1)
    liftM (unifSpec.query bound)⟩

/-- The verifier asks for a coin and rejects. -/
def asksThenRejects : OracleComp (unifSpec + control) Nat := do
  let _ ← liftM ((unifSpec + control).query (.inl 1))
  let nothing ← liftM ((unifSpec + control).query (.inr .reject))
  nomatch nothing

-- The run asks the world for the coin and ends by the rejection.
theorem asksThenRejects_run :
    (simulateQ (withExits counting) asksThenRejects).run =
      counting 1 >>= fun _ => pure (.error .reject) := by
  unfold asksThenRejects
  rw [withExits_operation_bind]
  congr 1

-- The world's state at the rejection is its state after the one coin: an outcome of a game
-- that ends by a rejection still has the state of the world.
example : Prod.snd <$> (simulateQ (withExits counting) asksThenRejects).run.run 0 =
    (fun _ => 1) <$> (liftM (unifSpec.query 1) : ProbComp (Fin 2)) := by
  rw [asksThenRejects_run]
  simp [counting]

/-- The verifier draws a coin and rejects where it is zero. -/
def rejectsOnZero : OracleComp (unifSpec + control) Nat := do
  let coin : Fin 2 ← liftM ((unifSpec + control).query (.inl 1))
  if coin = 0 then
    let nothing : Empty ← liftM ((unifSpec + Demonstrandum.control).query (.inr .reject))
    nomatch nothing
  else pure coin.val

theorem rejectsOnZero_run :
    (simulateQ (withExits counting) rejectsOnZero).run =
      counting 1 >>= fun (coin : Fin 2) =>
        pure (if coin = 0 then .error .reject else .ok coin.val) := by
  unfold rejectsOnZero
  rw [withExits_operation_bind]
  congr 1
  funext coin
  split
  · exact withExits_exit_bind counting .reject _
  · simp

-- A statement of probability about a run with exits, under a world with a state: from every
-- state of the world, the run rejects exactly as often as the coin is zero.
example (count : Nat) :
    Pr{let outcome ← (simulateQ (withExits counting) rejectsOnZero).run.run count}[
        outcome.1 = .error .reject] =
      Pr{let coin ← (liftM (unifSpec.query 1) : ProbComp (Fin 2))}[coin = 0] := by
  rw [rejectsOnZero_run]
  simp [counting]

end DemonstrandumTests.Semantics.Exits
