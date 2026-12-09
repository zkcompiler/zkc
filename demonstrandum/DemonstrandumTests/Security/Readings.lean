module

import Demonstrandum.Security.Readings

/-! The two readings on bodies that stop, that reject, and that do neither, over a signature of
coins. -/

namespace DemonstrandumTests.Security.Readings

open Demonstrandum OracleSpec OracleComp
open Quod.Datum (Exit)

/-- The other operations: uniform naturals, passed through. -/
abbrev pass := QueryImpl.id' unifSpec

/-- The verifier rejects, and the body goes on to return a value. -/
def rejects : OracleComp (unifSpec + control) Nat := do
  liftM ((unifSpec + control).query (.inr .reject))
  pure 1

/-- A domain condition fails: nothing follows, whatever the type of the body. -/
def stops : OracleComp (unifSpec + control) (Fin 0) := do
  let nothing ← liftM ((unifSpec + control).query (.inr .stop))
  nomatch nothing

-- The strict run ends at an exit, with the exit as its outcome.
example : (simulateQ (strictWith pass) rejects).run = pure (.error .reject) :=
  strict_exit_bind pass .reject _
example : (simulateQ (strictWith pass) stops).run = pure (.error .stop) :=
  strict_exit_bind pass .stop _

-- The total run goes on after a rejection, with the verdict false, and ends at a stop.
example : ((simulateQ (totalWith pass) rejects).run true).run = pure (.ok (1, false)) :=
  (total_reject_bind pass _ true).trans (by simp)
example : ((simulateQ (totalWith pass) stops).run true).run = pure (.error ()) :=
  total_stop_bind pass _ true

-- The law at any body, in distribution.
example (body : OracleComp (unifSpec + control) Nat) :
    Except.toOption <$> (simulateQ (strictWith pass) body).run =ᵈ
      accepted <$> ((simulateQ (totalWith pass) body).run true).run :=
  strict_accepts_as_total pass (Observation.distribution unifSpec) body

/-- A world with a state: it answers a coin and counts the coins that it answered. -/
def counting : QueryImpl unifSpec (StateT Nat ProbComp) :=
  ⟨fun bound => do
    modify (· + 1)
    liftM (unifSpec.query bound)⟩

/-- The verifier rejects and a coin follows: the total run asks the world for it, and the
strict run does not. -/
def rejectsThenAsks : OracleComp (unifSpec + control) Nat := do
  liftM ((unifSpec + control).query (.inr .reject))
  let coin ← liftM ((unifSpec + control).query (.inl 1))
  pure coin.val

-- The two runs leave the world in different states: the strict run asked for no coin.
example : (Except.toOption <$> (simulateQ (strictWith counting) rejectsThenAsks).run).run 0 =
    pure (none, 0) := by
  have ends : (simulateQ (strictWith counting) rejectsThenAsks).run = pure (.error .reject) :=
    strict_exit_bind counting .reject _
  rw [ends]
  rfl

-- The law under the world, from every state of it: what is returned is accepted alike.
example (body : OracleComp (unifSpec + control) Nat) (count : Nat) (value : Nat) :
    Pr{let outcome ←
          Prod.fst <$>
            (Except.toOption <$> (simulateQ (strictWith counting) body).run).run count}[
        outcome = some value] =
      Pr{let outcome ←
          Prod.fst <$>
            (accepted <$> ((simulateQ (totalWith counting) body).run true).run).run count}[
        outcome = some value] :=
  prEvent_strict_eq_total counting body count value

end DemonstrandumTests.Security.Readings
