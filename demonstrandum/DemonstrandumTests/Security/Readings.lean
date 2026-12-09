module

import Demonstrandum.Security.Readings

/-! The two readings on bodies that stop, that reject, and that do neither, over a signature of
coins. -/

namespace DemonstrandumTests.Security.Readings

open Demonstrandum OracleSpec OracleComp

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

-- The law at any body: the two readings accept alike.
example (body : OracleComp (unifSpec + control) Nat) :
    Except.toOption <$> (simulateQ (strictWith pass) body).run =ᵈ
      accepted <$> ((simulateQ (totalWith pass) body).run true).run :=
  strict_accepts_as_total pass body

end DemonstrandumTests.Security.Readings
