module

import Demonstrandum.Security.Readings

/-! The two readings on bodies that stop, that reject, and that do neither, over a signature of
coins. -/

namespace DemonstrandumTests.Security.Readings

open Demonstrandum OracleSpec OracleComp

/-- The other operations: uniform naturals, passed through. -/
abbrev pass := QueryImpl.id' unifSpec

/-- An exit as a step of a body. -/
def exit (which : Exit) : OracleComp (unifSpec + control) Unit :=
  liftM ((unifSpec + control).query (.inr which))

/-- A body that stops and then would reject. -/
def stops : OracleComp (unifSpec + control) Nat := do exit .stop; exit .reject; pure 7

/-- A body that rejects. -/
def rejects : OracleComp (unifSpec + control) Nat := do exit .reject; pure 1

-- The strict run ends at the first exit; the total run goes on, and its verdict is false.
example : (simulateQ (strictWith pass) stops).run = pure (.error .stop) := by
  simp [stops, exit, strictWith, strictControl]
example : (simulateQ (totalWith pass) stops).run true = pure (7, false) := by
  simp [stops, exit, totalWith, totalControl]
example : (simulateQ (strictWith pass) rejects).run = pure (.error .reject) := by
  simp [rejects, exit, strictWith, strictControl]
example : (simulateQ (totalWith pass) rejects).run true = pure (1, false) := by
  simp [rejects, exit, totalWith, totalControl]

-- The law at a body with neither exit: the strict run returns a value exactly when the
-- instrumented total run returns it with the verdict true and no exit.
example (body : OracleComp (unifSpec + control) Nat) (value : Nat) :
    Except.ok value ∈ support (simulateQ (strictWith pass) body).run ↔
      (value, true, none) ∈ support ((simulateQ (instrumentedWith pass) body).run (true, none)) :=
  strict_ok_mem_support_iff pass body value

end DemonstrandumTests.Security.Readings
