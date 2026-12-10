module

import Demonstrandum.Security.Line
import Demonstrandum.Security.GoalStatement

/-! The line of a transcript, on a line that writes a claim before the values heard: what
the built player of state restoration asks for the strings that a player asks. Then the last
step of a proof of a goal, from a route with no target left. -/

namespace DemonstrandumTests.Security.Line

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- The claim, and then the values heard. The empty string is the line of nothing. -/
def line : Line Nat Nat (List Nat) where
  write := fun key => key.1 :: key.2
  read := fun
    | [] => none
    | claim :: heard => some (claim, heard)
  read_write := fun _ => rfl
  write_read := fun bytes key read => by
    cases bytes with
    | nil => cases read
    | cons claim heard =>
      cases read
      rfl

abbrev noOracle : OracleSpec.{0, 0} Empty := fun index => nomatch index

abbrev Direct := (unifSpec + noOracle) + Table (List Nat) Bool

/-- State restoration for a test: it keeps the keys of the cells asked. -/
def keeps : QueryImpl ((unifSpec + noOracle) + Cells Nat Nat Bool) (StateM (List (Nat × List Nat))) :=
  ⟨fun
    | .inl (.inl (bound : Nat)) => (pure (0 : Fin (bound + 1)) : StateM (List (Nat × List Nat)) _)
    | .inl (.inr index) => nomatch index
    | .inr key => modifyGet fun keys => (true, keys ++ [key])⟩

/-- The cells that the built player asks for what a player asks. -/
def cellsAsked (player : Unit → OracleComp Direct Unit) : List (Nat × List Nat) :=
  ((simulateQ keeps (line.toStateRestoration (rest := noOracle) player ())).run []).2

def hashes (bytes : List Nat) : OracleComp Direct Bool :=
  liftM (Direct.query (.inr bytes))

-- A string that is a line is asked as the cell of what it reads as, each time; a string that
-- is no line asks no cell.
example : cellsAsked (fun _ => do
    let _ ← hashes [9, 1, 2]
    let _ ← hashes []
    let _ ← hashes [9, 1, 2]
    pure ()) = [(9, [1, 2]), (9, [1, 2])] := by decide

/-! ## The last step -/

-- A goal with no reduction, whose property's game has a route with no target: the goal's
-- statement holds where its error has a value that is not below the route's bound.
example {vocabulary : Vocabulary} (model : Model vocabulary) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length)
    (direct : scheme.goals[position].reductions = [])
    {game : PropertyGame} (found : property model scheme.goals[position].property = some game)
    {played : Game} (plays : game scheme scheme.goals[position] = some played)
    (route : Route played [])
    (valued : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound ∧
        route.error budget [] ≤ bound) :
    GoalStatement model scheme position :=
  goalStatement_of_route model scheme position found plays route
    (fun _ => by rw [direct]; rfl) fun budget _ _ => valued budget

end DemonstrandumTests.Security.Line
