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

-- A string that is no line is answered from a table of the built player's own, which it
-- fills by a draw of its own: the built player of a player that asks the empty string makes
-- one draw and asks no cell. So the law of the route is of games whose classes count no draw
-- and whose world answers a draw as a draw.
example : line.toStateRestoration (rest := noOracle) (fun _ => (fun _ => ()) <$> hashes []) () =
    (fun _ => ()) <$>
      (liftM (((unifSpec + noOracle) + Cells Nat Nat Bool).query (.inl (.inl 1))) :
        OracleComp ((unifSpec + noOracle) + Cells Nat Nat Bool) (Fin 2)) := rfl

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
    (fun _ => by rw [direct]; rfl) (fun _ => by rw [direct]; exact .nil)
    fun budget _ _ => valued budget

/-! ## What a reduction's solver may ask -/

/-- A budget of four queries of the class `hashed` and of nothing else. -/
def four : Budget := fun counted => if counted = key% "hashed" then 4 else 0

-- The counts of a reduction are a budget of the problem's classes: over the scheme's
-- naturals and the budget of the goal's player; nothing of a class that is not listed.
example : ((countsAt [3] four [(key% "asked", .add (.queries key% "hashed") (.natural (.parameter 0)))]).map
    fun counts => [counts key% "asked", counts key% "other"]) = some [7, 0] := by decide
example : ((countsAt [3] four [(key% "asked", .mul (.queries key% "hashed") (.queries key% "hashed"))]).map
    (· key% "asked")) = some 16 := by decide
-- A count that has no value gives no budget: nothing is within it.
example : (countsAt [0] four
    [(key% "asked", .natural (.sub (.parameter 0) (.literal 1)))]).isNone = true := by decide

-- A goal with one reduction: its statement from a route to the problem's game, where the
-- reduction's code builds the route's player and states counts that are not below the
-- route's. The route's own fact that the built player is within its counts is what holds
-- the solver to the stated ones.
example {vocabulary : Vocabulary} (model : Model vocabulary) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) (reduction : Reduction Resolved)
    (one : scheme.goals[position].reductions = [reduction])
    {game : PropertyGame} (found : property model scheme.goals[position].property = some game)
    {played problem : Game} (plays : game scheme scheme.goals[position] = some played)
    (route : Route played [problem])
    (built : ∀ player, solvers model [reduction] played player =
      some [⟨problem, route.constructions.1.build player⟩])
    (stated : ∀ budget, ∃ counts, countsAt scheme.naturals budget reduction.counts = some counts ∧
      ∀ counted, route.constructions.1.counts budget counted ≤ counts counted)
    (valued : ∀ budget player, played.within budget player → ∃ bound,
      errorAt scheme.naturals budget (route.constructions.advantages player)
          scheme.goals[position].error = some bound ∧
        route.error budget (route.constructions.advantages player) ≤ bound) :
    GoalStatement model scheme position :=
  goalStatement_of_route model scheme position found plays route
    (fun player => by rw [one]; exact built player)
    (fun budget => by rw [one]; exact .cons (stated budget) .nil) valued

end DemonstrandumTests.Security.Line
