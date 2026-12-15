module

public import Demonstrandum.Theory.StateRestoration.Ahead

/-!
The law of cells drawn ahead, at a world whose state changes at each query and whose replies
read the state, and which takes note of each cell of the table by adding ten to its state.

There a cell drawn with no note commutes with each step of the world and with a whole run, and
a run in the world that draws a cell ahead before each cell, read afterwards, gives what the
run in the world with the table gives. A cell drawn with the world's note does not commute with
a step whose reply reads the state: drawn first, its note moves the state that the step reads.
-/

namespace DemonstrandumTests.Theory.StateRestoration.Ahead

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-- A world whose reply to a query is the number of queries before it, below the query's
bound, and which counts the query. -/
def reading : QueryImpl unifSpec (StateT Nat ProbComp) :=
  ⟨fun bound => StateT.mk fun count =>
    pure (⟨count % (bound + 1), Nat.mod_lt _ bound.succ_pos⟩, count + 1)⟩

/-- The world takes note of a cell by adding ten to its state. -/
def tenAtCell (_ : Bool) (count : Nat) : Nat := count + 10

-- The world's state changes at each query, and its reply reads the state.
example : (reading 100).run 3 = pure (3, 4) := rfl

/-- A run that asks the world, then a cell, then the world again. -/
def askAround : OracleComp (unifSpec + Table Bool Unit) (Fin 101 × Unit × Fin 101) := do
  let first ← liftM ((unifSpec + Table Bool Unit).query (.inl 100))
  let seed ← liftM ((unifSpec + Table Bool Unit).query (.inr true))
  let second ← liftM ((unifSpec + Table Bool Unit).query (.inl 100))
  pure (first, seed, second)

/-- Before each cell, the other cell is drawn ahead. -/
def otherAhead (key : Bool) : OracleComp (Table Bool Unit) Unit :=
  (fun _ => ()) <$> liftM ((Table Bool Unit).query (!key))

/-- A cell drawn with no note commutes with a step of the world that reads the state. -/
example : Commutes (silentCells (Seed := Unit) Nat false)
    (tableWorld reading tenAtCell (.inl 100)) :=
  silentCell_commutes_tableWorld reading tenAtCell false (.inl 100)

/-- Cells drawn with no note commute with the whole run. -/
example : Commutes (simulateQ (silentCells Nat) (otherAhead true))
    (simulateQ (tableWorld reading tenAtCell) askAround) :=
  silentCells_commutes_run reading tenAtCell (otherAhead true) askAround

/-- **The law at that world.** Drawn ahead with no note, a cell changes nothing that the run
gives, nor the world's state, nor what a later reading of the table gives. -/
example (read : Fin 101 × Unit × Fin 101 → Nat → OracleComp (Table Bool Unit) Unit) :=
  aheadWorld_read reading tenAtCell otherAhead askAround read (0, ∅)

/-- A cell drawn with the world's note does not commute with a step whose reply reads the
state: drawn first, the note moves the count that the step replies. -/
example : ¬ Commutes (tableWorld (Seed := Unit) reading tenAtCell (.inr false))
    (tableWorld reading tenAtCell (.inl 100)) := by
  intro commutes
  have same := (commutes (0, ∅)).map fun result => result.1.2.val
  simp [tableWorld, reading, StateT.run_bind] at same
  have sets := support_eq_of_evalDistEq same
  simp [tenAtCell, Set.ext_iff] at sets

end

end DemonstrandumTests.Theory.StateRestoration.Ahead
