module

public import QuodLibraryTests.Transport.Opening.Services
public import Demonstrandum.Bridge.Opening.Search

/-! A search at the stage's tables of services: at the tree's table and at the table with no hash,
no player wins a search whose referee says of every submission that the player has not won
(`Tree.search_lost`, `Clear.search_lost`), by `Demonstrandum.Opening.ServiceTable.search_never` at
the tables' valid assemblies.

The premise on the referee is needed. Where the referee says of every submission that the player has
won, every player wins with certainty, at the tree's table too (`Tree.search_won`). -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

/-- At the tree's table, no player wins a search that no submission wins. -/
theorem Tree.search_lost
    (player : (Tree.services.model.search fun _ : Unit => pure false).Player) :
    (Tree.services.model.search fun _ : Unit => pure false).advantage player = 0 :=
  Tree.services.search_never Tree.serviceInstalled _
    (fun _ _ _ won member => by simpa using member) player

/-- At the table with no hash, no player wins a search that no submission wins. -/
theorem Clear.search_lost
    (player : (Clear.services.model.search fun _ : Unit => pure false).Player) :
    (Clear.services.model.search fun _ : Unit => pure false).advantage player = 0 :=
  Clear.services.search_never Clear.serviceInstalled _
    (fun _ _ _ won member => by simpa using member) player

/-- A search whose referee always says yes is won with certainty, by every player. -/
theorem search_won {Index : Type} (oracles : OracleSpec.{0, 0} Index) {State Output : Type}
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (classes : List (Key × (Index → Bool))) (player : Unit → OracleComp oracles Output) :
    (Game.search oracles world initial (pure ((), ())) (fun _ _ => pure true) 0 classes).advantage
      player = 1 := by
  rw [Game.search_advantage]
  simp

/-- The control of the premise on the referee: at the tree's table, every player wins with certainty
a search whose referee says of every submission that the player has won. -/
theorem Tree.search_won
    (player : (Tree.services.model.search fun _ : Unit => pure true).Player) :
    (Tree.services.model.search fun _ : Unit => pure true).advantage player = 1 :=
  Premises.search_won _ _ _ _ player

end QuodLibraryTests.Commitment.Premises

end
