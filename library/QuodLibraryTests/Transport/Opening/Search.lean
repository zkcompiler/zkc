module

public import QuodLibraryTests.Transport.Opening.Services
public import Demonstrandum.Bridge.Opening.Search

/-! A search at the stage's tables of services: at the tree's table and at the table with no hash,
no player wins a search whose referee says of every submission that the player has not won
(`Tree.search_lost`, `Clear.search_lost`), by `Demonstrandum.Opening.ServiceTable.search_never` at
the tables' valid assemblies. -/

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

end QuodLibraryTests.Commitment.Premises

end
