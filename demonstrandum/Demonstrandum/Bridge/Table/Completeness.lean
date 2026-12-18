module

public import Demonstrandum.Bridge.Table.OracleTable

/-!
# A search game that no player wins

A game of completeness is won where the honest run of a related claim does not accept. At a
table with a single random function, where the referee says no player has won from every state
of the random function, no player wins: the game is the game of the table's search, in which every
state that the player leaves is the state of some cache (`OracleTable.advantage`), and there the
referee never says the player won (`OracleTable.search_never`).

Two caches have the same state only where they are the same (`OracleTable.state_injective`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

namespace OracleTable

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : OracleTable v X Seed)

/-- Two caches of the table's random function have the same state only where they are the same. -/
theorem state_injective : Function.Injective a.state := by
  intro first second same
  simp only [OracleTable.state, Model.state, Ideal.single] at same
  cases same
  rfl

/-- **A search game of a table that no player wins**: where the referee, from the state of every
cache of the table's random function, never says the player won, every player's advantage is
zero. -/
theorem search_never (valid : a.assembly.valid = true) {A : Type}
    (check : A → StateT a.model.world.State ProbComp Bool)
    (never : ∀ given cache, ∀ won ∈ support ((check given).run' (a.state cache)), won = false)
    (player : (a.model.search check).Player) :
    (a.model.search check).advantage player = 0 := by
  let finish : A → StateT (TableState X Seed) ProbComp Bool := fun given =>
    StateT.mk fun table =>
      (fun won => (won, table)) <$> (check given).run' (a.state (project id table.2))
  rw [a.advantage id valid Function.injective_id check finish id
    (fun given cache => by simp [finish, StateT.run'_eq, StateT.run_mk, Functor.map_map])
    player]
  refine (Game.search_advantage _ _ _ _ _ _).trans ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won inside => ?_
  simp only [support_bind, Set.mem_iUnion] at inside
  obtain ⟨played, -, inside⟩ := inside
  simp only [finish, StateT.run'_eq, StateT.run_mk, Functor.map_map, support_map,
    Set.mem_image] at inside
  obtain ⟨said, inside, rfl⟩ := inside
  simp [never _ _ said.1 (by rw [StateT.run'_eq, support_map]; exact ⟨said, inside, rfl⟩)]

end OracleTable

end

end Demonstrandum
