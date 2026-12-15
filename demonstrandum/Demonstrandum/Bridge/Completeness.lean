module

public import Demonstrandum.Bridge.OracleTable

/-!
# A search game that no player wins

A game of completeness is won where the honest run of a related claim does not accept. At a
table with a single random function, where the referee says no player has won from every state
of the random function, no player wins: the game is the game of the table's search, in which every
state that the player leaves is the state of some cache (`OracleTable.advantage`), and there the
referee never says the player won (`OracleTable.search_never`).

Where the referee is the verdict of a run of a process at the world, and wins only where that run
leaves a cache that holds a seed of a missing kind and at most a number of cells that the player
did not ask, a player within a budget wins with at most the chance of a missing seed for each
query of the random function that the budget allows and each of those cells
(`OracleTable.search_missing`); the test module `DemonstrandumTests.Bridge.Missing` attains the
bound and shows that the count of cells and the run are needed. Two caches have the same state
only where they are the same (`OracleTable.state_injective`).

SKELETON: real, but for the bound of a search game whose referee wins only at a missing seed
(`OracleTable.search_missing`), which is owed: the potential argument over the player's run and
the referee's.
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

set_option warn.sorry false in
/-- **A search game whose referee wins only at a missing seed**: where the referee is the verdict
of a run of a process at the world, and every outcome of that run, from the state of a cache,
that the verdict counts as won leaves the state of a later cache that holds a missing seed and
holds at most `extra` cells that the first did not, every player within a budget wins with at
most the chance of a missing seed for each query of the random function that the budget allows
and each of those cells. The player's queries and the run's new cells are each answered by a
seed drawn afresh, which is missing with at most that chance, and the referee wins only where
one of them is.

The count of new cells is what the bound uses: a referee whose process asks the random function
at a cell that the player did not ask, and wins where the seed there is missing, leaves a
missing seed whenever it wins, and at a budget of no query its advantage is the chance of a
missing seed, the bound with one cell and above the bound with no cell. That the referee is a
run is what it uses too: a referee that writes a missing seed into the cache and wins there is
above the bound. The test module `DemonstrandumTests.Bridge.Missing` proves the instance and
both controls.

HOLE(completeness.missing): that the advantage is at most the number of queries that the budget
allows of the random function, and the number of new cells, times the chance of a missing seed:
the game is the game of the table's search (`OracleTable.advantage`, `Game.search_advantage`),
whose player asks at most that many cells (`OracleTable.within_budget`), and over the player's
run and the referee's run at the world, each drawing a seed at a cell not asked before, a
potential of the chance times the cells drawn bounds the chance that the cache ends holding a
missing seed with at most that many cells (`OracleComp.prEvent_bind_and_le_of_potential`). -/
theorem search_missing (valid : a.assembly.valid = true) {A α : Type}
    (check : A → StateT a.model.world.State ProbComp Bool)
    (process : A → Process a.model.interpretation α) (verdict : A → Except Ending α → Bool)
    (isRun : ∀ given,
      check given = verdict given <$> Execution.run a.model.services (process given))
    (missing : Seed → Prop) (miss : ENNReal)
    (rare : Pr{let seed ← $ᵗ Seed}[missing seed] ≤ miss) (extra : Nat)
    (leaves : ∀ given cache, ∀ ended ∈ support ((Execution.run a.model.services
        (process given)).run (a.state cache)), verdict given ended.1 = true →
      ∃ last, ended.2 = a.state last ∧ (∃ x seed, last x = some seed ∧ missing seed) ∧
        ∃ cells : List X, cells.length ≤ extra ∧
          ∀ x, last x ≠ none → cache x = none → x ∈ cells)
    (budget : Budget) (player : (a.model.search check).Player)
    (held : (a.model.search check).within budget player) :
    (a.model.search check).advantage player ≤
      ((budget a.charge + extra : Nat) : ENNReal) * miss := by
  sorry

end OracleTable

end

end Demonstrandum
