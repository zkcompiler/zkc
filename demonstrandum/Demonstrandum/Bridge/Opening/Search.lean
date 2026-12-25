module

public import Demonstrandum.Bridge.Opening.Entry

/-!
# A search game at a table of services that no player wins

A game of completeness is won where the honest run of a related claim does not accept. At a table
of services, where the referee says no player has won from the state of every two caches, of the
line's cells and of the hashes, no player wins (`ServiceTable.search_never`): the player's queries
are carried by the table's handler onto a game whose world holds the two caches, each operation by
the step of its service (`ServiceTable.step`), and there the referee reads the state of the two
caches.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

namespace ServiceTable

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- **A search game at a table of services that no player wins**: where the referee, from the state
of every two caches of the line's cells and of the hashes, never says the player won, every
player's advantage is zero. -/
theorem search_never (valid : a.assembly.valid = true) {B : Type}
    (check : B → StateT a.model.world.State ProbComp Bool)
    (never : ∀ given lineCache hashCache,
      ∀ won ∈ support ((check given).run' (a.state lineCache hashCache)), won = false)
    (player : (a.model.search check).Player) :
    (a.model.search check).advantage player = 0 := by
  let finish : B → StateT (a.prim.QueryCache × (Table X Seed).QueryCache) ProbComp Bool :=
    fun given => StateT.mk fun state =>
      (fun won => (won, state)) <$> (check given).run' (a.carry ((), state))
  have carried := advantage_translated_map a.handler ()
    (a.model.world.narrow a.model.asked_provided).handler a.model.world.initial (pure ((), ()))
    (fun _ => check) (tableWorld (drawsAnd a.prim.randomOracle) (fun _ state => state)) (∅, ∅)
    (pure ((), ())) (fun _ => finish) id 0 a.model.classes [] a.carry
    (congrArg (fun s => (pure (((), ()), s) : ProbComp _)) a.carry_empty)
    (by
      rintro ⟨op, asked⟩ ⟨⟩ ⟨hashCache, lineCache⟩
      exact a.step valid _ (fun _ _ => rfl) op asked hashCache lineCache)
    (by
      rintro ⟨⟩ given ⟨⟩ state
      simp only [finish, StateT.run'_eq, StateT.run_mk, Functor.map_map]
      rfl)
    player
  change (a.model.search check).advantage player = 0
  unfold Model.search at carried ⊢
  rw [carried]
  refine (Game.search_advantage _ _ _ _ _ _).trans ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won inside => ?_
  simp only [support_bind, Set.mem_iUnion] at inside
  obtain ⟨played, -, inside⟩ := inside
  simp only [finish, StateT.run'_eq, StateT.run_mk, Functor.map_map, support_map,
    Set.mem_image] at inside
  obtain ⟨said, inside, rfl⟩ := inside
  simp [never _ (OracleTable.project id played.2.2) played.2.1 said.1
    (by rw [StateT.run'_eq, support_map]; exact ⟨said, inside, rfl⟩)]

end ServiceTable

end

end Demonstrandum.Opening
