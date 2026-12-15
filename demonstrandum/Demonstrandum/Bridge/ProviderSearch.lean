module

public import Demonstrandum.Bridge.ProviderEntry
import Demonstrandum.Bridge.RandomOracle

/-!
# A search game at a table of two services that no player wins

A game of completeness is won where the honest run of a related claim does not accept. At a
table of two random functions, the line's hash and a provider's primitive (`ProviderTable`), where
the referee says no player has won from the state of every pair of caches, no player wins: the
player's queries are carried by the built player's handler onto a game whose world holds the two
caches, each operation by the step of its service (`ProviderTable.step`), and there the referee
reads the state of the two caches (`ProviderTable.search_never`). The proof is the proof at a
table of one service (`OracleTable.search_never`), with the handler, the carried state and the
step of two services; it rests on the step of the primitive's service (`provider.entry`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

namespace ProviderTable

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [SampleableType D] (a : ProviderTable v X Seed A D)

/-- **A search game at a table of two services that no player wins**: where the referee, from
the state of every pair of caches of the line's hash and of the primitive's, never says the player
won, every player's advantage is zero. -/
theorem search_never (valid : a.assembly.valid = true) {B : Type}
    (check : B → StateT a.model.world.State ProbComp Bool)
    (never : ∀ given lineCache hashCache,
      ∀ won ∈ support ((check given).run' (a.state lineCache hashCache)), won = false)
    (player : (a.model.search check).Player) :
    (a.model.search check).advantage player = 0 := by
  let finish : B → StateT ((A →ₒ D).QueryCache × (Table X Seed).QueryCache) ProbComp Bool :=
    fun given => StateT.mk fun state =>
      (fun won => (won, state)) <$> (check given).run' (a.carry ((), state))
  have carried := advantage_translated_map a.handler ()
    (a.model.world.narrow a.model.asked_provided).handler a.model.world.initial (pure ((), ()))
    (fun _ => check) (tableWorld (drawsAnd (A →ₒ D).randomOracle) (fun _ state => state)) (∅, ∅)
    (pure ((), ())) (fun _ => finish) id 0 a.model.classes [] a.carry rfl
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
  simp [never _ _ _ said.1 (by rw [StateT.run'_eq, support_map]; exact ⟨said, inside, rfl⟩)]

end ProviderTable

end

end Demonstrandum
