module

public import Demonstrandum.Theory.Opening.SumOracle
public import Demonstrandum.Theory.Opening.Trim
import Demonstrandum.Theory.Route.Draws

/-!
# Handlers that keep the cache of the other primitive private

A player of the game over the sum of two primitives is a player of the game over the first
primitive under `LeftPrimitive.handler`. Draws, queries of the first primitive and declarations pass
through, and a query of the second primitive is answered by the random oracle of the second
primitive at a cache that the handler keeps as its own state.

`LeftPrimitive.steps` states that each step of the world of the player over the sum is the step of
the handler linked to the world over the first primitive (the probability library's
`QueryImpl.Stateful.link`), where the
state over the sum is split by `partition` (in `Opening.Trim`) into the second cache, kept
privately, and the state at the first primitive, with its log trimmed to the first side (`leftLog`,
in `Composition`). A query of either primitive is a step of its own random oracle at its own
cache (`LeftPrimitive.paired`, `RightPrimitive.paired`, in `Opening.SumOracle`), and a declaration
notes the root at the trimmed log (`note_trimmed`, in `Opening.Trim`). This is the hypothesis on
steps of `advantage_trimmed` (in `Opening.Trim`). `RightPrimitive.handler` and
`RightPrimitive.steps` are the same with the two primitives exchanged.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {κ : Type} {other : OracleSpec.{0, 0} κ}
variable [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]
variable [DecidableEq Label] [∀ l, DecidableEq (Com l)]

namespace LeftPrimitive

/-- A player over the sum of two primitives as a player over the first: a query of the second
primitive is answered by its random oracle at a cache kept as the handler's own state, and all
else passes through. -/
noncomputable def handler (Com : Label → Type) :
    QueryImpl (Services (prim + other) Com)
      (StateT other.QueryCache (OracleComp (Services prim Com))) :=
  ⟨fun
    | .inl n => StateT.mk fun cache =>
      (fun v => (v, cache)) <$> (liftM ((Services prim Com).query (.inl n)) : OracleComp _ _)
    | .inr (.inl (.inl t)) => StateT.mk fun cache =>
      (fun v => (v, cache)) <$> (liftM ((Services prim Com).query (.inr (.inl t))) : OracleComp _ _)
    | .inr (.inl (.inr t)) => StateT.mk fun cache =>
      liftComp ((other.randomOracle t).run cache) (Services prim Com)
    | .inr (.inr root) => StateT.mk fun cache =>
      (fun v => (v, cache)) <$>
        (liftM ((Services prim Com).query (.inr (.inr root))) : OracleComp _ _)⟩

/-- Each step of the world over the sum, its state split by `partition` at the first side, is
the step of `LeftPrimitive.handler` run in the world over the first primitive. -/
theorem steps (q : ℕ ⊕ ((ι ⊕ κ) ⊕ (l : Label) × Com l))
    (st : OracleTrace (prim + other) Com) :
    Prod.map id (partition leftLog QueryCache.fst QueryCache.snd) <$>
        (CommitmentPackage.extractionWorld (prim + other).randomOracle q).run st =
      ((QueryImpl.Stateful.link (handler Com)
        (CommitmentPackage.extractionWorld prim.randomOracle)) q).run
        (partition leftLog QueryCache.fst QueryCache.snd st) := by
  obtain ⟨cache, log, seen⟩ := st
  obtain ⟨⟨c, d⟩, rfl⟩ := (QueryCache.addEquiv prim other).surjective cache
  rcases q with n | (t | t) | root
  · simp only [link_apply_run, handler, StateT.run_mk, simulateQ_map, StateT.run_map,
      simulateQ_spec_query, Functor.map_map, CommitmentPackage.extractionWorld]
    rfl
  · simp only [CommitmentPackage.extractionWorld, CommitmentPackage.logged, StateT.run_mk,
      paired, bind_map_left, map_bind, map_pure, link_apply_run, handler, simulateQ_map,
      StateT.run_map,
      simulateQ_spec_query, partition, restrictTrace, Prod.map,
      append, leftLog]
    rfl
  · rw [link_apply_run]
    change _ = _ <$> (simulateQ (CommitmentPackage.extractionWorld prim.randomOracle)
      (liftComp ((other.randomOracle t).run d) (Services prim Com))).run _
    rw [run_simulateQ_liftComp _ (fun _ _ => rfl)]
    simp only [CommitmentPackage.extractionWorld, CommitmentPackage.logged, StateT.run_mk,
      RightPrimitive.paired, bind_map_left, map_bind, map_pure, Functor.map_map,
      partition, restrictTrace, Prod.map, append, leftLog]
    simp only [map_eq_bind_pure_comp, List.append_nil]
    rfl
  · simp only [link_apply_run, handler, StateT.run_mk, simulateQ_map, StateT.run_map,
      simulateQ_spec_query, CommitmentPackage.extractionWorld]
    simp [modify, Prod.map, partition, restrictTrace, note_trimmed]

end LeftPrimitive

namespace RightPrimitive

/-- A player over the sum of two primitives as a player over the second: a query of the first
primitive is answered by its random oracle at a cache kept as the handler's own state, and all
else passes through. -/
noncomputable def handler (Com : Label → Type) :
    QueryImpl (Services (prim + other) Com)
      (StateT prim.QueryCache (OracleComp (Services other Com))) :=
  ⟨fun
    | .inl n => StateT.mk fun cache =>
      (fun v => (v, cache)) <$> (liftM ((Services other Com).query (.inl n)) : OracleComp _ _)
    | .inr (.inl (.inl t)) => StateT.mk fun cache =>
      liftComp ((prim.randomOracle t).run cache) (Services other Com)
    | .inr (.inl (.inr t)) => StateT.mk fun cache =>
      (fun v => (v, cache)) <$>
        (liftM ((Services other Com).query (.inr (.inl t))) : OracleComp _ _)
    | .inr (.inr root) => StateT.mk fun cache =>
      (fun v => (v, cache)) <$>
        (liftM ((Services other Com).query (.inr (.inr root))) : OracleComp _ _)⟩

/-- Each step of the world over the sum, its state split by `partition` at the second side, is
the step of `RightPrimitive.handler` run in the world over the second primitive. -/
theorem steps (q : ℕ ⊕ ((ι ⊕ κ) ⊕ (l : Label) × Com l))
    (st : OracleTrace (prim + other) Com) :
    Prod.map id (partition rightLog QueryCache.snd QueryCache.fst) <$>
        (CommitmentPackage.extractionWorld (prim + other).randomOracle q).run st =
      ((QueryImpl.Stateful.link (handler Com)
        (CommitmentPackage.extractionWorld other.randomOracle)) q).run
        (partition rightLog QueryCache.snd QueryCache.fst st) := by
  obtain ⟨cache, log, seen⟩ := st
  obtain ⟨⟨c, d⟩, rfl⟩ := (QueryCache.addEquiv prim other).surjective cache
  rcases q with n | (t | t) | root
  · simp only [link_apply_run, handler, StateT.run_mk, simulateQ_map, StateT.run_map,
      simulateQ_spec_query, Functor.map_map, CommitmentPackage.extractionWorld]
    rfl
  · rw [link_apply_run]
    change _ = _ <$> (simulateQ (CommitmentPackage.extractionWorld other.randomOracle)
      (liftComp ((prim.randomOracle t).run c) (Services other Com))).run _
    rw [run_simulateQ_liftComp _ (fun _ _ => rfl)]
    simp only [CommitmentPackage.extractionWorld, CommitmentPackage.logged, StateT.run_mk,
      LeftPrimitive.paired, bind_map_left, map_bind, map_pure, Functor.map_map,
      partition, restrictTrace, Prod.map, append, rightLog]
    simp only [map_eq_bind_pure_comp, List.append_nil]
    rfl
  · simp only [CommitmentPackage.extractionWorld, CommitmentPackage.logged, StateT.run_mk,
      paired, bind_map_left, map_bind, map_pure, link_apply_run, handler, simulateQ_map,
      StateT.run_map,
      simulateQ_spec_query, partition, restrictTrace, Prod.map,
      append, rightLog]
    rfl
  · simp only [link_apply_run, handler, StateT.run_mk, simulateQ_map, StateT.run_map,
      simulateQ_spec_query, CommitmentPackage.extractionWorld]
    simp [modify, Prod.map, partition, restrictTrace, note_trimmed]

end RightPrimitive

end

end Demonstrandum.Opening
