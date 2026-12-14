module

import QuodSchemes.EqualRatio.Soundness
import VCVio.EvalDist.Monad.Branch

/-!
One query to the challenge oracle. When the first challenge is zero,
submit the same false claim. Otherwise change just the claim. Both use
the same commitment and response. Only the second case gets a new draw.
-/

namespace QuodSchemesTests.EqualRatio.OneQuery

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodSchemes.EqualRatio QuodSchemes.EqualRatio.Soundness
open QuodLibrary.Hash (Asked)

variable (F : Type) [Field F] [DecidableEq F] [SampleableType F] [Fintype F]

private abbrev publicOps := restrict (interpretation F) (within (model F).asked)
private def first : (publicOps F).Domain := ⟨asks F 0 0 1 0 0 0, rfl⟩

private def submission (u v : F) : (game F (Fintype.card F)).Output :=
  (.empty, ((0 : F), (0 : F), u, v, ()), (((0 : F), (0 : F), ()), (0 : F), ()), ())

noncomputable def strategy : (game F (Fintype.card F)).Player := fun _ =>
  (fun c : F => if c = 0 then submission F 1 0 else submission F 0 1) <$>
    (liftM ((publicOps F).query (first F)) : OracleComp (publicOps F) F)

theorem cost (budget : Budget) :
    (game F (Fintype.card F)).within budget (strategy F) ↔ 0 < budget oracle := by
  let entry := (game F (Fintype.card F)).classes[0]'(Nat.zero_lt_succ 0)
  have single : (game F (Fintype.card F)).classes = [entry] := rfl
  constructor
  · intro bounded
    have step := bounded () entry (by rw [single, List.mem_singleton])
    unfold strategy at step
    erw [isQueryBoundP_map_iff, isQueryBoundP_query_iff] at step
    exact step rfl
  · intro positive _ item mem
    rw [single, List.mem_singleton] at mem
    subst item
    unfold strategy
    erw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    exact fun _ => positive

private noncomputable def chance : ProbComp Bool := (fun c : F => decide (c = 0)) <$> ($ᵗ F)

/-- The referee reuses the first draw exactly on the branch that submits the first claim. -/
private theorem plays_once :
    (game F (Fintype.card F)).advantage (strategy F) =
      Pr{let won ← ($ᵗ F : ProbComp F) >>= fun c =>
        if c = 0 then pure true else chance F}[won = true] := by
  refine (Game.search_advantage _ _ _ _ _ (strategy F)).trans ?_
  have start : (model F).world.initial = stateOf F [] [] ∅ := rfl
  have fresh : (∅ : (Asked F →ₒ F).QueryCache) ((0, 0, 1, 0), (0, 0)) = none := rfl
  unfold strategy first
  erw [simulateQ_map, StateT.run_map, simulateQ_spec_query, start, World.narrow_handler,
    world_challenge, QueryImpl.withCaching_run_none _ fresh, uniformSampleImpl_apply,
    bind_map_left, bind_map_left, bind_map_left]
  refine congrArg (fun p : ProbComp Bool => Pr{let won ← p}[won = true]) ?_
  refine bind_congr fun c => ?_
  let cells := Cells (Protocol.Claim F) (Protocol.Said F) F
  let index := cellOf F ((0, 0, 1, 0), (0, 0))
  let held := (∅ : cells.QueryCache).cacheQuery index c
  have update : stateOf F [] []
      ((∅ : (Asked F →ₒ F).QueryCache).cacheQuery ((0, 0, 1, 0), (0, 0)) c) =
      carry F held :=
    congrArg (stateOf F [] [])
      (OracleTable.project_store (cellOf F) (cellOf_injective F) ∅ _ c).symm
  dsimp only [Prod.map_fst, Prod.map_snd, id_eq, StateT.run'_eq]
  rw [update]
  by_cases zero : c = 0
  · subst c
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine (referee_code F _ .empty 0 0 1 0 0 0 0 held).trans ?_
    have hit : held index = some 0 := by simp [held]
    erw [QueryImpl.withCaching_run_some _ hit]
    simp [Protocol.checks, Protocol.related]
  · rw [ite_eq_right zero, ite_eq_right zero]
    refine (referee_code F _ .empty 0 0 0 1 0 0 0 held).trans ?_
    have miss : held (cellOf F ((0, 0, 0, 1), (0, 0))) = none := by
      simp [held, index, cellOf]
    erw [QueryImpl.withCaching_run_none _ miss, uniformSampleImpl_apply]
    simp [chance, cells, Cells, Protocol.checks, Protocol.related, eq_comm]

/-- The probability for this strategy. It need not attain the one-query bound. -/
theorem success :
    let p : ENNReal := 1 / Fintype.card F
    (game F (Fintype.card F)).advantage (strategy F) = p + (1 - p) * p := by
  rw [plays_once, prEvent_bind_ite, prEvent_not_eq_one_sub]
  have rate : Pr{let c ← ($ᵗ F : ProbComp F)}[c = 0] = 1 / Fintype.card F := by
    rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
  have again : Pr{let won ← chance F}[won = true] = 1 / Fintype.card F := by
    simpa [chance] using rate
  rw [rate, again]
  simp

end QuodSchemesTests.EqualRatio.OneQuery
