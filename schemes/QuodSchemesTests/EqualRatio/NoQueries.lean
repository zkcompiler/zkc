module

import QuodSchemes.EqualRatio.Soundness

/-!
The extra challenge in the soundness bound is necessary even when the player
asks nothing. With both bases zero, the first claimed product cannot be one.
The all-zero proof nevertheless passes exactly when the verifier draws zero.
-/

namespace QuodSchemesTests.EqualRatio.NoQueries

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodSchemes.EqualRatio QuodSchemes.EqualRatio.Soundness

variable (F : Type) [Field F] [DecidableEq F] [SampleableType F] [Fintype F]

omit [SampleableType F] [Fintype F] in
example (x : F) :
    ¬ relates (interpretation F) linkedRelation []
        [ofClaim F 0 0 1 0, ofField F x] := by
  rw [relates_iff]
  simp

noncomputable def fixed : (game F (Fintype.card F)).Player :=
  fun _ => pure (.empty, ((0 : F), (0 : F), (1 : F), (0 : F), ()),
    (((0 : F), (0 : F), ()), (0 : F), ()), ())

theorem no_queries : (game F (Fintype.card F)).within (fun _ => 0) (fixed F) :=
  fun _ _ _ => isQueryBoundP_pure _ _ _

theorem exact_success :
    (game F (Fintype.card F)).advantage (fixed F) = 1 / Fintype.card F := by
  refine (Game.search_advantage _ _ _ _ _ (fixed F)).trans ?_
  unfold fixed
  erw [simulateQ_pure, StateT.run_pure, pure_bind, StateT.run'_eq]
  have eq := referee_code F (Fintype.card F) .empty 0 0 1 0 0 0 0 ∅
  have start : (model F).world.initial = carry F ((), ((), ∅)) := rfl
  rw [start]
  refine (congrArg (fun play : ProbComp Bool => Pr{let won ← play}[won = true]) eq).trans ?_
  let cells := Cells (Protocol.Claim F) (Protocol.Said F) F
  have fresh : (∅ : cells.QueryCache) (cellOf F ((0, 0, 1, 0), (0, 0))) = none := rfl
  erw [QueryImpl.withCaching_run_none _ fresh, uniformSampleImpl_apply]
  calc _ = Pr{let c ← $ᵗ F}[c = 0] := by
          simp [cells, Cells, Protocol.checks, Protocol.related, eq_comm]
       _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]

/-- The actual bound at the selected goal equals the winning probability. -/
example :
    (game F (Fintype.card F)).within (fun _ => 0) (fixed F) ∧
    errorAt (scheme (Fintype.card F)).naturals (fun _ => 0) []
        ((scheme (Fintype.card F)).goals.get ⟨0, Nat.zero_lt_two⟩).error =
      some ((game F (Fintype.card F)).advantage (fixed F)) := by
  refine ⟨no_queries F, ?_⟩
  rw [exact_success]
  simp [scheme, goal, errorAt, ratioTerms, NatExpr.eval?, Fintype.card_ne_zero]

end QuodSchemesTests.EqualRatio.NoQueries
