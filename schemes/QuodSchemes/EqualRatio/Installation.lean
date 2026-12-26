module

public import QuodSchemes.EqualRatio.Code
public import Demonstrandum.Bridge.World.Assembly
public import Demonstrandum.Bridge.World.Coverage
public import Demonstrandum.Bridge.Goal.Route

/-!
# The registry at both positions

Check the installation, the admission of the scheme and the coverage of both goals
independently of the proof of either security property.
-/

namespace QuodSchemes.EqualRatio

open Demonstrandum Quod.Datum

public section

variable (F : Type) [Field F] [DecidableEq F] [SampleableType F]

theorem names : (assembly F).names = request := rfl

theorem valid : (assembly F).valid = true := rfl

/-- The assembly's names name no unit twice. -/
theorem distinct : (assembly F).names.units.Nodup := by
  rw [names]
  decide

theorem approved : (assembly F).resolve request = some (model F) :=
  Assembly.resolve_iff.mpr ⟨(names F).symm, valid F, rfl⟩

/-- The registry of the assembly denotes its one model at the request. -/
theorem denotes :
    (assembly F).registry.denotes (.ofNames request) = some {model F} :=
  (Assembly.denotes_ofNames (distinct F) request).trans (ite_eq_left ⟨(names F).symm, valid F⟩)

/-- The calling convention of the games at the scheme: a tag, the claim, the transcript, and
a field element as the witness. -/
theorem inputs (size : Nat) :
    (scheme size).inputs vocabulary .transcriptAndChannel = some ⟨claimG, transcriptG, fieldG⟩ := by
  unfold CheckedScheme.inputs
  rw [verifier_generated]
  cbv

/-- The calling convention of the prover at the scheme. -/
theorem proverInputs (size : Nat) :
    (scheme size).proverInputs vocabulary Deployments.transcriptAndChannel =
      some ⟨claimG, transcriptG, fieldG⟩ := by
  unfold CheckedScheme.proverInputs
  rw [inputs, prover_generated]
  cbv

/-- The model serves the wire, the draws and the challenge, over every field. -/
theorem served : (model F).serviceKeys =
    [Core.send.key, Core.coin.key, Core.sample.key, QuodLibrary.Hash.challenge.key] := rfl

/-- The model runs the generated verifier. -/
theorem verify_runs : (model F).runsCode false [] linkedVerify = true := by
  rw [Model.runsCode, served]
  decide +kernel

/-- The model runs the generated prover. -/
theorem prove_runs : (model F).runsCode false [] linkedProve = true := by
  rw [Model.runsCode, served]
  decide +kernel

variable [Fintype F]

/-- The goal of soundness is covered: the preparation gives the convention, and the error has a
value. -/
theorem covered_sound :
    (model F).covers .transcriptAndChannel (scheme (Fintype.card F)) ⟨0, Nat.zero_lt_two⟩ = true := by
  rw [(model F).covers_prepared (scheme := scheme (Fintype.card F))
    (position := ⟨0, Nat.zero_lt_two⟩) (template := soundness)
    (by simp [scheme, goal, Demonstrandum.property, Property.completeness, Property.soundness])
    (soundness_prepared (scheme _) (verifier_generated _) rfl (inputs _))]
  change ((((model F).runsCode false [] linkedVerify && true) && true && true && true) &&
    (ratioTerms [] (.literal 1) (.literal (Fintype.card F))).isSome) = true
  simp [verify_runs, ratioTerms, NatExpr.eval?, Fintype.card_ne_zero]

/-- The goal of completeness is covered: the preparation gives the convention and the prover. -/
theorem covered_complete :
    (model F).covers .transcriptAndChannel (scheme (Fintype.card F)) ⟨1, Nat.one_lt_two⟩ = true := by
  have offline : (scheme (Fintype.card F)).deployment.coins ≠ .channel := nofun
  rw [(model F).covers_prepared (scheme := scheme (Fintype.card F))
    (position := ⟨1, Nat.one_lt_two⟩) (template := completeness)
    (by simp [scheme, complete, Demonstrandum.property, Property.completeness])
    (completeness_prepared (scheme (Fintype.card F)) (verifier_generated _) (prover_generated _)
      rfl offline (proverInputs _))]
  change ((((model F).runsCode false [] linkedVerify &&
    ((model F).runsCode false [] linkedProve && true)) && true && true && true) && true) = true
  simp [verify_runs, prove_runs]

theorem covered (position : Fin (scheme (Fintype.card F)).goals.length) :
    (model F).covers .transcriptAndChannel (scheme (Fintype.card F)) position = true := by
  obtain ⟨index, bound⟩ := position
  match index, bound with
  | 0, _ => exact covered_sound F
  | 1, _ => exact covered_complete F
  | _ + 2, bound => exact absurd bound (by simp [scheme])

theorem statement_iff (candidate : ModelRequest)
    (position : Fin (scheme (Fintype.card F)).goals.length) :
    statement F candidate position ↔
      candidate = request ∧
        GoalStatement .transcriptAndChannel (model F) (scheme (Fintype.card F)) position := by
  unfold statement
  rw [Assembly.statement_iff (distinct F), names, valid,
    show (assembly F).model = model F from rfl,
    show (assembly F).deployments = .transcriptAndChannel from rfl, admitted, covered]
  simp

end

end QuodSchemes.EqualRatio
