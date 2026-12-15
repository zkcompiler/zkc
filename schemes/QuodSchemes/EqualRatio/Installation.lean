module

public import QuodSchemes.EqualRatio.Code
public import Demonstrandum.Bridge.Assembly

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
  rfl

/-- The calling convention of the prover at the scheme. -/
theorem proverInputs (size : Nat) :
    (scheme size).proverInputs vocabulary Deployments.transcriptAndChannel =
      some ⟨claimG, transcriptG, fieldG⟩ := by
  unfold CheckedScheme.proverInputs
  rw [inputs, prover_generated]
  rfl

variable [Fintype F]

theorem covered (position : Fin (scheme (Fintype.card F)).goals.length) :
    (model F).covers .transcriptAndChannel (scheme (Fintype.card F)) position = true := by
  change Fin 2 at position
  unfold Model.covers
  rw [verifier_generated, prover_generated, inputs, proverInputs]
  fin_cases position
  · change (true && (ratioTerms [] (.literal 1) (.literal (Fintype.card F))).isSome) = true
    simp [ratioTerms, NatExpr.eval?, Fintype.card_ne_zero]
  · rfl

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
