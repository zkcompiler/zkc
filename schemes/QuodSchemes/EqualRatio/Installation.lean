module

public import QuodSchemes.EqualRatio.Spec
public import Demonstrandum.Bridge.Selection

/-!
# Selection at both positions

Check the installation and the exact goal interfaces independently of
the proof of either security property.
-/

namespace QuodSchemes.EqualRatio

open Demonstrandum Quod.Datum

public section

variable (F : Type) [Field F] [DecidableEq F] [SampleableType F]

theorem names : (assembly F).names = request := rfl

theorem valid : (assembly F).valid = true := rfl

theorem approved : (assembly F).resolve request = some (model F) :=
  Assembly.resolve_iff.mpr ⟨(names F).symm, valid F, rfl⟩

variable [Fintype F]

theorem covered (position : Fin (scheme (Fintype.card F)).goals.length) :
    (model F).coversGoal (scheme (Fintype.card F)) position = true := by
  change Fin 2 at position
  fin_cases position
  · refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩, rfl⟩
    change (true && (ratioTerms [] (.literal 1) (.literal (Fintype.card F))).isSome) = true
    simp [ratioTerms, NatExpr.eval?, Fintype.card_ne_zero]
  · rfl

/-- The two goals carry the one relation of the scheme. -/
theorem one_relation (size : Nat) : oneRelation (scheme size) :=
  ⟨linkedRelation, by simp [scheme, goal, complete]⟩

theorem selected (position : Fin (scheme (Fintype.card F)).goals.length) :
    (assembly F).select request (scheme (Fintype.card F)) position = some (model F) :=
  Assembly.select_iff.mpr ⟨(names F).symm, valid F, rfl, covered F position⟩

theorem statement_iff (candidate : ModelRequest)
    (position : Fin (scheme (Fintype.card F)).goals.length) :
    statement F candidate position ↔
      candidate = request ∧ GoalStatement (model F) (scheme (Fintype.card F)) position := by
  rw [statement, Assembly.statement_iff, names, valid, show (assembly F).model = model F from rfl,
    covered]
  simp [one_relation]

end

end QuodSchemes.EqualRatio
