module

public import Demonstrandum.Statement.Selection
public import Demonstrandum.Bridge.Safety

/-!
# What a successful selection fixes

The names and model are unique. A selected goal requires both the
installation checks and the goal-specific checks, regardless of whether
the eventual player issues any requests.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {a : Assembly v} {request : ModelRequest} {m : Model v}
  {scheme : Scheme Resolved} {position : Fin scheme.goals.length}

/-- Every function comes from looking up its full declaration in the unit list. -/
theorem Library.supplies (library : Library v) :
    FunctionMeanings.ofUnits (library.units.map UnitSpec.meanings) v.functions =
      some library.interpretation.functions :=
  (Option.some_get library.supplied).symm

namespace Assembly

theorem resolve_iff :
    a.resolve request = some m ↔ request = a.names ∧ a.valid = true ∧ m = a.model := by
  unfold resolve
  split
  next h => simp [h.1, h.2, eq_comm]
  next h => simp only [reduceCtorEq, false_iff]; tauto

theorem resolve_unique {other : Model v}
    (one : a.resolve request = some m) (two : a.resolve request = some other) : m = other :=
  Option.some.inj (one.symm.trans two)

theorem select_iff :
    a.select request scheme position = some m ↔
      request = a.names ∧ a.valid = true ∧ m = a.model ∧ m.coversGoal scheme position = true := by
  have selection : a.select request scheme position = some m ↔
      a.resolve request = some m ∧ m.coversGoal scheme position = true := by
    unfold select
    cases a.resolve request with
    | none => simp
    | some chosen =>
      by_cases h : chosen = m
      · subst chosen; simp
      · simp [h, apply_ite (· = some m)]
  rw [selection, resolve_iff, and_assoc, and_assoc]

theorem statement_iff :
    a.statement request scheme position ↔
      request = a.names ∧ a.valid = true ∧ a.model.coversGoal scheme position = true ∧
      GoalStatement a.model scheme position := by
  constructor
  · rintro ⟨_, chosen, claim⟩
    obtain ⟨names, valid, rfl, covered⟩ := select_iff.mp chosen
    exact ⟨names, valid, covered, claim⟩
  · rintro ⟨names, valid, covered, claim⟩
    exact ⟨_, select_iff.mpr ⟨names, valid, rfl, covered⟩, claim⟩

theorem refused (different : request ≠ a.names) : a.resolve request = none := by
  simp [resolve, different]

theorem false_of_refused (refusal : a.resolve request = none) :
    ¬ a.statement request scheme position := by
  rintro ⟨_, hit, _⟩
  simp [select, refusal] at hit

theorem routes (valid : a.valid = true) :
    Ownership.routes a.library.declarations a.names.services = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2

theorem disjoint (valid : a.valid = true) :
    (a.model.ideals.flatMap (·.provides)).Nodup := by
  have holds := routes valid
  simp only [Ownership.routes, Bool.and_eq_true, decide_eq_true_eq] at holds
  simpa only [names, List.flatMap_map, Function.comp_def, Ideal.provides] using holds.1.2

end Assembly

/-- Coverage transfers directly to the checked runner. -/
theorem Model.no_fault_of_covered (m : Model v)
    {stmt : Bool} {ns : List Nat} {r : Resolved} (covered : m.coversEntry stmt ns r = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt r ns) args)
    (plain : Val.anyHoldsHandle args = false) (initial final : m.world.State) :
    (.error .fault, final) ∉ support ((m.runs r ns args).run initial) := by
  simp only [coversEntry, Bool.and_eq_true, beq_iff_eq] at covered
  exact m.runs_no_fault initial stmt r covered.1.1 ns args covered.1.2 types plain covered.2 final

end

end Demonstrandum
