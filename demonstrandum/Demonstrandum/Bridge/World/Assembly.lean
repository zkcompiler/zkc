module

public import Demonstrandum.Statement.Registry

/-!
# What an approved assembly fixes

An assembly resolves its own names alone, and to its one model. The statement at an assembly is
the statement over its registry of one model: the request of its names is accepted where the
names name no unit twice, and the statement asks admission of the scheme, the validity of the
assembly and the model's coverage of the goal, regardless of whether the eventual player issues
any requests.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {a : Assembly v} {deployment : Deployment} {request : ModelRequest}
  {m : Model v} {scheme : CheckedScheme} {position : Fin scheme.goals.length}

namespace Assembly

theorem resolve_iff :
    a.resolve request = some m ↔ request = a.names ∧ a.valid = true ∧ m = a.model := by
  unfold resolve
  split
  next h => simp [h.1, h.2, eq_comm]
  next h => simp only [reduceCtorEq, false_iff]; tauto

/-- The registry of an assembly whose names name no unit twice, at a request of names with no
argument: the assembly's model where the names are the assembly's and the assembly is valid,
and none otherwise. -/
theorem denotes_ofNames (distinct : a.names.units.Nodup) (names : ModelRequest) :
    a.registry.denotes (.ofNames names) =
      if names = a.names ∧ a.valid = true then some {a.model} else none := by
  cases accepted : a.registry.accepts (.ofNames names)
  · rw [Registry.denotes_of_refused accepted]
    have apart : names ≠ a.names := by
      rintro rfl
      rw [a.accepts_ofNames distinct] at accepted
      cases accepted
    simp [apart]
  · exact a.registry_ofNames names accepted

/-- The statement at an assembly whose names name no unit twice: the request is the assembly's
names, the assembly is valid, the scheme is admitted at the deployment, the assembly's model covers
the goal there, and the goal's statement holds there at that model. -/
theorem statement_iff (distinct : a.names.units.Nodup) :
    a.statement deployment request scheme position ↔
      request = a.names ∧ a.valid = true ∧ scheme.admitted v deployment = true ∧
        a.model.covers deployment scheme position = true ∧
          GoalStatement deployment a.model scheme position := by
  unfold statement
  by_cases known : request = a.names ∧ a.valid = true
  · rw [stated_singleton_iff ((denotes_ofNames distinct request).trans (ite_eq_left known))]
    exact ⟨fun holds => ⟨known.1, known.2, holds⟩, fun holds => holds.2.2⟩
  · exact ⟨fun stated => absurd stated
        (not_stated_of_refused ((denotes_ofNames distinct request).trans (ite_eq_right known))),
      fun ⟨names, valid, _⟩ => absurd ⟨names, valid⟩ known⟩

theorem refused (different : request ≠ a.names) : a.resolve request = none := by
  simp [resolve, different]

theorem false_of_refused (distinct : a.names.units.Nodup) (refusal : a.resolve request = none) :
    ¬ a.statement deployment request scheme position := by
  rw [statement_iff distinct]
  rintro ⟨names, valid, _⟩
  rw [resolve_iff.mpr ⟨names, valid, rfl⟩] at refusal
  cases refusal

theorem routes (valid : a.valid = true) :
    Ownership.routes a.library.declarations a.names.services = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2

theorem disjoint (valid : a.valid = true) :
    (a.model.ideals.flatMap (·.provides)).Nodup := by
  have holds := routes valid
  simp only [Ownership.routes, Bool.and_eq_true, decide_eq_true_eq] at holds
  simpa only [names, List.flatMap_map, Function.comp_def, Ideal.provides] using holds.1.2

end Assembly

end

end Demonstrandum
