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

private theorem sound_inputs {s : Scheme Resolved} {g : Goal Resolved} {i : GameInputs}
    (ok : soundnessInputs s g = some i) :
    i.claim.hasValue = true ∧ i.proof.hasValue = true := by
  unfold soundnessInputs at ok
  split at ok
  · split at ok
    next inputs =>
      simp only [Bool.and_eq_true] at inputs
      cases ok
      exact ⟨inputs.1.1.2, inputs.1.2⟩
    · contradiction
  · contradiction

private theorem complete_inputs {s : Scheme Resolved} {g : Goal Resolved} {i : GameInputs}
    (ok : completenessInputs s g = some i) :
    i.claim.hasValue = true ∧ i.witness.hasValue = true := by
  unfold completenessInputs at ok
  cases first : soundnessInputs s g with
  | none => simp [first] at ok
  | some inputs =>
    simp only [first, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    · split at ok
      next well =>
        simp only [Bool.and_eq_true] at well
        cases ok
        exact ⟨(sound_inputs first).1, well.1.2⟩
      · contradiction
    · contradiction

/-- Selection never proves a bound merely because there are no players.
Even at a budget of zero, returning a fixed submission is possible. -/
theorem Model.game_of_covered (m : Model v)
    (covered : m.coversGoal scheme position = true) :
    let g := scheme.goals[position]
    ∃ maker game, property m g.property = some maker ∧ maker scheme g = some game ∧
      ∀ budget, ∃ player, game.within budget player := by
  have existsPlayer (game : Game) (output : Nonempty game.Output) (budget : Budget) :
      ∃ player, game.within budget player := by
    obtain ⟨value⟩ := output
    exact ⟨fun _ => pure value, fun _ _ _ => isQueryBoundP_pure _ _ _⟩
  have players := (Bool.and_eq_true_iff.mp covered).2
  simp only [coversPlayers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at players
  rcases players with ⟨sound, inputs⟩ | ⟨⟨complete, inputs⟩, _⟩
  · obtain ⟨i, ok⟩ := Option.isSome_iff_exists.mp inputs
    refine ⟨soundness m, m.sound scheme.verify scheme.goals[position].relation scheme.naturals
      i.claim i.proof i.witness,
      by rw [sound]; rfl,
      by rw [soundness, ok]; rfl, existsPlayer _ ?_⟩
    obtain ⟨claim, proof⟩ := sound_inputs ok
    exact nonemptyAtAll m.interpretation.inhabited [.bytes, i.claim, i.proof]
      (by simp [GroundTy.hasValueAll, GroundTy.hasValue, claim, proof])
  · obtain ⟨i, ok⟩ := Option.isSome_iff_exists.mp inputs
    refine ⟨completeness m, m.complete scheme.verify scheme.prove scheme.goals[position].relation
      scheme.naturals i.claim i.witness, by rw [complete]; rfl,
      by rw [completeness, ok]; rfl, existsPlayer _ ?_⟩
    obtain ⟨claim, witness⟩ := complete_inputs ok
    exact nonemptyAtAll m.interpretation.inhabited [.bytes, i.claim, i.witness]
      (by simp [GroundTy.hasValueAll, GroundTy.hasValue, claim, witness])

private theorem covered_error {ns : List Nat} {classes : List Key} {e : Error}
    (ok : Model.coversError ns classes e = true) (budget other : Budget)
    (same : ∀ key ∈ classes, budget key = other key) :
    ∃ value, errorAt ns budget [] e = some value ∧ errorAt ns other [] e = some value := by
  induction e with
  | ratio numerator denominator =>
    obtain ⟨⟨top, bottom⟩, terms⟩ := Option.isSome_iff_exists.mp
      (show (ratioTerms ns numerator denominator).isSome = true from ok)
    exact ⟨(top : ENNReal) / (bottom : ENNReal), by simp [errorAt, terms], by simp [errorAt, terms]⟩
  | count key =>
    have mem : key ∈ classes := by simpa [Model.coversError] using ok
    exact ⟨(budget key : ENNReal), rfl, by rw [same key mem]; rfl⟩
  | advantage => contradiction
  | add left right l r | mul left right l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_, leftValue, leftOther⟩ := l hl
    obtain ⟨_, rightValue, rightOther⟩ := r hr
    simp [errorAt, leftValue, rightValue, leftOther, rightOther]

/-- A selected goal has no unresolved solver obligations. At any budget
its error has a value, unchanged by budgets outside the charged classes. -/
theorem Model.bound_of_covered (m : Model v)
    (covered : m.coversGoal scheme position = true) (budget : Budget) :
    let g := scheme.goals[position]
    g.reductions = [] ∧ ∃ bound,
      errorAt scheme.naturals budget [] g.error = some bound ∧
      ∀ other : Budget, (∀ key ∈ m.classes.map (·.1), budget key = other key) →
        errorAt scheme.naturals other [] g.error = some bound := by
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp covered).1).2
  obtain ⟨bound, atBudget, _⟩ := covered_error valid budget budget (fun _ _ => rfl)
  refine ⟨?_, bound, atBudget, ?_⟩
  · simp only [coversGoal, Bool.and_eq_true, List.isEmpty_iff] at covered
    tauto
  · intro other same
    obtain ⟨_, equal, valued⟩ := covered_error valid budget other same
    exact valued.trans (equal.symm.trans atBudget)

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
