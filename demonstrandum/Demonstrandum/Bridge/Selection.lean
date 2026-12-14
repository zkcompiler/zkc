module

public import Demonstrandum.Statement.Registry
public import Demonstrandum.Bridge.Safety
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Checked.HandleValues
import Demonstrandum.Semantics.Signature

/-!
# What a successful selection fixes

The names and model are unique. The statement at an assembly is the statement over its
registry of one model, and it requires both the installation checks and the goal-specific
checks, regardless of whether the eventual player issues any requests. The same checks
establish that the scheme follows the calling convention of the games, that every submission
feeds the entries well-typed data and that a returned proof is suitable for the verifier.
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

/-- The statement at an assembly: the request is the assembly's names, the assembly is
valid, the scheme has one relation, the assembly's model covers the goal, and the goal's
statement holds at that model. -/
theorem statement_iff :
    a.statement request scheme position ↔
      request = a.names ∧ a.valid = true ∧ oneRelation scheme ∧
        a.model.coversGoal scheme position = true ∧ GoalStatement a.model scheme position := by
  unfold statement
  by_cases known : request = a.names ∧ a.valid = true
  · rw [stated_singleton_iff ((a.registry_ofNames request).trans (ite_eq_left known))]
    exact ⟨fun holds => ⟨known.1, known.2, holds⟩, fun holds => holds.2.2⟩
  · exact ⟨fun stated => absurd stated
        (not_stated_of_none ((a.registry_ofNames request).trans (ite_eq_right known))),
      fun ⟨names, valid, _⟩ => absurd ⟨names, valid⟩ known⟩

/-- The statement at an assembly, by the selection of its model: the scheme has one relation,
the assembly selects a model at the request and the goal, and the goal's statement holds at
it. -/
theorem statement_iff_select :
    a.statement request scheme position ↔
      oneRelation scheme ∧ ∃ installed, a.select request scheme position = some installed ∧
        GoalStatement installed scheme position := by
  rw [statement_iff]
  constructor
  · rintro ⟨names, valid, one, covered, claim⟩
    exact ⟨one, _, select_iff.mpr ⟨names, valid, rfl, covered⟩, claim⟩
  · rintro ⟨one, _, chosen, claim⟩
    obtain ⟨names, valid, rfl, covered⟩ := select_iff.mp chosen
    exact ⟨names, valid, one, covered, claim⟩

theorem refused (different : request ≠ a.names) : a.resolve request = none := by
  simp [resolve, different]

theorem false_of_refused (refusal : a.resolve request = none) :
    ¬ a.statement request scheme position := by
  rw [statement_iff]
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

private structure VerifierInputs (s : Scheme Resolved) (i : GameInputs) : Prop where
  keys : s.keys = none
  result : s.verify.signature.result.eval s.naturals [] [] = .tuple []
  parameters : parametersAt s.verify s.naturals = [.bytes, i.claim, i.proof]
  claimData : i.claim.isData = true
  proofData : i.proof.isData = true
  witnessData : i.witness.isData = true
  claim : i.claim.hasValue = true
  proof : i.proof.hasValue = true

private structure ProverInputs (s : Scheme Resolved) (g : Goal Resolved) (i : GameInputs) : Prop where
  verifier : soundnessInputs s g = some i
  parameters : parametersAt s.prove s.naturals = [.bytes, i.claim, i.witness]
  result : s.prove.signature.result.eval s.naturals [] [] = i.proof
  witness : i.witness.hasValue = true

private theorem sound_inputs {s : Scheme Resolved} {g : Goal Resolved} {i : GameInputs}
    (ok : soundnessInputs s g = some i) :
    VerifierInputs s i := by
  unfold soundnessInputs at ok
  split at ok
  · split at ok
    next inputs =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, GroundTy.same_eq_true] at inputs
      cases ok
      obtain ⟨⟨⟨⟨⟨⟨keys, result⟩, _⟩, data⟩, claim⟩, proof⟩, _⟩ := inputs
      simp only [GroundTy.isDataAll, Bool.and_eq_true] at data
      exact ⟨keys, result, by assumption, data.1, data.2.1, data.2.2.1, claim, proof⟩
    · contradiction
  · contradiction

private theorem complete_inputs {s : Scheme Resolved} {g : Goal Resolved} {i : GameInputs}
    (ok : completenessInputs s g = some i) :
    ProverInputs s g i := by
  unfold completenessInputs at ok
  cases first : soundnessInputs s g with
  | none => simp [first] at ok
  | some inputs =>
    simp only [first, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    · split at ok
      next well =>
        simp only [Bool.and_eq_true, GroundTy.same_eq_true] at well
        cases ok
        refine ⟨first, ?_, well.2.symm, well.1.2⟩
        rwa [well.1.1.1, well.1.1.2]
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
    have inputs := sound_inputs ok
    exact nonemptyAtAll m.interpretation.inhabited [.bytes, i.claim, i.proof]
      (by simp [GroundTy.hasValueAll, GroundTy.hasValue, inputs.claim, inputs.proof])
  · obtain ⟨i, ok⟩ := Option.isSome_iff_exists.mp inputs
    refine ⟨completeness m, m.complete scheme.verify scheme.prove scheme.goals[position].relation
      scheme.naturals i.claim i.witness, by rw [complete]; rfl,
      by rw [completeness, ok]; rfl, existsPlayer _ ?_⟩
    have inputs := complete_inputs ok
    have claim := (sound_inputs inputs.verifier).claim
    exact nonemptyAtAll m.interpretation.inhabited [.bytes, i.claim, i.witness]
      (by simp [GroundTy.hasValueAll, GroundTy.hasValue, claim, inputs.witness])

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
theorem Model.result_of_covered (m : Model v)
    {stmt : Bool} {ns : List Nat} {r : Resolved} (covered : m.coversEntry stmt ns r = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt r ns) args)
    (plain : Val.anyHoldsHandle args = false) (initial : m.world.State)
    {final : m.world.State} {result : Except Ending (Val m.interpretation.carrier)}
    (hit : (result, final) ∈ support ((m.runs r ns args).run initial)) :
    Execution.ValidResult (Reads m.interpretation (r.signature.result.eval ns [] [])) result := by
  simp only [coversEntry, Bool.and_eq_true, beq_iff_eq] at covered
  exact Execution.validResult_of_check m.services initial stmt r covered.1.1 ns args
    covered.1.2 types plain covered.2 hit

/-- No execution in the support of a covered run can fault. -/
theorem Model.no_fault_of_covered (m : Model v)
    {stmt : Bool} {ns : List Nat} {r : Resolved} (covered : m.coversEntry stmt ns r = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt r ns) args)
    (plain : Val.anyHoldsHandle args = false) (initial final : m.world.State) :
    (.error .fault, final) ∉ support ((m.runs r ns args).run initial) :=
  fun hit => m.result_of_covered covered args types plain initial hit rfl

private theorem verifier_safe {i : GameInputs} (covered : m.coversGoal scheme position = true)
    (inputs : VerifierInputs scheme i)
    (given : ElAll m.interpretation.carrier [.bytes, i.claim, i.proof])
    (initial final : m.world.State) :
    (.error .fault, final) ∉ support ((m.runs scheme.verify scheme.naturals
      (encodeAll m.interpretation.carrier _ given)).run initial) := by
  have entry : m.coversEntry false scheme.naturals scheme.verify = true := by
    simp only [Model.coversGoal, Bool.and_eq_true] at covered
    tauto
  refine m.no_fault_of_covered entry _ ?_ (anyHoldsHandle_encodeAll _ _ ?_ given) initial final
  · rw [inputs.parameters]
    exact readsAll_encodeAll _ _ _
  · simp [GroundTy.isDataAll, GroundTy.isData, inputs.claimData, inputs.proofData]

/-- A covered goal of either property has the input check of soundness. -/
private theorem inputs_of_covered (covered : m.coversGoal scheme position = true) :
    (soundnessInputs scheme scheme.goals[position]).isSome = true := by
  have players := (Bool.and_eq_true_iff.mp covered).2
  simp only [Model.coversPlayers, Bool.or_eq_true, Bool.and_eq_true] at players
  rcases players with ⟨_, inputs⟩ | ⟨⟨_, inputs⟩, _⟩
  · exact inputs
  · obtain ⟨i, ok⟩ := Option.isSome_iff_exists.mp inputs
    exact Option.isSome_iff_exists.mpr ⟨i, (complete_inputs ok).verifier⟩

/-- For either property, every submission of the verifier's input type
runs without a fault in any state. The player owes no access proof. -/
theorem Model.verifier_safe_of_covered (m : Model v)
    (covered : m.coversGoal scheme position = true) :
    ∃ i, soundnessInputs scheme scheme.goals[position] = some i ∧
      ∀ (given : ElAll m.interpretation.carrier [.bytes, i.claim, i.proof])
        (initial final : m.world.State),
        (.error .fault, final) ∉ support ((m.runs scheme.verify scheme.naturals
          (encodeAll m.interpretation.carrier _ given)).run initial) := by
  obtain ⟨i, ok⟩ := Option.isSome_iff_exists.mp (inputs_of_covered covered)
  exact ⟨i, ok, verifier_safe covered (sound_inputs ok)⟩

/-- A covered goal is of a scheme that follows the calling convention of the games: it
declares no key generation, and its verifier returns the empty tuple at the scheme's
naturals. -/
theorem Model.convention_of_covered (m : Model v)
    (covered : m.coversGoal scheme position = true) :
    scheme.keys = none ∧ scheme.verify.signature.result.eval scheme.naturals [] [] = .tuple [] := by
  obtain ⟨i, ok⟩ := Option.isSome_iff_exists.mp (inputs_of_covered covered)
  exact ⟨(sound_inputs ok).keys, (sound_inputs ok).result⟩

/-- A goal over a registry with admission is of a scheme that follows the calling convention
of the games. -/
theorem Stated.convention {registry : Registry v} {request : ArgumentRequest}
    (stated : Stated registry request scheme position) :
    scheme.keys = none ∧ scheme.verify.signature.result.eval scheme.naturals [] [] = .tuple [] :=
  let ⟨_, _, _, ⟨model, member⟩, holds⟩ := stated
  model.convention_of_covered (holds model member).1

/-- On every completeness submission the prover cannot fault. If it returns,
its actual output reads at the proof type and feeds the verifier safely in
the state the prover left. Neither conclusion requires a related witness. -/
theorem Model.honest_safe_of_covered (m : Model v)
    (covered : m.coversGoal scheme position = true)
    (complete : scheme.goals[position].property = Property.completeness) :
    ∃ i, completenessInputs scheme scheme.goals[position] = some i ∧
      ∀ (given : ElAll m.interpretation.carrier [.bytes, i.claim, i.witness])
        (initial next : m.world.State) (result : Except Ending (Val m.interpretation.carrier)),
        (result, next) ∈ support ((m.runs scheme.prove scheme.naturals
          (encodeAll m.interpretation.carrier _ given)).run initial) →
        Execution.ValidResult (fun made => Reads m.interpretation i.proof made ∧
          ∀ final, (.error .fault, final) ∉ support ((m.runs scheme.verify scheme.naturals
            [encode m.interpretation.carrier .bytes given.1,
             encode m.interpretation.carrier i.claim given.2.1, made]).run next)) result := by
  have players := (Bool.and_eq_true_iff.mp covered).2
  have distinct : (Property.completeness == Property.soundness) = false := rfl
  simp only [coversPlayers, complete, distinct, Bool.false_and, Bool.false_or, Bool.and_eq_true,
    beq_self_eq_true, true_and] at players
  obtain ⟨i, ok⟩ := Option.isSome_iff_exists.mp players.1
  have inputs := complete_inputs ok
  have verifier := sound_inputs inputs.verifier
  have plain : GroundTy.isDataAll [.bytes, i.claim, i.witness] = true := by
    simp [GroundTy.isDataAll, GroundTy.isData, verifier.claimData, verifier.witnessData]
  refine ⟨i, ok, ?_⟩
  intro given initial next result hit
  have types : ReadsAll m.interpretation (parametersAt scheme.prove scheme.naturals)
      (encodeAll m.interpretation.carrier _ given) := by
    rw [inputs.parameters]
    exact readsAll_encodeAll _ _ _
  have safe := m.result_of_covered players.2 _ types
    (anyHoldsHandle_encodeAll _ _ plain given) initial hit
  rw [inputs.result] at safe
  cases result with
  | error => exact safe
  | ok made =>
    refine ⟨safe, ?_⟩
    obtain ⟨proof, decoded⟩ := Option.isSome_iff_exists.mp
      (show Reads m.interpretation i.proof made from safe)
    rw [← Provenance.reencode _ _ _ decoded]
    exact verifier_safe covered verifier (given.1, given.2.1, proof, ()) next

end

end Demonstrandum
