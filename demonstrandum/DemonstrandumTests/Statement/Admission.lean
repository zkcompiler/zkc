module

import Demonstrandum.Bridge.Selection
import Demonstrandum.Bridge.Goal
import Demonstrandum.Theory.Route.Carried
import DemonstrandumTests.Support.Unwritten

/-!
The entry checks and total service coverage alone cannot exclude a missing
game or a vacuous player type. Exercise the checks at concrete entries.

The verifier returns the empty tuple, and its verdict is how its run ends. A verifier
that returns a Boolean, false or true, is checked and its operations are answered, and the
input check of the games refuses it. So does a declared key generation, and a scheme whose two
goals carry two relations is refused by the statement though each goal is covered.
-/

namespace DemonstrandumTests.Statement.Admission

open Demonstrandum Quod.Datum OracleSpec OracleComp

def vocabulary : Vocabulary := ⟨[], [], [], []⟩

def library : Library vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := []
  readers := ReadersAligned.empty rfl
  formats := DemonstrandumTests.unwritten _
  supplied := rfl

def install : Assembly vocabulary :=
  ⟨library, ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩, []⟩

/-- Code of the vocabulary with no slot. -/
def code (args : List Ty) (result : Ty) (body : Body) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, args, result, ⟨[], []⟩⟩, body } 0 [] [] [] []

/-- Code that gives the Boolean `value`. -/
def returning (value : Bool) (args : List Ty) : Resolved :=
  code args .bool (.mk [.compute .bool (.boolean value)] 0)

def yes (args : List Ty) : Resolved := returning true args

def reject : Body := .mk [.exit .reject, .compute Core.unit (.tuple [])] 0
def accept : Body := .mk [.compute Core.unit (.tuple [])] 0

/-- A verifier that accepts every input. -/
def accepting (args : List Ty) : Resolved := code args Core.unit accept

/-- A verifier of a Boolean proof: it rejects by the exit where the proof is false and returns
the empty tuple where it is true. -/
def deciding : Resolved :=
  code [.bytes, .bool, .bool] Core.unit (.mk [.branch Core.unit .boolean 0 [reject, accept]] 0)

def sample (claim proof witness : Ty) : Scheme Resolved :=
  let rel := yes [claim, witness]
  let goal : Goal Resolved :=
    ⟨Property.soundness, rel, none, [], .ratio (.literal 0) (.literal 1)⟩
  ⟨accepting [.bytes, claim, proof], yes [.bytes, claim, witness], none, [],
    [goal, { goal with property := Property.completeness }]⟩

def proper := { sample .bool .bool .bool with verify := deciding }
def noTag := { proper with verify := accepting [.bool, .bool] }
def noneBelow : Ty := .bounded (.literal 0)
def noClaim := sample noneBelow .bool .bool
def noProof := sample .bool noneBelow .bool
def wrongProof := sample .bool .bytes .bool
def noWitness := sample .bool .bool noneBelow

example : install.valid = true := rfl
example : deciding.checked vocabulary false = true := rfl
example : install.model.coversGoal proper ⟨0, Nat.zero_lt_two⟩ = true := rfl
example : install.model.coversGoal proper ⟨1, Nat.one_lt_two⟩ = true := rfl

example : install.model.coversGoal noTag ⟨0, Nat.zero_lt_two⟩ = false := rfl
example : soundness install.model noTag noTag.goals[0] = none := rfl
example : install.model.coversGoal noClaim ⟨0, Nat.zero_lt_two⟩ = false := rfl
example : install.model.coversGoal noProof ⟨0, Nat.zero_lt_two⟩ = false := rfl
example : install.model.coversGoal wrongProof ⟨1, Nat.one_lt_two⟩ = false := rfl
example : install.model.coversGoal noWitness ⟨1, Nat.one_lt_two⟩ = false := rfl

-- Soundness still asks the verifier alone. There is no player witness
-- in this game, and an empty witness type can describe a false claim.
example : install.model.coversGoal noWitness ⟨0, Nat.zero_lt_two⟩ = true := rfl
example : install.model.coversGoal wrongProof ⟨0, Nat.zero_lt_two⟩ = true := rfl

/-! ## The verdict is the end of the run -/

/-- The scheme whose verifier returns the Boolean `value` and has no exit. -/
def boolean (value : Bool) : Scheme Resolved :=
  { proper with verify := returning value [.bytes, .bool, .bool] }

-- A verifier that returns the Boolean false, or true, is checked, and its operations are
-- answered by the model's world; the input check of both games refuses it, so no goal of it
-- is covered.
example (value : Bool) :
    install.model.coversEntry false [] (returning value [.bytes, .bool, .bool]) = true := by
  cases value <;> rfl
example (value : Bool) : soundnessInputs (boolean value) proper.goals[0] = none := by
  cases value <;> rfl
example (value : Bool) : soundness install.model (boolean value) proper.goals[0] =
    none := by
  cases value <;> rfl
example (value : Bool) : completeness install.model (boolean value) proper.goals[1] =
    none := by
  cases value <;> rfl
example (value : Bool) (position : Fin (boolean value).goals.length) :
    install.model.coversGoal (boolean value) position = false := by
  change Fin 2 at position
  cases value <;> fin_cases position <;> rfl
example (value : Bool) :
    ¬ install.statement install.names (boolean value) ⟨0, Nat.zero_lt_two⟩ := by
  rw [Assembly.statement_iff]
  rintro ⟨_, _, _, impossible, _⟩
  cases value <;> exact Bool.false_ne_true impossible

-- The verifier of the proper scheme returns the empty tuple and rejects by the exit: the input
-- check gives the game's types.
example : soundnessInputs proper proper.goals[0] = some ⟨.bool, .bool, .bool⟩ := rfl
example : completenessInputs proper proper.goals[1] = some ⟨.bool, .bool, .bool⟩ := rfl

/-! ## A key generation -/

def withKeys := { proper with keys := some proper.prove }

-- Declared key generation is refused by the input check of the games, though no entry that a
-- game runs uses it.
example : soundnessInputs withKeys withKeys.goals[0] = none := rfl
example : install.model.coversGoal withKeys ⟨0, Nat.zero_lt_two⟩ = false := rfl
example : install.model.coversGoal withKeys ⟨1, Nat.one_lt_two⟩ = false := rfl
example : ¬ install.statement install.names withKeys ⟨0, Nat.zero_lt_two⟩ :=
  fun stated => nomatch (Assembly.statement_iff.mp stated).2.2.2.1

/-! ## One relation -/

/-- The proper scheme with the relation of its goal of completeness replaced by one that
relates nothing. -/
def twoRelations : Scheme Resolved :=
  { proper with goals :=
      [proper.goals[0], { proper.goals[1] with relation := returning false [.bool, .bool] }] }

theorem proper_one : oneRelation proper := ⟨yes [.bool, .bool], by simp [proper, sample]⟩

/-- The two relations differ: one gives true and the other false. -/
theorem differ : yes [.bool, .bool] ≠ returning false [.bool, .bool] := by
  intro same
  have bodies := congrArg (fun code : Resolved => match code with
    | .mk definition .. => definition.body) same
  simp [yes, returning, code] at bodies

theorem two_relations : ¬ oneRelation twoRelations := by
  rintro ⟨relation, all⟩
  have first := all _ (List.mem_cons_self ..)
  have second := all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact differ (first.trans second.symm)

-- Each goal is covered, and the scheme is refused at both positions: its relation is not one.
example : install.model.coversGoal twoRelations ⟨0, Nat.zero_lt_two⟩ = true := rfl
example : install.model.coversGoal twoRelations ⟨1, Nat.one_lt_two⟩ = true := rfl
example (position : Fin twoRelations.goals.length) :
    ¬ install.statement install.names twoRelations position :=
  fun stated => two_relations (Assembly.statement_iff.mp stated).2.2.1

/-! ## The statement of the proper scheme -/

open Classical in
/-- Every claim is related to a witness, so no player of the game of soundness wins. -/
theorem proper_sound : GoalStatement install.model proper ⟨0, Nat.zero_lt_two⟩ :=
  goalStatement_of_route install.model proper ⟨0, Nat.zero_lt_two⟩ (game := soundness install.model)
    rfl rfl
    (Route.ofBounded (error := fun _ => 0) fun _ player _ => le_of_eq (by
      refine (Game.search_advantage _ _ _ _ _ player).trans ?_
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun won mem winning => ?_
      rw [mem_support_bind_iff] at mem
      obtain ⟨⟨⟨tag, claim, proof, ⟨⟩⟩, state⟩, -, mem⟩ := mem
      erw [StateT.run'_eq, StateT.run_bind, map_bind, mem_support_bind_iff] at mem
      obtain ⟨outcome, -, mem⟩ := mem
      erw [StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at mem
      subst mem
      exact (of_decide_eq_true (Bool.and_eq_true_iff.mp winning).2) ⟨true, rfl⟩))
    (fun _ => rfl) (fun _ => .nil)
    fun _ _ _ => ⟨0, by simp [proper, sample, errorAt, ratioTerms, NatExpr.eval?], le_rfl⟩

-- A verifier that returns the empty tuple and rejects by the exit is admitted: the statement
-- holds at the assembly's names.
example : install.statement install.names proper ⟨0, Nat.zero_lt_two⟩ :=
  Assembly.statement_iff.mpr ⟨rfl, rfl, proper_one, rfl, proper_sound⟩

/-! ## The relation and the prover -/

-- Each entry checks in isolation. The relation must also refer to the
-- same claim and decide a Boolean, and the prover must take this witness.
def wrongResult : Resolved :=
  code [.bool, .bool] (.tuple []) (.mk [.compute (.tuple []) (.tuple [])] 0)

def withGoal (g : Goal Resolved) : Scheme Resolved := { proper with goals := [g] }

def allowed (g : Goal Resolved) : Bool :=
  install.model.coversGoal (withGoal g) ⟨0, Nat.zero_lt_one⟩

example : install.model.coversEntry true [] wrongResult = true := rfl
example : allowed { proper.goals[0] with relation := wrongResult } = false := rfl
example : allowed { proper.goals[0] with relation := yes [.bytes, .bool] } = false := rfl
example : install.model.coversGoal { proper with prove := yes [.bytes, .bool, .bytes] }
    ⟨1, Nat.one_lt_two⟩ = false := rfl

-- A checked entry needs the actual number of natural arguments.
example : install.model.coversEntry false [2] proper.verify = false := rfl
example : install.select install.names { proper with naturals := [2] }
    ⟨0, Nat.zero_lt_two⟩ = none := rfl

-- Sampling is available to ordinary code. A relation may not expose
-- the port, even when it never uses the permission.
def withSampling (args : List Ty) (result : Ty) (ask : Bool) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, args, result, ⟨[Core.sample.key], []⟩⟩
        body := .mk [if ask then .op .bool Core.sample.key ⟨[], [.bool]⟩ []
                     else .compute .bool (.boolean true),
                   .compute result (.tuple [])] 0 } 0 [] [] [] []

def withSamplingRelation (ask : Bool) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, [.bool, .bool], .bool, ⟨[Core.sample.key], []⟩⟩
        body := .mk [if ask then .op .bool Core.sample.key ⟨[], [.bool]⟩ []
                     else .compute .bool (.boolean true)] 0 } 0 [] [] [] []

example : install.model.coversGoal
    { proper with verify := withSampling [.bytes, .bool, .bool] Core.unit true }
    ⟨0, Nat.zero_lt_two⟩ = true := rfl
example (ask : Bool) : install.model.coversEntry true [] (withSamplingRelation ask) = true := by
  cases ask <;> rfl
example (ask : Bool) : allowed { proper.goals[0] with
    relation := withSamplingRelation ask } = false := by
  cases ask <;> rfl

-- Additional obligations cannot disappear from an otherwise valid game.
example : allowed proper.goals[0] = true := rfl
example : allowed { proper.goals[0] with property := Property.knowledge } = false := rfl
example : allowed { proper.goals[0] with construction := some (proper.prove, key% "extra") } =
    false := rfl
example : allowed { proper.goals[0] with reductions := [⟨proper.prove, key% "unknown", []⟩] } =
    false := rfl

-- Check rejection at selection, even when every entry is individually valid.
example : install.model.coversEntry false [] noClaim.verify = true := rfl
example : install.model.coversEntry true [] noClaim.goals[0].relation = true := rfl

example : install.select install.names noClaim ⟨0, Nat.zero_lt_two⟩ = none := rfl
example : ¬ install.statement install.names noProof ⟨0, Nat.zero_lt_two⟩ := by
  rw [Assembly.statement_iff]
  rintro ⟨_, _, _, impossible, _⟩
  exact Bool.false_ne_true impossible

example (pos : Fin proper.goals.length) (valid : install.model.coversGoal proper pos = true) :
    let g := proper.goals[pos]
    ∃ maker game, property install.model g.property = some maker ∧ maker proper g = some game ∧
      ∃ player, game.within (fun _ => 0) player := by
  obtain ⟨maker, game, one, two, within⟩ := install.model.game_of_covered valid
  exact ⟨maker, game, one, two, within _⟩

-- Strict evaluation applies even to a subexpression multiplied by zero.
private def withError (e : Error) := withGoal { proper.goals[0] with error := e }

private def refused (e : Error) : Prop :=
  install.select install.names (withError e) ⟨0, Nat.zero_lt_one⟩ = none

example : refused (.ratio (.literal 1) (.literal 0)) := rfl
example : refused (.ratio (.parameter 0) (.literal 1)) := rfl
example : refused (.ratio (.literal 1) (.index 0)) := rfl
example : refused (.ratio (.sub (.literal 2) (.literal 3)) (.literal 1)) := rfl
example : refused (.mul (.ratio (.literal 0) (.literal 1))
    (.add (.ratio (.literal 1) (.literal 1))
      (.ratio (.literal 1) (.div (.literal 4) (.literal 0))))) := rfl
example : refused (.mul (.ratio (.literal 0) (.literal 1)) (.count (key% "unknown"))) := rfl
example : refused (.advantage 0) := rfl

example : Model.coversError [4] []
    (.ratio (.sub (.parameter 0) (.literal 4)) (.parameter 0)) = true := rfl

-- Even a supplied problem with a matching name gives no solver.
noncomputable def problem : Game := install.model.sound proper.verify proper.goals[0].relation [] .bool .bool .bool
noncomputable def declaration : UnitSpec library.carrier where
  declarations := ⟨⟨key% "unit", 1⟩, vocabulary, vocabulary⟩
  functions := ()
  problems := [(key% "problem", problem)]

noncomputable def withProblem : Assembly vocabulary :=
  ⟨{ library with units := [declaration], supplied := rfl }, install.sampling, []⟩
def reduced := { proper with goals := [{ proper.goals[0] with
    reductions := [⟨proper.verify, key% "problem", []⟩], error := .advantage 0 }] }
example : withProblem.resolve withProblem.names = some withProblem.model := rfl
example : withProblem.select withProblem.names proper ⟨0, Nat.zero_lt_two⟩ = none := rfl
example : withProblem.select withProblem.names reduced ⟨0, Nat.zero_lt_one⟩ = none := rfl

-- The reduction is refused even when the error never refers to it.
example : withProblem.select withProblem.names
    (withGoal { proper.goals[0] with reductions := reduced.goals[0].reductions })
    ⟨0, Nat.zero_lt_one⟩ = none := rfl

end DemonstrandumTests.Statement.Admission
