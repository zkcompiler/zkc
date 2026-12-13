module

import Demonstrandum.Bridge.Selection
import DemonstrandumTests.Support.Unwritten

/-!
The entry checks and total service coverage alone cannot exclude a missing
game or a vacuous player type. Exercise the checks at concrete entries.
-/

namespace DemonstrandumTests.Statement.Admission

open Demonstrandum Quod.Datum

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

def yes (args : List Ty) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, args, .bool, ⟨[], []⟩⟩
        body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

def sample (claim proof witness : Ty) : Scheme Resolved :=
  let rel := yes [claim, witness]
  let goal : Goal Resolved :=
    ⟨Property.soundness, rel, none, [], .ratio (.literal 0) (.literal 1)⟩
  ⟨yes [.bytes, claim, proof], yes [.bytes, claim, witness], none, [],
    [goal, { goal with property := Property.completeness }]⟩

def proper := sample .bool .bool .bool
def noTag := { proper with verify := yes [.bool, .bool] }
def noneBelow : Ty := .bounded (.literal 0)
def noClaim := sample noneBelow .bool .bool
def noProof := sample .bool noneBelow .bool
def wrongProof := sample .bool .bytes .bool
def noWitness := sample .bool .bool noneBelow

example : install.valid = true := rfl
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

-- Each entry checks in isolation. The relation must also refer to the
-- same claim and decide a Boolean, and the prover must take this witness.
def wrongResult : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, [.bool, .bool], .tuple [], ⟨[], []⟩⟩
        body := .mk [.compute (.tuple []) (.tuple [])] 0 } 0 [] [] [] []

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
def withSampling (args : List Ty) (ask : Bool) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, args, .bool, ⟨[Core.sample.key], []⟩⟩
        body := .mk [if ask then .op .bool Core.sample.key ⟨[], [.bool]⟩ []
                     else .compute .bool (.boolean true)] 0 } 0 [] [] [] []

example : install.model.coversGoal { proper with verify := withSampling [.bytes, .bool, .bool] true }
    ⟨0, Nat.zero_lt_two⟩ = true := rfl
example (ask : Bool) : install.model.coversEntry true [] (withSampling [.bool, .bool] ask) = true := by
  cases ask <;> rfl
example (ask : Bool) : allowed { proper.goals[0] with
    relation := withSampling [.bool, .bool] ask } = false := by
  cases ask <;> rfl

-- Additional obligations cannot disappear from an otherwise valid game.
example : allowed proper.goals[0] = true := rfl
example : allowed { proper.goals[0] with property := Property.knowledge } = false := rfl
example : allowed { proper.goals[0] with construction := some (proper.prove, key% "extra") } =
    false := rfl
example : allowed { proper.goals[0] with reductions := [⟨proper.prove, key% "unknown", []⟩] } =
    false := rfl
example : install.model.coversGoal { proper with keys := some proper.prove }
    ⟨0, Nat.zero_lt_two⟩ = false := rfl

-- Check rejection at selection, even when every entry is individually valid.
example : install.model.coversEntry false [] noClaim.verify = true := rfl
example : install.model.coversEntry true [] noClaim.goals[0].relation = true := rfl

example : install.select install.names noClaim ⟨0, Nat.zero_lt_two⟩ = none := rfl
example : ¬ install.statement install.names noProof ⟨0, Nat.zero_lt_two⟩ := by
  rw [Assembly.statement_iff]
  rintro ⟨_, _, impossible, _⟩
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
