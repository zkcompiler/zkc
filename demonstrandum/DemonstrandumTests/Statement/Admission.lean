module

import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coverage
import Demonstrandum.Bridge.Goal.Knowledge
import Demonstrandum.Theory.Route.Carried
import Quod.Datum.Equality
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Generic

/-!
The checks of admission and coverage at concrete checked schemes of code written by hand. The
verifier and the prover of each are written by hand and read by the reader of the tests
(`fixedReader`), in the registry of an assembly whose units supply it (`fixedDeployments`, the
registry of `installWith`, whose library has the unit of the tests), which every check names.
The providers of a deployment are chosen for exactly the kinds of oracle message that the stages
declare: a provider for a kind that no stage declares is refused, as is a declared kind with no
provider or with two.

The verifier returns the empty tuple, and its verdict is how its run ends. A verifier that
returns a Boolean, false or true, is checked and its operations are answered, and the calling
convention of the games refuses it, so no template gives its game and no model covers it. A
scheme has one relation, which every template reads; its keys are the program of its setup
stage, which the games run before the claim is chosen. The four ways a statement fails stay
apart: a malformed scheme, a refused request, a model that does not cover the goal, a false
goal. A goal with a reduction to a problem of the model holds where the identity part builds
its solver; the stand-in that built no solver made every such goal false.

An extractor is checked code at the port of an extractor: at the scheme's naturals, with no
operation, given the tag, the claim and the proof and giving a witness. Checked code of another
port is refused by the template of knowledge. Three outcomes of a template stay apart: it
refuses the goal and gives no game; it gives the game and the statement is false; it gives the
game and a reduction's part builds no solver.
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
  ⟨library, ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩,
    []⟩

/-- The library of the unit of the tests, which supplies the reader of the tests at a verifier
and a prover and declares nothing. -/
def libraryWith (verify prove : Resolved) : Library vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [fixedUnit _ verify prove]
  readers := ReadersAligned.empty rfl
  formats := DemonstrandumTests.unwritten _
  supplied := rfl

/-- The assembly whose units supply the reader of the tests at a verifier and a prover. Its
registry of deployments is `fixedDeployments verify prove`, and its model is the one of
`install`. -/
def installWith (verify prove : Resolved) : Assembly vocabulary :=
  ⟨libraryWith verify prove,
    ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩, []⟩

/-- The names of every assembly of the unit of the tests. -/
def request : ModelRequest := ⟨[fixedUnitName], [], []⟩

example (verify prove : Resolved) : (installWith verify prove).names = request := rfl
example (verify prove : Resolved) :
    (installWith verify prove).deployments = fixedDeployments verify prove := rfl
example (verify prove : Resolved) : (installWith verify prove).model = install.model := rfl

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

/-- Bodies that stop, giving the empty tuple and a Boolean. -/
def stops : Body := .mk [.exit .stop, .compute Core.unit (.tuple [])] 0
def stopsGiving : Body := .mk [.exit .stop, .compute .bool (.boolean true)] 0

/-- Code whose body gives a Boolean and whose signature says bytes. -/
def unchecked : Resolved :=
  code [.bytes, .bool, .bool] .bytes (.mk [.compute .bool (.boolean true)] 0)

/-- A verifier that accepts every input. -/
def accepting (args : List Ty) : Resolved := code args Core.unit accept

/-- A verifier of a Boolean proof: it rejects by the exit where the proof is false and returns
the empty tuple where it is true. -/
def deciding : Resolved :=
  code [.bytes, .bool, .bool] Core.unit (.mk [.branch Core.unit .boolean 0 [reject, accept]] 0)

def soundGoal : Goal Resolved := ⟨Property.soundness, none, [], .ratio (.literal 0) (.literal 1)⟩
def completeGoal : Goal Resolved := { soundGoal with property := Property.completeness }

def sample (claim witness : Ty) : CheckedScheme :=
  fixedScheme vocabulary claim (yes [claim, witness]) [] [soundGoal, completeGoal]

/-- The registry of a sample: a verifier that accepts every proof, and a prover. -/
def sampled (claim proof witness : Ty) : Deployments :=
  fixedDeployments (accepting [.bytes, claim, proof]) (yes [.bytes, claim, witness])

/-- The scheme of a Boolean claim and witness. -/
def proper : CheckedScheme :=
  fixedScheme vocabulary .bool (yes [.bool, .bool]) [] [soundGoal, completeGoal]

/-- The registry whose verifier is given. -/
def verifying (verify : Resolved) : Deployments :=
  fixedDeployments verify (yes [.bytes, .bool, .bool])

def properAt := verifying deciding
def noTag := verifying (accepting [.bool, .bool])
def noneBelow : Ty := .bounded (.literal 0)
def noClaim := sampled noneBelow .bool .bool
def noProof := sampled .bool noneBelow .bool
def wrongProof := sampled .bool .bytes .bool
def noWitness := sampled .bool .bool noneBelow

def first : Fin proper.goals.length := ⟨0, Nat.zero_lt_two⟩
def second : Fin proper.goals.length := ⟨1, Nat.one_lt_two⟩

example : install.valid = true := rfl
example : deciding.checked vocabulary false = true := rfl
example : proper.admitted vocabulary properAt = true := by decide +kernel
example : install.model.covers properAt proper first = true := by decide +kernel
example : install.model.covers properAt proper second = true := by decide +kernel

example : install.model.covers noTag proper first = false := by decide +kernel
example (budget : Budget) : soundness.play noTag install.model proper none budget = none :=
  soundness_of_refused install.model proper (by decide +kernel) none budget
example : install.model.covers noClaim (sample noneBelow .bool) first = false := by
  decide +kernel
example : install.model.covers noProof (sample .bool .bool) first = false := by decide +kernel
example : install.model.covers wrongProof (sample .bool .bool) second = false := by
  decide +kernel
example : install.model.covers noWitness (sample .bool noneBelow) second = false := by
  decide +kernel

-- Soundness still asks the verifier alone. There is no player witness
-- in this game, and an empty witness type can describe a false claim.
example : install.model.covers noWitness (sample .bool noneBelow) first = true := by
  decide +kernel
example : install.model.covers wrongProof (sample .bool .bool) first = true := by
  decide +kernel

/-! ## Admission of the scheme -/

-- A scheme has one or two stages, of which the last is the claim's.
example : { proper with stages := [] }.admitted vocabulary properAt = false := by decide +kernel
example : { proper with stages := proper.stages ++ proper.stages ++ proper.stages }.admitted
    vocabulary properAt = false := by decide +kernel
-- The generated verifier and the generated prover are each checked code that cannot stop: a
-- verifier or a prover that stops is checked code and is refused, and so is a prover that is no
-- checked code, whose body gives a Boolean where its signature says bytes.
example : (code [.bytes, .bool, .bool] Core.unit stops).checked vocabulary = true ∧
    (code [.bytes, .bool, .bool] Core.unit stops).stopFree = false := by decide +kernel
example : proper.admitted vocabulary (verifying (code [.bytes, .bool, .bool] Core.unit stops)) =
    false := by decide +kernel
example : (code [.bytes, .bool, .bool] .bool stopsGiving).checked vocabulary = true := by
  decide +kernel
example : proper.admitted vocabulary (fixedDeployments deciding
    (code [.bytes, .bool, .bool] .bool stopsGiving)) = false := by decide +kernel
example : proper.admitted vocabulary (fixedDeployments deciding unchecked) = false := by
  decide +kernel
-- The claim's stage is at the scheme's naturals.
example : { proper with naturals := [2] }.admitted vocabulary properAt = false := by
  decide +kernel
-- The relation gives a Boolean of the claim and a witness, and asks nothing.
def wrongResult : Resolved :=
  code [.bool, .bool] (.tuple []) (.mk [.compute (.tuple []) (.tuple [])] 0)
example : { proper with relation := wrongResult }.admitted vocabulary properAt = false := by
  decide +kernel
example : { proper with relation := yes [.bytes, .bool] }.admitted vocabulary properAt = false := by
  decide +kernel

/-- The check of a relation, with its claim compared with the claim of the stage at the naturals of
the scheme, however the two are written. -/
def shapedAt (v : Vocabulary) (scheme : CheckedScheme) : Bool :=
  match scheme.claimStage, scheme.relation.signature.parameters with
  | some stage, [claim, _] =>
    scheme.relation.checked v true &&
      scheme.relation.signature.naturals == scheme.naturals.length &&
      scheme.relation.signature.interface.keys.isEmpty &&
      (claim.eval scheme.naturals [] []).same
        (stage.source.signature.claim.eval scheme.naturals [] []) &&
      (scheme.relation.signature.result.eval scheme.naturals [] []).same .bool
  | _, _ => false

/-- **Which relations are taken is decided by the claims at the naturals of the scheme**: that two
claims written alike are taken without a look at them there takes no other scheme. -/
theorem relationShaped_eq (v : Vocabulary) (scheme : CheckedScheme) :
    scheme.relationShaped v = shapedAt v scheme := by
  have alike (first second : Ty) : (first == second ||
      (first.eval scheme.naturals [] []).same (second.eval scheme.naturals [] [])) =
        (first.eval scheme.naturals [] []).same (second.eval scheme.naturals [] []) := by
    by_cases same : first = second
    · rw [same, beq_self_eq_true, Bool.true_or, GroundTy.same_self]
    · rw [beq_false_of_ne same, Bool.false_or]
  unfold CheckedScheme.relationShaped shapedAt
  rcases scheme.claimStage, scheme.relation.signature.parameters with
    ⟨_ | stage, _ | ⟨claim, _ | ⟨_, _ | _⟩⟩⟩ <;> simp only [alike]

/-- A scheme with one natural, whose claim is as many Booleans, with a relation at a claim. -/
def countedAt (count : Nat) (claim : Ty) : CheckedScheme :=
  fixedScheme vocabulary (.sequence .bool (.parameter 0))
    (.mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
           signature := ⟨1, [claim, .bool], .bool, ⟨[], []⟩⟩
           body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []) [count] [soundGoal]

-- The relation's claim is written alike; written otherwise, and the same at the natural two; and
-- not the same at three.
example : [countedAt 3 (.sequence .bool (.parameter 0)), countedAt 2 (.sequence .bool (.literal 2)),
    countedAt 3 (.sequence .bool (.literal 2))].map (·.relationShaped vocabulary) =
      [true, true, false] := by decide +kernel

-- Sampling is available to ordinary code. A relation may not expose the port, even when it
-- never uses the permission.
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

example : install.model.covers (verifying (withSampling [.bytes, .bool, .bool] Core.unit true))
    proper first = true := by decide +kernel
example (ask : Bool) : { proper with relation := withSamplingRelation ask }.admitted
    vocabulary properAt = false := by
  cases ask <;> decide +kernel

/-! ## A deployment is data that a registry reads -/

-- The registry of the statement layer reads the transcript: the scheme deployed with no coin is
-- admitted there, with the verifier that runs the decision on the transcript.
example : { proper with deployment := .direct }.admitted vocabulary .transcriptAndChannel =
    true := by decide +kernel
-- It reads the channel: the scheme deployed over a channel is admitted there, with the verifier
-- that runs the hearer and then the decision, and takes no proof.
example : { proper with deployment := .channel }.admitted vocabulary .transcriptAndChannel =
    true := by decide +kernel
-- It reads no other deployment, so a scheme deployed otherwise has no verifier there and is
-- not admitted: over the line, or with a provider of a kind of oracle message.
example : { proper with deployment := { coins := .line [] ⟨0, 1, 1⟩ } }.admitted vocabulary
    .transcriptAndChannel = false := by decide +kernel
/-- The choice of the tree provider for the kind of codewords. -/
def treeChoice : ProviderChoice := ⟨key% "codeword", key% "tree", key% "hash"⟩

example : { proper with deployment := ⟨.transcript, [treeChoice]⟩ }.verifier vocabulary
    .transcriptAndChannel = none := by decide +kernel
-- The providers are chosen for exactly the kinds that the stages declare. The proper scheme's
-- stage declares no kind, so a provider for a kind is refused, even at a registry whose reader
-- reads that deployment into a verifier; with no provider the scheme is admitted there.
/-- The deployment of the tests with the provider of a kind that no stage declares. -/
def undeclared : Deployment := { fixedDeployment with providers := [treeChoice] }

example : proper.kindsProvided = true := by decide +kernel
example : { proper with deployment := undeclared }.kindsProvided = false := by decide +kernel
example : { proper with deployment := undeclared }.admitted vocabulary
    (.ofReaders [{ fixedReader deciding (yes [.bytes, .bool, .bool]) with
      reads := (· == undeclared) }]) = false := by decide +kernel
example : proper.admitted vocabulary properAt = true := by decide +kernel
-- The statement layer's readers come first in every assembly's registry: a reader that a unit
-- supplies, even one that reads every deployment, does not change what they read.
/-- A reader that reads every deployment into the verifier and the prover written by hand. -/
def readingAll : DeploymentReader :=
  { fixedReader deciding (yes [.bytes, .bool, .bool]) with reads := fun _ => true }

example : { proper with deployment := .direct }.verifier vocabulary (.ofReaders [readingAll]) =
    { proper with deployment := .direct }.verifier vocabulary .transcriptAndChannel := by
  decide +kernel

/-! ## The goals are read by no program

The keys do not read them either, which `DemonstrandumTests.Statement.Unforgeability` tests at a
scheme that has some. -/

-- Whatever goals the scheme has, its programs, its admission and the convention of its prover are
-- those that it has with its own.
example (goals : List (Goal Resolved)) :
    { proper with goals }.verifier vocabulary properAt = some deciding ∧
      { proper with goals }.prover vocabulary properAt = some (yes [.bytes, .bool, .bool]) ∧
      { proper with goals }.admitted vocabulary properAt = true ∧
      { proper with goals }.proverInputs vocabulary properAt = some ⟨.bool, .bool, .bool⟩ :=
  have unread := proper.goals_unread vocabulary goals properAt
  ⟨unread.1.trans (by decide +kernel), unread.2.1.trans (by decide +kernel),
    unread.2.2.1.trans (by decide +kernel), unread.2.2.2.trans (by decide +kernel)⟩

/-- The scheme deployed with no coin, whose verifier is generated of its stage. -/
def transcribed : CheckedScheme := { proper with deployment := .direct }

/-- That scheme with the stage of another claim in the place of its own. -/
def retold : CheckedScheme := { transcribed with stages := (sample .bytes .bool).stages }

-- The control: another field is read. Both schemes have a verifier, and not the same one.
example : (transcribed.verifier vocabulary .transcriptAndChannel).isSome = true ∧
    (retold.verifier vocabulary .transcriptAndChannel).isSome = true ∧
    retold.verifier vocabulary .transcriptAndChannel ≠
      transcribed.verifier vocabulary .transcriptAndChannel := by decide +kernel

/-! ## The verdict is the end of the run -/

/-- The registry whose verifier returns the Boolean `value` and has no exit. -/
def boolean (value : Bool) : Deployments := verifying (returning value [.bytes, .bool, .bool])

-- A verifier that returns the Boolean false, or true, is checked, and its operations are
-- answered by the model's world; the calling convention of the games refuses it, so no
-- template gives its game and no goal of it is covered.
example (value : Bool) :
    (returning value [.bytes, .bool, .bool]).checked vocabulary false = true := by
  cases value <;> rfl
example (value : Bool) : proper.inputs vocabulary (boolean value) = none := by
  cases value <;> decide +kernel
example (value : Bool) (budget : Budget) :
    soundness.play (boolean value) install.model proper none budget = none :=
  soundness_of_refused install.model proper (by cases value <;> decide +kernel) none budget
example (value : Bool) (budget : Budget) :
    completeness.play (boolean value) install.model proper none budget = none :=
  completeness_of_refused install.model proper (by cases value <;> decide +kernel)
    (by cases value <;> decide +kernel) none budget
example (value : Bool) (position : Fin proper.goals.length) :
    install.model.covers (boolean value) proper position = false := by
  change Fin 2 at position
  cases value <;> fin_cases position <;> decide +kernel

/-- The names of an assembly of the tests name no unit twice. -/
theorem distinct (verify prove : Resolved) : (installWith verify prove).names.units.Nodup :=
  List.nodup_singleton _

example (value : Bool) :
    ¬ (installWith (returning value [.bytes, .bool, .bool]) (yes [.bytes, .bool, .bool])).statement
      request proper ⟨0, Nat.zero_lt_two⟩ := by
  rw [Assembly.statement_iff (a := installWith _ _) (distinct _ _)]
  rintro ⟨_, _, _, impossible, _⟩
  cases value <;> exact Bool.false_ne_true impossible

-- The verifier of the proper scheme returns the empty tuple and rejects by the exit: the
-- calling convention gives the games' types.
example : proper.inputs vocabulary properAt = some ⟨.bool, .bool, .bool⟩ := by decide +kernel
example : proper.proverInputs vocabulary properAt = some ⟨.bool, .bool, .bool⟩ := by
  decide +kernel

/-! ## One relation -/

-- A scheme has one relation, and the template of each property reads it: the games of both
-- goals are about the scheme's relation.
example (budget : Budget) : soundness.play properAt install.model proper none budget =
    some (install.model.sound deciding (yes [.bool, .bool]) [] .bool .bool .bool) :=
  soundness_of_generated install.model proper (verify := deciding) (by decide +kernel) rfl
    (inputs := ⟨.bool, .bool, .bool⟩) (by decide +kernel) budget
example (budget : Budget) : completeness.play properAt install.model proper none budget =
    some (install.model.complete deciding (yes [.bytes, .bool, .bool]) (yes [.bool, .bool]) []
      .bool .bool .bool) :=
  completeness_of_generated install.model proper (verify := deciding)
    (prove := yes [.bytes, .bool, .bool]) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (inputs := ⟨.bool, .bool, .bool⟩) (by decide +kernel) budget

/-! ## A covered goal has a game -/

-- A covered goal has a game at every budget, and a player within it.
example : ∃ template, property proper.goals[first].property = some template ∧ ∀ budget,
    ∃ game, template.play properAt install.model proper proper.goals[first].construction budget =
      some game ∧ ∃ player : game.Player, game.within budget player :=
  install.model.game_of_covers (by decide +kernel)

/-! ## A setup stage -/

/-- A verifier given the output of the setup before the claim and the proof. -/
def afterSetup : Resolved :=
  code [.bytes, .tuple [], .bool, .bool] Core.unit
    (.mk [.branch Core.unit .boolean 0 [reject, accept]] 0)

/-- The claim of the stage after a setup whose public output is the empty tuple: the pair of
that output and the statement. -/
def pairClaim : Ty := .tuple [.tuple [], .bool]

/-- The proper scheme with a setup stage first: the silent protocol at the empty claim, and the
claim's stage and the relation at the pair of the setup's output and the statement. -/
def withSetup : CheckedScheme :=
  { proper with
    stages := [silentStage vocabulary 0 (.tuple []), silentStage vocabulary 0 pairClaim]
    relation := yes [pairClaim, .bool] }

/-- The registry of a verifier after the setup, with its prover. -/
def setupBy (verify : Resolved) : Deployments :=
  fixedDeployments verify (yes [.bytes, .tuple [], .bool, .bool])

-- The keys are the program of the setup's roles: generated, not given.
example : (withSetup.keys vocabulary).isSome = true := by decide +kernel
example : (withSetup.setupAt vocabulary).isSome = true := by decide +kernel
example : withSetup.admitted vocabulary (setupBy afterSetup) = true := by decide +kernel
example : withSetup.contextAt = [.tuple []] := by decide +kernel
-- The template of soundness runs the setup's program honestly before the player chooses the
-- statement, and gives the verifier its public output.
example (budget : Budget) : ∃ setup, withSetup.setupAt vocabulary = some setup ∧
    soundness.play (setupBy afterSetup) install.model withSetup none budget =
      some (install.model.soundAfter setup afterSetup (yes [pairClaim, .bool]) []
        .bool .bool .bool) := by
  obtain ⟨setup, keyed⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (withSetup.setupAt vocabulary).isSome = true)
  exact ⟨setup, keyed, soundness_after_setup install.model withSetup
    (verify := afterSetup) (by decide +kernel) rfl keyed (inputs := ⟨.bool, .bool, .bool⟩)
    (by decide +kernel) budget⟩
example : ((completeness (vocabulary := vocabulary)).prepare (setupBy afterSetup) withSetup
    none).isSome = true := by decide +kernel
example : install.model.covers (setupBy afterSetup) withSetup first = true := by decide +kernel
-- The controls: a verifier that is not given the setup's output has no calling convention, and
-- neither has a relation that reads the statement without the setup's output.
example (budget : Budget) :
    soundness.play (setupBy deciding) install.model withSetup none budget = none :=
  soundness_of_refused install.model _ (by decide +kernel) none budget
example : install.model.covers (setupBy deciding) withSetup first = false := by decide +kernel
/-- The scheme after a setup whose claim's stage and relation read the statement alone. -/
def statementAlone : CheckedScheme :=
  { withSetup with
    stages := [silentStage vocabulary 0 (.tuple []), silentStage vocabulary 0 .bool]
    relation := yes [.bool, .bool] }
example : statementAlone.admitted vocabulary (setupBy afterSetup) = true := by decide +kernel
example (budget : Budget) :
    soundness.play (setupBy afterSetup) install.model statementAlone none budget = none :=
  soundness_of_refused install.model _ (by decide +kernel) none budget

/-! ## The statement of the proper scheme -/

open Classical in
/-- Every claim is related to a witness, so no player of the game of soundness wins. -/
theorem proper_sound : GoalStatement properAt install.model proper first :=
  goalStatement_of_route install.model proper first (template := soundness) rfl
    (fun budget => soundness_of_generated install.model proper (verify := deciding)
      (by decide +kernel) rfl (inputs := ⟨.bool, .bool, .bool⟩) (by decide +kernel) budget)
    (fun _ _ absent => nomatch absent)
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
    (fun _ _ => rfl) (fun _ => .nil)
    fun _ _ _ => ⟨0, by simp [proper, fixedScheme, soundGoal, first, errorAt,
      ratioTerms, NatExpr.eval?], le_rfl⟩

-- A verifier that returns the empty tuple and rejects by the exit is admitted: the statement
-- holds at the assembly's names.
example :
    (installWith deciding (yes [.bytes, .bool, .bool])).statement request proper first :=
  (Assembly.statement_iff (a := installWith _ _) (distinct _ _)).mpr
    ⟨rfl, rfl, by decide +kernel, by decide +kernel, proper_sound⟩

/-! ## Four failures apart -/

/-- The registry of an assembly of the tests at the request of its names. -/
theorem found (verify prove : Resolved) :
    (installWith verify prove).registry.denotes (.ofNames request) = some {install.model} :=
  (Assembly.denotes_ofNames (distinct verify prove) _).trans (ite_eq_left ⟨rfl, rfl⟩)

-- A malformed scheme: no stage. Its goal is not stated whatever the registry and the model.
example : ¬ Stated (installWith deciding (yes [.bytes, .bool, .bool])).registry
    (.ofNames request) { proper with stages := [] } first :=
  not_stated_of_malformed (by decide +kernel)
-- A refused request: the unit named twice. The registry's interpretation is not reached.
example : ¬ Stated (installWith deciding (yes [.bytes, .bool, .bool])).registry
    ⟨[⟨⟨key% "unit", 1⟩, []⟩, ⟨⟨key% "unit", 1⟩, []⟩], [], []⟩ proper first :=
  not_stated_of_refused (by decide +kernel)
-- A model that does not cover the goal: the verifier with no tag.
example : ¬ Stated (installWith (accepting [.bool, .bool]) (yes [.bytes, .bool, .bool])).registry
    (.ofNames request) proper ⟨0, Nat.zero_lt_two⟩ :=
  not_stated_of_uncovered (found _ _) rfl (by decide +kernel)

/-- A relation that relates nothing: every claim is false, and the player that gives any
proof wins against the verifier that accepts every proof. -/
def nothingRelated : CheckedScheme :=
  fixedScheme vocabulary .bool (returning false [.bool, .bool]) [] [soundGoal]

/-- The registry of that scheme: the verifier that accepts every proof, and a prover. -/
def acceptingAll : Deployments :=
  fixedDeployments (accepting [.bytes, .bool, .bool]) (yes [.bytes, .bool, .bool])

/-- The player that gives the empty tag and the Booleans false, and asks nothing. -/
noncomputable def giver : (install.model.sound (accepting [.bytes, .bool, .bool])
    (returning false [.bool, .bool]) [] .bool .bool .bool).Player :=
  fun _ => pure (ByteArray.empty, false, false, ())

open Classical in
/-- A false goal: the game's advantage is one at that player, above the error, zero. -/
theorem nothing_false :
    ¬ GoalStatement acceptingAll install.model nothingRelated ⟨0, Nat.zero_lt_one⟩ := by
  rintro ⟨maker, known, claim⟩
  obtain rfl : maker = soundness := (Option.some.inj known).symm
  obtain ⟨played, plays, -, claim⟩ := claim (fun _ => 0)
  obtain rfl := (Option.some.inj ((soundness_of_generated install.model nothingRelated
    (verify := accepting [.bytes, .bool, .bool]) (by decide +kernel) rfl
    (inputs := ⟨.bool, .bool, .bool⟩) (by decide +kernel) _).symm.trans plays))
  obtain ⟨solved, built, -, bound, valued, below⟩ := claim giver (fun _ _ member => nomatch member)
  obtain rfl : solved = [] := (Option.some.inj built).symm
  obtain rfl : bound = 0 := by
    simp [nothingRelated, fixedScheme, soundGoal, errorAt, ratioTerms, NatExpr.eval?] at valued
    exact valued.symm
  have wins : (install.model.sound (accepting [.bytes, .bool, .bool])
      (returning false [.bool, .bool]) [] .bool .bool .bool).advantage giver = 1 := by
    have accepted : install.model.runs (accepting [.bytes, .bool, .bool]) []
        (encodeAll install.model.interpretation.carrier [.bytes, .bool, .bool]
          (ByteArray.empty, false, false, ())) = pure (.ok (.tuple [])) := rfl
    have unrelated : ∀ witnessed : El install.model.interpretation.carrier .bool,
        ¬ inRelation install.model.interpretation (returning false [.bool, .bool]) [] .bool .bool
          false witnessed := by
      intro witnessed related
      have computed : meaning install.model.interpretation (returning false [.bool, .bool]) []
          [encode install.model.interpretation.carrier .bool false,
            encode install.model.interpretation.carrier .bool witnessed] = pure (.bool false) :=
        rfl
      unfold inRelation at related
      rw [relates, computed, OracleComp.pure_inj] at related
      cases related
    refine (Game.search_advantage _ _ _ _ _ _).trans ?_
    erw [simulateQ_pure, StateT.run_pure, pure_bind, StateT.run'_eq, StateT.run_bind, accepted,
      StateT.run_pure, pure_bind, StateT.run_pure, map_pure]
    simp [unrelated, accepts]
    rfl
  have lost : (install.model.sound (accepting [.bytes, .bool, .bool])
      (returning false [.bool, .bool]) [] .bool .bool .bool).advantage giver ≤ 0 := below
  rw [wins] at lost
  exact absurd lost (by simp)

example : install.model.covers acceptingAll nothingRelated ⟨0, Nat.zero_lt_one⟩ = true := by
  decide +kernel
example : ¬ Stated
    (installWith (accepting [.bytes, .bool, .bool]) (yes [.bytes, .bool, .bool])).registry
    (.ofNames request) nothingRelated ⟨0, Nat.zero_lt_one⟩ :=
  not_stated_of_false (found _ _) rfl nothing_false

/-! ## The relation and the prover -/

-- The prover must take this witness: a registry whose prover takes another is not covered.
def otherWitness : Deployments := fixedDeployments deciding (yes [.bytes, .bool, .bytes])

example : install.model.covers otherWitness proper second = false := by decide +kernel

-- The honest run reads the prover's value at the proof type before the verifier is given it. A
-- prover whose code gives a natural where its signature says a Boolean is not checked code; the
-- verifier that accepts every input would accept the natural as it comes, but the natural does
-- not read as a Boolean, so the run ends as a fault does and the honest run does not accept.
/-- A prover whose code gives the natural one, though its signature says a Boolean. -/
def outsideProof : Resolved :=
  code [.bytes, .bool, .bool] .bool (.mk [.compute .nat (.natural (.literal 1))] 0)

example : outsideProof.checked vocabulary false = false := by decide +kernel
example (tag : ByteArray) (stated known : Bool) :
    install.model.runs outsideProof [] [.bytes tag, .bool stated, .bool known] =
      pure (.ok (.nat 1)) := rfl
example (tag : ByteArray) (stated : Bool) :
    install.model.runs (accepting [.bytes, .bool, .bool]) [] [.bytes tag, .bool stated, .nat 1] =
      pure (.ok (.tuple [])) := rfl

/-- The honest run at that prover and the verifier that accepts every input does not accept. -/
theorem outside_unaccepted (tag : ByteArray) (stated known : Bool) :
    install.model.honest (accepting [.bytes, .bool, .bool]) outsideProof [] .bool
      [.bytes tag, .bool stated] (.bool known) = pure false := rfl

/-- The player that gives the empty tag, the claim false and the witness false, and asks
nothing. -/
noncomputable def relatedGiver : (install.model.complete (accepting [.bytes, .bool, .bool])
    outsideProof (yes [.bool, .bool]) [] .bool .bool .bool).Player :=
  fun _ => pure (ByteArray.empty, false, false, ())

open Classical in
/-- **The control of the typed run**: completeness is lost at that prover. The claim is related
to the witness and the honest run does not accept, so the player wins with certainty. -/
theorem outside_incomplete : (install.model.complete (accepting [.bytes, .bool, .bool])
    outsideProof (yes [.bool, .bool]) [] .bool .bool .bool).advantage relatedGiver = 1 := by
  refine (Game.search_advantage _ _ _ _ _ _).trans ?_
  have related : inRelation install.model.interpretation (yes [.bool, .bool]) [] .bool .bool
      false false := rfl
  erw [simulateQ_pure, StateT.run_pure, pure_bind, StateT.run'_eq, StateT.run_bind,
    outside_unaccepted, StateT.run_pure, pure_bind, StateT.run_pure, map_pure]
  simp [related]

-- Additional obligations cannot disappear from an otherwise valid game.
def withGoal (g : Goal Resolved) : CheckedScheme := { proper with goals := [g] }

noncomputable def allowed (g : Goal Resolved) : Bool :=
  install.model.covers properAt (withGoal g) ⟨0, Nat.zero_lt_one⟩

/-- A straight-line extractor whose code takes the port of an extractor: the tag, the claim and
the proof, at the scheme's naturals, and gives a witness; it performs no operation. -/
def extractor : Constructed Resolved :=
  ⟨GenericPart.straightLineKey, yes [.bytes, .bool, .bool], .natural (.literal 0),
    .natural (.literal 1)⟩

/-- A goal of knowledge at a constructed algorithm. -/
def knowing (constructed : Constructed Resolved) : Goal Resolved :=
  { soundGoal with property := Property.knowledge, construction := some constructed }

/-- An extractor whose code takes two parameters, a claim and a witness: not the port. -/
def twoParameters : Constructed Resolved := { extractor with code := yes [.bool, .bool] }

/-- Code of the port of an extractor at a number of naturals and an interface, which gives the
witness true. -/
def portCode (naturals : Nat) (interface : List OperationKey) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨naturals, [.bytes, .bool, .bool], .bool, ⟨interface, []⟩⟩
        body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

/-- An extractor whose code takes the port and a natural more than the scheme has. -/
def oneNatural : Constructed Resolved := { extractor with code := portCode 1 [] }

/-- An extractor whose code takes the port and may sample, though it never does. -/
def mayOperate : Constructed Resolved := { extractor with code := portCode 0 [Core.sample.key] }

/-- An extractor whose code takes the port and gives the tag, not a witness. -/
def givesTag : Constructed Resolved :=
  { extractor with code := code [.bytes, .bool, .bool] .bytes (.mk [] 2) }

example : allowed soundGoal = true := by decide +kernel
-- A goal of knowledge needs a constructed extractor; with one that takes the port it is covered.
example : allowed { soundGoal with property := Property.knowledge } = false := by decide +kernel
example : allowed (knowing extractor) = true := by decide +kernel
-- An extractor is checked code at the scheme's naturals with no operation, given the tag, the
-- claim and the proof and giving a witness. Code that is checked but not of that port is
-- refused by the template, and the goal is not covered.
example : twoParameters.code.checked vocabulary false = true := by decide +kernel
example : allowed (knowing twoParameters) = false := by decide +kernel
example : oneNatural.code.checked vocabulary false = true := by decide +kernel
example : allowed (knowing oneNatural) = false := by decide +kernel
example : mayOperate.code.checked vocabulary false = true := by decide +kernel
example : allowed (knowing mayOperate) = false := by decide +kernel
example : givesTag.code.checked vocabulary false = true := by decide +kernel
example : allowed (knowing givesTag) = false := by decide +kernel
-- The registry marks the parts that apply at every face of an extractor: the straight-line part
-- does, and the identity, whose face is the adversary's own, does not, so knowledge refuses it.
example : GenericPart.straightLine.extracts = true := rfl
example : GenericPart.identity.extracts = false := rfl
example : allowed (knowing { extractor with generic := GenericPart.identityKey }) = false := by
  decide +kernel
-- A property that takes no constructed algorithm refuses one.
example : allowed { soundGoal with construction := some extractor } = false := by decide +kernel
-- A property that the theory has no template for, and a part that the registry does not have.
example : allowed { soundGoal with property := Property.zeroKnowledge } = false := by
  decide +kernel
example :
    allowed { soundGoal with construction := some { extractor with generic := key% "extra" } } =
    false := by decide +kernel
example : allowed { soundGoal with reductions :=
    [⟨⟨GenericPart.identityKey, deciding, .natural (.literal 1), .natural (.literal 0)⟩,
      key% "unknown", []⟩] } =
    false := by decide +kernel

/-! ## The template of knowledge -/

-- The template of straight-line knowledge gives a game where the goal has a constructed
-- extractor of the registry that takes the port, and none without one.
example (budget : Budget) :
    knowledge.play properAt install.model proper (some extractor) budget =
      some (install.model.knows deciding (yes [.bool, .bool]) [] .bool .bool .bool
        fun _ => install.model.readExtractor .bool .bool .bool fun values =>
          install.model.call (yes [.bytes, .bool, .bool]) [] install.model.universalFace.oracles
            values) := by
  rw [knowledge_of_generated install.model proper (verify := deciding) (by decide +kernel) rfl
    (inputs := ⟨.bool, .bool, .bool⟩) (by decide +kernel) Generic.genericParts_straightLine rfl
    (by decide +kernel) budget, Generic.extractor_straightLine install.model]
  rfl
example : (knowledge (vocabulary := vocabulary)).prepare properAt proper none = none := by
  decide +kernel

/-! ## Three outcomes apart -/

-- Refused: the template gives no game. A goal of knowledge at a scheme with a setup, whose
-- extractor the theory does not state, and a goal of completeness at a registry with no prover.
example : (extractorPort .bool .bool .bool).takes vocabulary withSetup.naturals extractor.code =
    true := by decide +kernel
example : ((knowledge (vocabulary := vocabulary)).prepare (setupBy afterSetup)
    { withSetup with goals := [knowing extractor] } (some extractor)).isNone = true := by
  decide +kernel
example : install.model.covers (setupBy afterSetup) { withSetup with goals := [knowing extractor] }
    ⟨0, Nat.zero_lt_one⟩ = false := by decide +kernel

/-- The registry whose reader gives the verifier and no prover. -/
def noProver : Deployments :=
  .ofReaders [{ fixedReader deciding (yes [.bytes, .bool, .bool]) with
    prover := fun _ _ _ _ _ _ => none }]

example : proper.admitted vocabulary noProver = true := by decide +kernel
example : ((completeness (vocabulary := vocabulary)).prepare noProver proper none).isNone =
    true := by decide +kernel
example : install.model.covers noProver proper second = false := by decide +kernel
-- Ready: the template gives the game, which may be false. A goal that a model covers and whose
-- statement is refuted (`nothing_false` below, and the control of the tests of knowledge); and
-- a goal covered with a reduction for which the part builds no solver (the tests of the
-- signature scheme).

/-! ## The error -/

-- Strict evaluation applies even to a subexpression multiplied by zero.
private def withError (e : Error) := withGoal { soundGoal with error := e }

private abbrev refused (e : Error) : Prop :=
  install.model.covers properAt (withError e) ⟨0, Nat.zero_lt_one⟩ = false

example : refused (.ratio (.literal 1) (.literal 0)) := by decide +kernel
example : refused (.ratio (.parameter 0) (.literal 1)) := by decide +kernel
example : refused (.ratio (.literal 1) (.index 0)) := by decide +kernel
example : refused (.ratio (.sub (.literal 2) (.literal 3)) (.literal 1)) := by decide +kernel
example : refused (.mul (.ratio (.literal 0) (.literal 1))
    (.add (.ratio (.literal 1) (.literal 1))
      (.ratio (.literal 1) (.div (.literal 4) (.literal 0))))) := by decide +kernel
example : refused (.mul (.ratio (.literal 0) (.literal 1)) (.count (key% "unknown"))) := by
  decide +kernel
example : refused (.advantage 0) := by decide +kernel

example : Model.coversError [4] [] 0
    (.ratio (.sub (.parameter 0) (.literal 4)) (.parameter 0)) = true := rfl

/-! ## A reduction -/

/-- The game of soundness of the proper scheme. -/
noncomputable def played : Game :=
  install.model.sound deciding (yes [.bool, .bool]) [] .bool .bool .bool

/-- A problem of the face of that game that every player wins. -/
noncomputable def problem : Game := { played with advantage := fun _ => 1, classes := [] }

/-- The model of the assembly with that problem. -/
noncomputable def withProblem : Model vocabulary :=
  { install.model with problems := [(key% "problem", problem)] }

/-- The goal of soundness reduced to the problem by the identity part: its error is the
advantage of the solver. -/
def reducedGoal : Goal Resolved :=
  { soundGoal with
    reductions := [⟨⟨GenericPart.identityKey, deciding, .natural (.literal 1),
      .natural (.literal 0)⟩, key% "problem", []⟩]
    error := .advantage 0 }

def reduced : CheckedScheme := withGoal reducedGoal

-- The goal is covered: the identity is in the registry and the problem is the model's.
example : withProblem.covers properAt reduced ⟨0, Nat.zero_lt_one⟩ = true := by decide +kernel
-- At the assembly's model, which has no problem, it is not.
example : install.model.covers properAt reduced ⟨0, Nat.zero_lt_one⟩ = false := by
  decide +kernel

/-- The reduced goal with another code part. -/
def reducedBy (code : Resolved) : CheckedScheme :=
  withGoal { reducedGoal with
    reductions := [⟨⟨GenericPart.identityKey, code, .natural (.literal 1),
      .natural (.literal 0)⟩, key% "problem", []⟩] }

-- A reduction's code part is code that a generic part calls: checked, at the scheme's naturals,
-- performing no operation. Code that is not checked (its body gives the tag where it declares a
-- Boolean), and code that is checked and takes a natural more than the scheme has, or may sample,
-- is refused, though the identity part never calls it.
example : (code [.bytes, .bool, .bool] .bool (.mk [] 2)).checked vocabulary false = false := by
  decide +kernel
example : withProblem.covers properAt (reducedBy (code [.bytes, .bool, .bool] .bool (.mk [] 2)))
    ⟨0, Nat.zero_lt_one⟩ = false := by
  decide +kernel
example : withProblem.covers properAt (reducedBy (portCode 0 [])) ⟨0, Nat.zero_lt_one⟩ = true := by
  decide +kernel
example : withProblem.covers properAt (reducedBy (portCode 1 [])) ⟨0, Nat.zero_lt_one⟩ = false := by
  decide +kernel
example : withProblem.covers properAt (reducedBy (portCode 0 [Core.sample.key]))
    ⟨0, Nat.zero_lt_one⟩ = false := by
  decide +kernel

theorem mapM_singleton (solve : Reduction Resolved → Option Solver) (reduction : Reduction Resolved)
    (solver : Solver) (solved : solve reduction = some solver) :
    [reduction].mapM solve = some [solver] := by
  simp [solved]

open Classical in
/-- **The goal with a reduction holds.** The stand-in of the theory built no solver of a
reduction, so every goal with a reduction was false; the identity part builds the solver of the
problem from the player, whose advantage, one, bounds the player's. -/
theorem reduced_holds : GoalStatement properAt withProblem reduced ⟨0, Nat.zero_lt_one⟩ := by
  refine ⟨soundness, rfl, fun budget => ⟨played, ?_, (fun _ absent => nomatch absent),
    fun player _ => ?_⟩⟩
  · exact soundness_of_generated withProblem reduced (verify := deciding) (by decide +kernel) rfl
      (inputs := ⟨.bool, .bool, .bool⟩) (by decide +kernel) budget
  · obtain ⟨⟨solvedProblem, solvedPlayer⟩, solving, rfl⟩ :=
      Generic.solve_identity withProblem [] played budget player reducedGoal.reductions[0]
        rfl rfl rfl
    refine ⟨[⟨problem, solvedPlayer⟩], mapM_singleton _ _ _ solving, ?_, ?_⟩
    · refine .cons ⟨Generic.within_identity [] budget _ rfl ⟨1, rfl, le_rfl⟩ ⟨0, rfl⟩,
        fun _ => 0, rfl, fun _ entry member => nomatch member⟩ .nil
    · refine ⟨1, rfl, ?_⟩
      refine (Game.search_advantage _ _ _ _ _ player).trans_le ?_
      exact prEvent_le_one _

example : Stated (⟨fun _ => some [], fun _ => some {withProblem}, properAt⟩ : Registry vocabulary)
    ⟨[], [], []⟩ reduced ⟨0, Nat.zero_lt_one⟩ :=
  (stated_singleton_iff rfl).mpr ⟨by decide +kernel, by decide +kernel, reduced_holds⟩

/-! ## What a reduction states of counts -/

/-- A name that is a class of neither game. -/
def unowned : Key := key% "unowned"

/-- The name of a class of a problem's game. -/
def asked : Key := key% "asked"

/-- A problem of the face of the game of soundness with one class, of no query. -/
noncomputable def counted : Game :=
  { played with advantage := fun _ => 1, classes := [(asked, fun _ => false)] }

/-- The model with that problem. -/
noncomputable def withCounted : Model vocabulary :=
  { install.model with problems := [(key% "problem", counted)] }

/-- The reduced goal, stating the runs of the adversary and the counts of the solver. -/
def stating (runs : Count) (counts : List (Key × Count)) : CheckedScheme :=
  withGoal { reducedGoal with
    reductions := [⟨⟨GenericPart.identityKey, deciding, runs, .natural (.literal 0)⟩,
      key% "problem", counts⟩] }

def once : Count := .natural (.literal 1)

def seven : Count := .natural (.literal 7)

/-- A count with no value: the natural under a multiplier that is zero has none. -/
def unvalued : Count := .mul (.natural (.literal 0)) (.natural (.sub (.literal 2) (.literal 3)))

def only : Fin (stating once []).goals.length := ⟨0, Nat.zero_lt_one⟩

-- A count stated at the class of the problem's game is covered, and so is no count: of a class
-- that is not stated the solver asks nothing.
example : withCounted.covers properAt (stating once [(asked, once)]) only = true := by
  decide +kernel
example : withCounted.covers properAt (stating once []) only = true := by decide +kernel
-- A count stated at a name that is not a class of the problem's game is refused: at the model
-- whose problem has that class it is covered, and at the model whose problem has no class not.
example : withCounted.covers properAt (stating once [(unowned, once)]) only = false := by
  decide +kernel
example : withProblem.covers properAt (stating once [(asked, once)]) only = false := by
  decide +kernel
-- A class stated twice is refused.
example : withCounted.covers properAt (stating once [(asked, once), (asked, seven)]) only =
    false := by decide +kernel
-- Why: the budget of the solver reads the first of the two, so their order would change what
-- the goal claims.
example : (countsAt [] (fun _ => 0) [(asked, once), (asked, seven)]).map (· asked) = some 1 ∧
    (countsAt [] (fun _ => 0) [(asked, seven), (asked, once)]).map (· asked) = some 7 := by
  decide +kernel
-- A count that reads the budget at a name that is not a class of the goal's game is refused, of
-- the runs of the adversary and of the solver alike.
example : withCounted.covers properAt (stating (.add once (.queries unowned)) []) only =
    false := by decide +kernel
example : withCounted.covers properAt (stating once [(asked, .queries unowned)]) only =
    false := by decide +kernel
-- A count with no value is refused, also where a multiplier of it is zero.
example : withCounted.covers properAt (stating unvalued []) only = false := by decide +kernel
example : countAt [] (fun _ => 0) unvalued = none := rfl
-- A problem whose game has two classes of one name is refused: a budget has one number for the
-- two.
example : ({ install.model with problems := [(key% "problem", { counted with
    classes := [(asked, fun _ => false), (asked, fun _ => true)] })] } : Model vocabulary).covers
      properAt (stating once []) only = false := by decide +kernel

/-- **Covered counts of a solver are a budget at every budget of the player**: one at the stated
class, and nothing at every other name. -/
example (budget : Budget) : ∃ counts, countsAt [] budget [(asked, once)] = some counts ∧
    counts asked = 1 ∧ ∀ name, name ≠ asked → counts name = 0 := by
  obtain ⟨value, total, -, stated, -, outside⟩ :=
    Model.countsAt_of_covers (naturals := []) (source := []) (target := [asked])
      (counts := [(asked, once)]) (by decide +kernel)
  refine ⟨value budget, total budget, ?_, fun name other =>
    outside budget name (by simpa using other)⟩
  exact (Option.some.inj (stated budget (asked, once) (List.mem_singleton.mpr rfl))).symm

/-- **What the covered goal states of counts**: its reduction's problem is the model's, and no two
classes of the problem's game have one name. -/
example : ∀ reduction ∈ (stating once [(asked, once)]).goals[only].reductions,
    ∃ problem, withCounted.problem reduction.problem = some problem ∧ problem.names.Nodup := by
  obtain ⟨_, -, -, -, -, reductions⟩ := withCounted.counts_of_covers (deployments := properAt)
    (scheme := stating once [(asked, once)]) (position := only) (by decide +kernel)
  intro reduction member
  obtain ⟨problem, found, distinct, -⟩ := reductions reduction member
  exact ⟨problem, found, distinct⟩

end DemonstrandumTests.Statement.Admission
