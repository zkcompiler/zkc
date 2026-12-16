module

import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Goal
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.KernelRfl

/-!
A setup whose public output the verifier's check reads. The setup is a description of one role
that gives the Boolean false as its public output; the claim's stage reads the pair of that
output and the statement, and the verifier accepts where the statement is the setup's output.
The template of soundness runs the generated keys before the player chooses, and the statement
of soundness with error zero holds. The control is a verifier that reads the Boolean true
where the setup gave its output: a player that states true wins against it, and the statement
is false. A setup that gives no value counts against completeness: where the keys' output is
read at another type, a player that asks nothing wins the game of completeness.
-/

namespace DemonstrandumTests.Statement.Setup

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

/-- Code of the vocabulary with no slot. -/
def code (args : List Ty) (result : Ty) (body : Body) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, args, result, ⟨[], []⟩⟩, body } 0 [] [] [] []

def reject : Body := .mk [.exit .reject, .compute Core.unit (.tuple [])] 0
def accept : Body := .mk [.compute Core.unit (.tuple [])] 0
def truth (value : Bool) : Body := .mk [.compute .bool (.boolean value)] 0

/-- The setup: one role, which gives the Boolean false as the public output and the empty tuple
as its own result. -/
def setupDescription : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := ⟨0, [⟨true, .tuple [], .tuple [], ⟨[], []⟩, [], []⟩], .tuple [], .bool,
    .tuple [], ⟨[], []⟩⟩
  body := .mk [.shared (.compute (.tuple []) (.tuple [])),
    .shared (.compute .bool (.boolean false))] [0, 1]

/-- The setup, linked. -/
def setupStage : ResolvedDescription := .mk setupDescription 0 [] [] [] [] []

/-- The claim of the claim's stage: the setup's output and the statement. -/
def pairClaim : Ty := .tuple [.bool, .bool]

/-- The relation: the statement is the setup's output; the witness is not read. -/
def sameAsOutput : Resolved :=
  code [pairClaim, .bool] .bool (.mk [
    .compute .bool (.project 1 0),
    .compute .bool (.project 2 1),
    .branch .bool .boolean 1 [
      .mk [.branch .bool .boolean 0 [truth true, truth false]] 0,
      .mk [.branch .bool .boolean 0 [truth false, truth true]] 0]] 0)

/-- The verifier: of a tag, the setup's output, the statement and a proof, it accepts where the
statement is the output and rejects otherwise. The proof is not read. -/
def readsOutput : Resolved :=
  code [.bytes, .bool, .bool, .bool] Core.unit (.mk [
    .branch Core.unit .boolean 2 [
      .mk [.branch Core.unit .boolean 1 [accept, reject]] 0,
      .mk [.branch Core.unit .boolean 1 [reject, accept]] 0]] 0)

/-- The control: a verifier given the setup's output that reads the Boolean true in its place.
It accepts where the statement is true. -/
def readsTrue : Resolved :=
  code [.bytes, .bool, .bool, .bool] Core.unit (.mk [
    .branch Core.unit .boolean 1 [reject, accept]] 0)

/-- A prover of the convention after the setup, which gives the proof true. -/
def proving : Resolved :=
  code [.bytes, .bool, .bool, .bool] .bool (truth true)

def soundGoal : Goal Resolved := ⟨Property.soundness, none, [], .ratio (.literal 0) (.literal 1)⟩

/-- The scheme after the setup, deployed by the deployment of the tests. -/
def afterSetup : CheckedScheme :=
  ⟨[setupStage, silentStage vocabulary 0 pairClaim], sameAsOutput, fixedDeployment, [],
    [soundGoal]⟩

/-- The registry of a verifier after the setup, with its prover. -/
def setupBy (verify : Resolved) : Deployments := fixedDeployments verify proving

def first : Fin afterSetup.goals.length := ⟨0, Nat.zero_lt_one⟩

example : afterSetup.admitted vocabulary (setupBy readsOutput) = true := by decide +kernel
example : afterSetup.admitted vocabulary (setupBy readsTrue) = true := by decide +kernel
example : afterSetup.contextAt = [.bool] := by decide +kernel
example : install.model.covers (setupBy readsOutput) afterSetup first = true := by decide +kernel
example : install.model.covers (setupBy readsTrue) afterSetup first = true := by decide +kernel

/-- The setup that the games run: the generated keys, the program of the setup's role, whatever
the registry, and the types of their result. -/
def setup : SetupAt := (afterSetup.setupAt vocabulary).get (by decide +kernel)

theorem keyed : afterSetup.setupAt vocabulary = some setup :=
  (Option.some_get _).symm

example : setup.output = .bool ∧ setup.results = [.tuple []] := by decide +kernel

/-- The honest run of the keys gives the Boolean false as the public output. -/
theorem setup_run : install.model.setup setup [] = pure (some (false, (), ())) := by
  kernel_rfl

/-- The template of soundness runs the keys before the player chooses the statement, and gives
the verifier their public output. -/
theorem played (verify : Resolved)
    (generated : afterSetup.verifier vocabulary (setupBy verify) = some verify)
    (convention : afterSetup.inputs vocabulary (setupBy verify) = some ⟨.bool, .bool, .bool⟩)
    (budget : Budget) :
    soundness.play (setupBy verify) install.model afterSetup none budget =
      some (install.model.soundAfter setup verify sameAsOutput [] .bool .bool .bool) :=
  soundness_after_setup install.model afterSetup generated rfl keyed convention budget

theorem generated (verify : Resolved) :
    afterSetup.verifier vocabulary (setupBy verify) = some verify := by
  unfold CheckedScheme.verifier
  obtain ⟨hearer, heard⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (afterSetup.hearer vocabulary).isSome = true)
  obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (afterSetup.decision vocabulary).isSome = true)
  rw [heard, decided]
  rfl

theorem convention_reads :
    afterSetup.inputs vocabulary (setupBy readsOutput) = some ⟨.bool, .bool, .bool⟩ := by
  decide +kernel
theorem convention_true :
    afterSetup.inputs vocabulary (setupBy readsTrue) = some ⟨.bool, .bool, .bool⟩ := by
  decide +kernel

open Classical in
/-- **Soundness after the setup**: the verifier accepts where the statement is the setup's
output, which the relation relates, so no player wins. -/
theorem reads_sound : GoalStatement (setupBy readsOutput) install.model afterSetup first :=
  goalStatement_of_route install.model afterSetup first (template := soundness) rfl
    (played readsOutput (generated _) convention_reads)
    (fun _ _ absent => nomatch absent)
    (Route.ofBounded (error := fun _ => 0) fun _ player _ => le_of_eq (by
      simp only [Model.soundAfter, Model.searchAfter, Game.search, play, tsub_zero, setup_run]
      erw [map_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure, pure_bind]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun won mem winning => ?_
      erw [StateT.run_bind, map_bind, mem_support_bind_iff] at mem
      obtain ⟨⟨⟨tag, claim, proof, ⟨⟩⟩, state⟩, -, mem⟩ := mem
      dsimp only at mem
      cases claim
      · have accepted : install.model.runs readsOutput [] [.bytes tag, .bool false, .bool false,
            .bool proof] = pure (.ok (.tuple [])) := by cases proof <;> rfl
        erw [StateT.run_bind, accepted, StateT.run_pure, pure_bind, StateT.run_pure, map_pure,
          support_pure, Set.mem_singleton_iff] at mem
        subst mem
        dsimp only at winning
        exact (of_decide_eq_true (Bool.and_eq_true_iff.mp winning).2) ⟨false, rfl⟩
      · have rejected : install.model.runs readsOutput [] [.bytes tag, .bool false, .bool true,
            .bool proof] = pure (.error .reject) := by cases proof <;> rfl
        erw [StateT.run_bind, rejected, StateT.run_pure, pure_bind, StateT.run_pure, map_pure,
          support_pure, Set.mem_singleton_iff] at mem
        subst mem
        dsimp only at winning
        exact absurd (Bool.and_eq_true_iff.mp winning).1 (by decide)))
    (fun _ _ => rfl) (fun _ => .nil)
    fun _ _ _ => ⟨0, by simp [afterSetup, soundGoal, first, errorAt, ratioTerms, NatExpr.eval?],
      le_rfl⟩

/-- The player that states true with the empty tag and the proof true, and asks nothing. -/
noncomputable def statesTrue : (install.model.soundAfter setup readsTrue sameAsOutput [] .bool
    .bool .bool).Player :=
  fun _ => pure (ByteArray.empty, true, true, ())

open Classical in
/-- **The control**: the verifier that reads true where the setup gave false accepts the
statement true, which is not the setup's output; the player that states it wins, above the
error, zero. -/
theorem reads_true_false : ¬ GoalStatement (setupBy readsTrue) install.model afterSetup first := by
  rintro ⟨maker, known, claim⟩
  obtain rfl : maker = soundness := (Option.some.inj known).symm
  obtain ⟨game, plays, -, claim⟩ := claim (fun _ => 0)
  obtain rfl := (Option.some.inj ((played readsTrue (generated _) convention_true
    _).symm.trans plays))
  obtain ⟨solved, built, -, bound, valued, below⟩ := claim statesTrue
    (fun _ _ member => nomatch member)
  obtain rfl : solved = [] := (Option.some.inj built).symm
  obtain rfl : bound = 0 := by
    simp [afterSetup, soundGoal, first, errorAt, ratioTerms, NatExpr.eval?] at valued
    exact valued.symm
  have wins : (install.model.soundAfter setup readsTrue sameAsOutput [] .bool .bool
      .bool).advantage statesTrue = 1 := by
    have unrelated : ∀ witnessed : El install.model.interpretation.carrier .bool,
        ¬ relates install.model.interpretation sameAsOutput []
          [.tuple [.bool false, encode install.model.interpretation.carrier .bool true],
            encode install.model.interpretation.carrier .bool witnessed] := by
      intro witnessed related
      have computed : meaning install.model.interpretation sameAsOutput []
          [.tuple [.bool false, encode install.model.interpretation.carrier .bool true],
            encode install.model.interpretation.carrier .bool witnessed] =
            pure (.bool false) := by
        cases witnessed <;> rfl
      rw [relates, computed, OracleComp.pure_inj] at related
      cases related
    simp only [Model.soundAfter, Model.searchAfter, Game.search, play, tsub_zero, setup_run]
    erw [map_pure]
    simp only [accepts]
    simp
    exact ⟨rfl, fun witnessed => unrelated witnessed⟩
  have lost : (install.model.soundAfter setup readsTrue sameAsOutput [] .bool .bool
      .bool).advantage statesTrue ≤ 0 := below
  rw [wins] at lost
  exact absurd lost (by simp)

/-! ## A setup that gives no value -/

/-- The setup with its public output read at the naturals: the keys give a Boolean, so the run
of the setup gives no value. -/
def misread : SetupAt := { setup with output := .nat }

theorem misread_run : install.model.setup misread [] = pure none := by
  kernel_rfl

/-- A player of the game of completeness that states true with the witness true. -/
noncomputable def givesTrue : (install.model.completeAfter misread readsOutput proving
    sameAsOutput [] .bool .bool .bool).Player :=
  fun _ => pure (ByteArray.empty, true, true, ())

/-- **A setup that gives no value counts against completeness**: the player wins the game of
completeness after it, whatever it states. -/
theorem misread_incomplete : (install.model.completeAfter misread readsOutput proving
    sameAsOutput [] .bool .bool .bool).advantage givesTrue = 1 := by
  simp only [Model.completeAfter, Model.searchAfter, Game.search, play, tsub_zero, misread_run]
  erw [map_pure]
  simp

/-- The player that states the output of the setup that gives its value, false. -/
noncomputable def givesFalse : (install.model.completeAfter setup readsOutput proving
    sameAsOutput [] .bool .bool .bool).Player :=
  fun _ => pure (ByteArray.empty, false, false, ())

/-- **The control**: after the setup that gives its value, the honest run accepts the statement
that is its output, and the player that states it wins nothing. -/
theorem setup_complete : (install.model.completeAfter setup readsOutput proving
    sameAsOutput [] .bool .bool .bool).advantage givesFalse = 0 := by
  simp only [Model.completeAfter, Model.searchAfter, Game.search, play, tsub_zero, setup_run]
  erw [map_pure]
  simp [accepts, verdict]

end DemonstrandumTests.Statement.Setup
