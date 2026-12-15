module

import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Goal
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.Fixed

/-!
A setup whose public output the verifier's check reads. The setup is a description of one role
that gives the Boolean false as its public output; the claim's stage reads the pair of that
output and the statement, and the verifier accepts where the statement is the setup's output.
The template of soundness runs the generated keys before the player chooses, and the statement
of soundness with error zero holds. The control is a verifier that reads the Boolean true
where the setup gave its output: a player that states true wins against it, and the statement
is false.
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

/-- The scheme of a verifier after the setup. -/
def afterSetup (verify : Resolved) : CheckedScheme :=
  ⟨[setupStage, silentStage vocabulary 0 pairClaim], sameAsOutput,
    fixedDeployment verify proving, [], [soundGoal]⟩

def first : Fin (afterSetup readsOutput).goals.length := ⟨0, Nat.zero_lt_one⟩

example : (afterSetup readsOutput).admitted vocabulary = true := by decide +kernel
example : (afterSetup readsTrue).admitted vocabulary = true := by decide +kernel
example : (afterSetup readsOutput).contextAt = [.bool] := by decide +kernel
example : install.model.covers (afterSetup readsOutput) first = true := by decide +kernel
example : install.model.covers (afterSetup readsTrue) first = true := by decide +kernel

/-- The generated keys. -/
def keys : Resolved := ((afterSetup readsOutput).keys vocabulary).get (by decide +kernel)

/-- The keys are the program of the setup's role, whatever the verifier. -/
theorem keyed (verify : Resolved) : (afterSetup verify).keys vocabulary = some keys :=
  (Option.some_get _).symm

/-- The honest run of the keys gives the Boolean false as the public output. -/
theorem setup_run : install.model.setup keys [] 1 = pure (some (.bool false, .tuple [.tuple []])) :=
  rfl

/-- The template of soundness runs the keys before the player chooses the statement, and gives
the verifier their public output. -/
theorem played (verify : Resolved) (generated : (afterSetup verify).verifier vocabulary = some verify)
    (convention : (afterSetup verify).inputs vocabulary = some ⟨.bool, .bool, .bool⟩)
    (budget : Budget) :
    soundness install.model (afterSetup verify) none budget =
      some (install.model.soundAfter keys verify sameAsOutput [] 1 .bool .bool .bool) :=
  soundness_after_setup install.model (afterSetup verify) generated rfl (keyed verify) convention
    none budget

theorem generated (verify : Resolved) :
    (afterSetup verify).verifier vocabulary = some verify := by
  unfold CheckedScheme.verifier
  rw [show (afterSetup verify).hearer vocabulary = (afterSetup readsOutput).hearer vocabulary
      from rfl, show (afterSetup verify).decision vocabulary =
      (afterSetup readsOutput).decision vocabulary from rfl]
  obtain ⟨hearer, heard⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : ((afterSetup readsOutput).hearer vocabulary).isSome = true)
  obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : ((afterSetup readsOutput).decision vocabulary).isSome = true)
  rw [heard, decided]
  rfl

theorem convention_reads :
    (afterSetup readsOutput).inputs vocabulary = some ⟨.bool, .bool, .bool⟩ := by decide +kernel
theorem convention_true :
    (afterSetup readsTrue).inputs vocabulary = some ⟨.bool, .bool, .bool⟩ := by decide +kernel

open Classical in
/-- **Soundness after the setup**: the verifier accepts where the statement is the setup's
output, which the relation relates, so no player wins. -/
theorem reads_sound : GoalStatement install.model (afterSetup readsOutput) first :=
  goalStatement_of_route install.model (afterSetup readsOutput) first (template := soundness) rfl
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
noncomputable def statesTrue : (install.model.soundAfter keys readsTrue sameAsOutput [] 1 .bool
    .bool .bool).Player :=
  fun _ => pure (ByteArray.empty, true, true, ())

open Classical in
/-- **The control**: the verifier that reads true where the setup gave false accepts the
statement true, which is not the setup's output; the player that states it wins, above the
error, zero. -/
theorem reads_true_false : ¬ GoalStatement install.model (afterSetup readsTrue) first := by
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
  have wins : (install.model.soundAfter keys readsTrue sameAsOutput [] 1 .bool .bool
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
    simp [unrelated, accepts]
    rfl
  have lost : (install.model.soundAfter keys readsTrue sameAsOutput [] 1 .bool .bool
      .bool).advantage statesTrue ≤ 0 := below
  rw [wins] at lost
  exact absurd lost (by simp)

end DemonstrandumTests.Statement.Setup
