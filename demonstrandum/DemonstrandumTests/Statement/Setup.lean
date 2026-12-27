module

import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Publication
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
read at another type, a player that asks nothing wins the game of completeness. A stage that
takes an argument of an instance is no stage of an admitted scheme, and keys that do not take
what the games give them are no setup: a setup of a family linked at the naturals has neither.
A setup that takes no argument and calls the setup of a family is a stage, and its scheme is
admitted.

Nothing is published of an instance whose verifier is this one. The verifier of a published
statement takes a tag, a claim and a proof, and this one takes the setup's output beside them. So
`Publishes`, which carries a goal to an instance, is for a scheme with no setup.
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

/-- The scheme after the setup. -/
def afterSetup : CheckedScheme :=
  ⟨[setupStage, silentStage vocabulary 0 pairClaim], sameAsOutput, [],
    [soundGoal]⟩

/-- The deployment of a verifier after the setup, with its prover. -/
def setupBy (verify : Resolved) : Deployment := fixedDeployment verify proving

def first : Fin afterSetup.goals.length := ⟨0, Nat.zero_lt_one⟩

example : afterSetup.admitted vocabulary (setupBy readsOutput) = true := by decide +kernel
example : afterSetup.admitted vocabulary (setupBy readsTrue) = true := by decide +kernel
example : afterSetup.contextAt = [.bool] := by decide +kernel
example : install.model.covers (setupBy readsOutput) afterSetup first = true := by decide +kernel
example : install.model.covers (setupBy readsTrue) afterSetup first = true := by decide +kernel

/-- The setup that the games run: the generated keys, the program of the setup's role, whatever
the deployment, and the types of their result. -/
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

-- No instance with this verifier is sound, at any catalogue, relation and bound: the verifier of a
-- statement takes three values, and this one takes four.
example {catalogue : Catalogue} {deployed : Quod.Datum.Instance}
    (generated : deployed.verifier = readsOutput) {types : Carriers} {claim witness : GroundTy}
    {relation : Relates types claim witness} {bound : Budget → ENNReal} :
    ¬ deployed.Sound catalogue types claim witness relation bound := by
  rintro ⟨-, -, _, _, runs, -⟩
  have takes := congrArg List.length runs.verifies.2.2.1
  rw [generated] at takes
  simp [parametersAt, readsOutput, code, Resolved.signature, Signature.atInstance] at takes

-- Nor is a goal of the scheme carried to an instance: what the two would have in common asks for a
-- scheme with no setup.
example (a : Assembly vocabulary) (deployment : Deployment) (catalogue : Catalogue)
    (deployed : Quod.Datum.Instance)
    {types : Carriers} {claim witness : GroundTy} (relation : Relates types claim witness) :
    ¬ Publishes a deployment afterSetup catalogue deployed relation :=
  fun tied => nomatch tied.verifier.bare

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

/-! ## A stage linked at an argument of an instance

A statement reads a stage by the signature of its source, and the games run the keys that
projection gives of the stage as it is linked. A setup whose speaking role's witness is of a
family of data, linked at the naturals, has keys that take a natural as that witness: the games
would give them the empty tuple, and no run of the setup would give a value. -/

/-- A family of data, as a type. -/
def family : Ty := .parameter 0 []

/-- A setup of one family of data: the witness of its speaking role is of the family, and the
role writes it as bytes; the public verifier's is the empty tuple. -/
def generic : Description where
  vocabulary := vocabulary
  families := [⟨0, .data⟩]
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := ⟨0, [⟨false, family, .bytes, ⟨[], []⟩, [], []⟩,
    ⟨true, Core.unit, Core.unit, ⟨[], []⟩, [], []⟩], Core.unit, Core.unit, Core.unit, ⟨[], []⟩⟩
  body := .mk [.own 0 (.compute .bytes
      (.function Core.formatWrite.key ⟨[.literal 0], [family]⟩ [1])),
    .shared (.compute Core.unit (.tuple []))] [0, 1, 0]

/-- The claim after that setup: its public output, the empty tuple, and the statement. -/
def unitClaim : Ty := .tuple [Core.unit, .bool]

/-- A relation of that claim that holds of every witness. -/
def always : Resolved := code [unitClaim, .bool] .bool (truth true)

/-- A scheme whose setup is the setup of a family, linked at a type. -/
def linkedAt (type : Ty) : CheckedScheme :=
  ⟨[.mk generic 0 [type] [] [] [] [], silentStage vocabulary 0 unitClaim], always, [], []⟩

-- The setup linked at the naturals is checked as a description, and is no stage of a scheme:
-- it takes a family from its instance.
example : (ResolvedDescription.mk generic 0 [.nat] [] [] [] []).checked vocabulary = true := by
  decide +kernel
example : (linkedAt .nat).stages.all (CheckedScheme.stageAdmitted vocabulary) = false := by
  decide +kernel
example : (linkedAt .nat).admitted vocabulary .transcript = false := by decide +kernel

-- Its keys are not of the shape that the games run, so the scheme has no setup, and no game
-- runs the keys on the empty tuple in place of a natural.
example : (linkedAt .nat).setupShaped vocabulary = false := by decide +kernel
example : (linkedAt .nat).setupAt vocabulary = none := by decide +kernel
example : (linkedAt .nat).staging vocabulary = none := by decide +kernel

-- The control: linked at the empty tuple, the keys take what the games give them and the
-- scheme has a setup. The stage still takes a family from its instance, and is not admitted.
example : (linkedAt Core.unit).setupShaped vocabulary = true := by decide +kernel
example : ((linkedAt Core.unit).setupAt vocabulary).isSome = true := by decide +kernel
example : (linkedAt Core.unit).stages.all (CheckedScheme.stageAdmitted vocabulary) = false := by
  decide +kernel

-- An admitted scheme has the setup that its games run: the scheme above has it by admission.
example : (afterSetup.staging vocabulary).isSome = true :=
  afterSetup.staging_of_admitted vocabulary
    (by decide +kernel : afterSetup.admitted vocabulary (setupBy readsOutput) = true)

-- The setup of the scheme above takes no argument and is a stage; linked at one natural of an
-- instance, or at a binding of an interface, it is none.
example : afterSetup.stages.all (CheckedScheme.stageAdmitted vocabulary) = true := by
  decide +kernel
example : CheckedScheme.stageClosed (.mk setupDescription 1 [] [] [] [] []) = false := by
  decide +kernel
example : ({ afterSetup with stages := [.mk setupDescription 1 [] [] [] [] [],
    silentStage vocabulary 0 pairClaim] } : CheckedScheme).admitted vocabulary
      (setupBy readsOutput) = false := by decide +kernel
example : CheckedScheme.stageClosed (.mk setupDescription 0 [] [[]] [] [] []) = false := by
  decide +kernel

-- A claim's stage of a family linked at the naturals is checked as a description and is no
-- stage of a scheme, at a relation of either claim. Its generated programs take a natural as
-- the claim, where the signature of its source read at no family gives the empty tuple.
def silentOf : Description := { silent vocabulary 0 family with families := [⟨0, .data⟩] }

def claimOf (claim : Ty) : CheckedScheme :=
  ⟨[.mk silentOf 0 [.nat] [] [] [] []], code [claim, .bool] .bool (truth true), [], []⟩

example : (ResolvedDescription.mk silentOf 0 [.nat] [] [] [] []).checked vocabulary = true := by
  decide +kernel
example : ((claimOf .nat).inputs vocabulary .transcript).map (·.claim) = some .nat := by
  decide +kernel
example : (claimOf .nat).admitted vocabulary .transcript = false ∧
    (claimOf Core.unit).admitted vocabulary .transcript = false := by decide +kernel

-- The keys are read at the scheme's naturals and the addresses of the roles: at a scheme of
-- one natural more than the setup's, they are not of the shape that the games run.
example : ({ afterSetup with naturals := [3] } : CheckedScheme).setupShaped vocabulary =
    false := by decide +kernel

-- The public output of the keys is of the type of the context: the keys of the setup above,
-- whose output is a Boolean, are of the shape that the games run.
example : (afterSetup.keysShape vocabulary).map (fun shape => (shape.2.2.1, shape.2.2.2)) =
    some (.bool, [.tuple []]) := by decide +kernel

/-! ## A description that takes a family, called by a setup that takes none

The setup of a family is a stage of a scheme as the child of a description that takes no
argument: the parent's signature is its own, and the child's family is an argument of the
parent's link. -/

/-- The roles of the setup of a family at the empty tuple. -/
def unitRoles : List Role :=
  [⟨false, Core.unit, .bytes, ⟨[], []⟩, [], []⟩, ⟨true, Core.unit, Core.unit, ⟨[], []⟩, [], []⟩]

/-- A setup that takes no argument and calls the setup of a family at the empty tuple. -/
def calling : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := [⟨0, unitRoles, Core.unit, Core.unit, Core.unit, ⟨[], []⟩⟩]
  signature := ⟨0, unitRoles, Core.unit, Core.unit, .tuple [Core.unit], ⟨[], []⟩⟩
  body := .mk [.invoke 0 [] [0, 1] 2 [1, 0] Core.unit [.bytes, Core.unit] Core.unit] [2, 1, 0]

/-- The calling setup, linked: its child is the setup of a family at the empty tuple. -/
def callingStage : ResolvedDescription :=
  .mk calling 0 [] [] [] [] [(.mk generic 0 [Core.unit] [] [] [] [], [])]

/-- The scheme whose setup is the calling setup. -/
def wrapped : CheckedScheme :=
  ⟨[callingStage, silentStage vocabulary 0 unitClaim], always, [], []⟩

example : CheckedScheme.stageAdmitted vocabulary callingStage = true := by decide +kernel
example : wrapped.setupShaped vocabulary = true := by decide +kernel
example : wrapped.admitted vocabulary .transcript = true := by decide +kernel

-- A scheme with a setup has no verifier and no prover over a channel, and is not admitted there.
example : wrapped.verifier vocabulary .channel = none ∧ wrapped.prover vocabulary .channel = none ∧
    wrapped.admitted vocabulary .channel = false := by decide +kernel

/-! ## A description that a stage lists and no program calls

A stage has the kinds of oracle message of the vocabulary, and so has every description that it
lists. The check of a program compares the kinds of the descriptions that it is emitted from. Those
of a description that is listed and not called are compared by the check of the stage alone. -/

/-- Vectors of naturals that are read one by one, of any length under one key. -/
def vectors (length : Nat) : KindDecl :=
  ⟨key% "vector", ⟨0, []⟩, .sequence .nat (.literal length), .bounded (.literal length), .nat,
    Core.sequenceItem.key, ⟨[.literal length], [.nat]⟩⟩

/-- The vocabulary with the vectors of two naturals. -/
def withVectors : Vocabulary := { vocabulary with kinds := [vectors 2] }

/-- The setup of the scheme above, which lists the setup of a family and does not call it. That one
has the vectors of a length. -/
def listing (length : Nat) : ResolvedDescription :=
  let family := { generic with vocabulary := { vocabulary with kinds := [vectors length] } }
  .mk { setupDescription with
      protocols := [⟨0, unitRoles, Core.unit, Core.unit, Core.unit, ⟨[], []⟩⟩] }
    0 [] [] [] [] [(.mk family 0 [Core.unit] [] [] [] [], [])]

/-- The scheme with that setup. -/
def listed (length : Nat) : CheckedScheme :=
  { afterSetup with stages := [listing length, silentStage vocabulary 0 pairClaim] }

/-- What admission asks of a scheme beside its stages. -/
def besideStages (scheme : CheckedScheme) : Bool :=
  scheme.kindsProvided (setupBy readsOutput) && scheme.coinsPermitted (setupBy readsOutput) &&
    scheme.claimShaped && scheme.setupShaped withVectors && scheme.relationShaped withVectors &&
    (scheme.prover withVectors (setupBy readsOutput)).all
      (CheckedScheme.programAdmitted withVectors) &&
    (scheme.verifier withVectors (setupBy readsOutput)).any
      (CheckedScheme.programAdmitted withVectors)

-- With the vectors of the vocabulary the setup is a stage, and the scheme is admitted. With longer
-- ones under the same key it is none, and the scheme is refused for that alone.
example : [2, 3].map (fun length => (CheckedScheme.stageAdmitted withVectors (listing length),
      besideStages (listed length), (listed length).admitted withVectors (setupBy readsOutput))) =
    [(true, true, true), (false, true, false)] := by decide +kernel

end DemonstrandumTests.Statement.Setup
