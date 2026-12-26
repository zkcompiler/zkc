module

import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.Goal.Route
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Replay
import DemonstrandumTests.Support.KernelRfl

/-!
The template of unforgeability at a scheme of code written by hand: a key generation whose one
speaking role, the signer, keeps the Boolean true as its secret and gives the Boolean false as
the public key, and a claim's stage at the pair of the public key and a message. The template
gives the game of forgery. A player that asks nothing and gives a message with a proof wins it
against a verifier that accepts every proof, so the goal with the error zero is false there; a
player that gives a message that it asked the signing oracle wins nothing. The scheme's signer
is no Fiat-Shamir prover: the template reads the keys, the verifier and the prover alone.
-/

namespace DemonstrandumTests.Statement.Unforgeability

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

def unit : Ty := Core.unit

/-- The key generation: the signer keeps the Boolean true and the public key is false; the
public verifier's role has nothing. -/
def keyGeneration : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := ⟨0, [⟨false, unit, .bool, ⟨[], []⟩, [], []⟩, ⟨true, unit, unit, ⟨[], []⟩, [], []⟩],
    unit, .bool, unit, ⟨[], []⟩⟩
  body := .mk [.own 0 (.compute .bool (.boolean true)),
    .shared (.compute .bool (.boolean false)), .shared (.compute unit (.tuple []))] [1, 2, 0]

def keyStage : ResolvedDescription := .mk keyGeneration 0 [] [] [] [] []

/-- The claim of the claim's stage: the public key and the message. -/
def signedClaim : Ty := .tuple [.bool, .bytes]

/-- Every message is related to every secret. -/
def related : Resolved := code [signedClaim, .bool] .bool (.mk [.compute .bool (.boolean true)] 0)

/-- A verifier that accepts every proof. -/
def acceptsAll : Resolved := code [.bytes, .bool, .bytes, .bool] unit (.mk [.compute unit (.tuple [])] 0)

/-- A verifier that rejects every proof. -/
def rejectsAll : Resolved :=
  code [.bytes, .bool, .bytes, .bool] unit (.mk [.exit .reject, .compute unit (.tuple [])] 0)

/-- The signer: its proof is its secret. -/
def signer : Resolved := code [.bytes, .bool, .bytes, .bool] .bool (.mk [] 0)

def unforgeable : Goal Resolved :=
  ⟨Property.unforgeability, none, [], .mul (.count Property.signingClass) (.ratio (.literal 0) (.literal 1))⟩

/-- The scheme after the key generation, deployed by the deployment of the tests. -/
def signing : CheckedScheme :=
  ⟨[keyStage, silentStage vocabulary 0 signedClaim], related, fixedDeployment, [], [unforgeable]⟩

/-- The registry of a verifier, with the signer as its prover. -/
def signedBy (verify : Resolved) : Deployments := fixedDeployments verify signer

def first : Fin signing.goals.length := ⟨0, Nat.zero_lt_one⟩

/-- The model with one more service, of no port, charged at a name. -/
def idle (charge : Key) : Model vocabulary :=
  { install.model with
    ideals := [⟨⟨key% "idle", key% "idle", charge, []⟩, World.none _⟩] }

example : signing.admitted vocabulary (signedBy acceptsAll) = true := by decide +kernel
example : signing.proverInputs vocabulary (signedBy acceptsAll) = some ⟨.bytes, .bool, .bool⟩ := by
  decide +kernel
-- The key generation has one signer, the first role, whose result is the prover's witness.
example : (signing.keysAt vocabulary .bool).map (·.front) = some [] := by decide +kernel
-- The goal is covered: its error counts the signing oracle's queries, a class of the game.
example : install.model.covers (signedBy acceptsAll) signing first = true := by decide +kernel
-- A model that charges a service of its own at the name of the signing oracle's class is
-- refused: the game would have two classes of one name, and a budget one number for the two.
-- At another name the same model covers the goal.
example : (idle Property.signingClass).covers (signedBy acceptsAll) signing first = false := by
  decide +kernel
example : (idle (key% "idle")).covers (signedBy acceptsAll) signing first = true := by
  decide +kernel
example : (idle Property.signingClass).names unforgeability =
    [Property.signingClass, Property.signingClass] := rfl
-- Without the game's own class the count is refused.
example : Model.coversError [] (install.model.classes.map (·.1)) 0 (.count Property.signingClass) = false :=
  by decide +kernel
-- The square root of an error, which a bound by rewinding takes of a reduction's advantage, has
-- a value where the term under it has one.
example :
    errorAt [] (fun _ => 0) [] (.squareRoot (.ratio (.literal 4) (.literal 1))) = some 2 := by
  have four : (4 : ENNReal) = 2 ^ (2 : ℝ) := by rw [ENNReal.rpow_two]; norm_num
  simp only [errorAt, ratioTerms, NatExpr.eval?]
  simp
  rw [four, ← ENNReal.rpow_mul]
  norm_num
example (advantage : ENNReal) : errorAt [] (fun _ => 0) [advantage] (.squareRoot (.advantage 0)) =
    some (advantage ^ (1 / 2 : ℝ)) := by
  simp [errorAt]
example : errorAt [] (fun _ => 0) [] (.squareRoot (.ratio (.literal 4) (.literal 0))) = none := by
  simp [errorAt, ratioTerms, NatExpr.eval?]
example : Model.coversError [] [] 0 (.squareRoot (.advantage 0)) = false := by decide
example : Model.coversError [] [] 1 (.squareRoot (.advantage 0)) = true := by decide
-- A scheme with no setup has no signer: no game, and no coverage.
example : install.model.covers (signedBy acceptsAll)
    { signing with stages := [silentStage vocabulary 0 .bytes] } first = false := by
  decide +kernel

/-- The generated key generation with its signer. -/
def keyed : KeysAt := (signing.keysAt vocabulary .bool).get (by decide +kernel)

theorem keysFound : signing.keysAt vocabulary .bool = some keyed :=
  (Option.some_get _).symm

-- Whatever goals the scheme has, its keys and its key generation are those that it has with its
-- own.
example (goals : List (Goal Resolved)) :
    { signing with goals }.keys vocabulary = some keyed.keys ∧
      { signing with goals }.keysAt vocabulary .bool = some keyed :=
  have unread := signing.goals_unread_keys vocabulary goals .bool
  ⟨unread.1.trans (by decide +kernel), unread.2.trans keysFound⟩
-- The control: the stages are read. With the claim's stage alone the scheme has no keys.
example : { signing with stages := [silentStage vocabulary 0 signedClaim] }.keys vocabulary = none ∧
    { signing with stages := [silentStage vocabulary 0 signedClaim] }.keysAt vocabulary .bool =
      none := ⟨rfl, rfl⟩

/-- The honest run of the keys: the public key false, and the signer's secret true. -/
theorem setup_run : install.model.setup keyed.setup [] = pure (some (false, true, (), ())) := by
  kernel_rfl

theorem generated (verify : Resolved) :
    signing.verifier vocabulary (signedBy verify) = some verify := by
  unfold CheckedScheme.verifier
  obtain ⟨hearer, heard⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (signing.hearer vocabulary).isSome = true)
  obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (signing.decision vocabulary).isSome = true)
  rw [heard, decided]
  rfl

theorem signed (verify : Resolved) : signing.prover vocabulary (signedBy verify) = some signer := by
  unfold CheckedScheme.prover
  obtain ⟨speaker, spoken⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (signing.speaker vocabulary).isSome = true)
  rw [spoken]
  rfl

/-- The template of unforgeability gives the game of forgery of the generated programs. -/
theorem played (verify : Resolved)
    (convention : signing.proverInputs vocabulary (signedBy verify) = some ⟨.bytes, .bool, .bool⟩)
    (budget : Budget) :
    unforgeability.play (signedBy verify) install.model signing none budget =
      some (install.model.forgery keyed verify signer [] .bytes .bool) := by
  simp only [Template.play, unforgeability, Option.isSome_none, Bool.false_eq_true, ite_false,
    convention, generated, signed, Option.bind_some, keysFound, Option.map_some]
  rfl

/-! ## A forger -/

/-- The player that asks nothing and gives the empty message with the proof false. -/
noncomputable def forger : (install.model.forgery keyed acceptsAll signer [] .bytes .bool).Player :=
  fun _ => pure (ByteArray.empty, ByteArray.empty, false, ())

/-- Against the verifier that accepts every proof, the forger always wins. -/
theorem forger_wins :
    (install.model.forgery keyed acceptsAll signer [] .bytes .bool).advantage forger = 1 := by
  have certain : ∀ played : ProbComp Bool, played = pure true →
      Pr{let won ← played}[won = true] - 0 = 1 := by
    rintro _ rfl
    simp
  exact certain _ rfl

open Classical in
/-- The goal of unforgeability with the error zero is false at the verifier that accepts every
proof: the forger asks nothing and wins. -/
theorem forged_false : ¬ GoalStatement (signedBy acceptsAll) install.model signing first := by
  rintro ⟨maker, known, claim⟩
  obtain rfl : maker = unforgeability := (Option.some.inj known).symm
  obtain ⟨game, plays, -, claim⟩ := claim (fun _ => 0)
  obtain rfl := (Option.some.inj ((played acceptsAll (by decide +kernel) _).symm.trans plays))
  obtain ⟨solved, built, -, bound, valued, below⟩ := claim forger
    (fun _ _ _ => isQueryBoundP_pure _ _ _)
  obtain rfl : solved = [] := (Option.some.inj built).symm
  obtain rfl : bound = 0 := by
    simp [signing, unforgeable, first, errorAt, ratioTerms, NatExpr.eval?] at valued
    exact valued.symm
  rw [forger_wins] at below
  exact absurd below (by simp)

/-! ## The replay of a signature -/

/-- The replay of a signature that the oracle gave wins nothing, at this scheme as at every
other (`replay_loses`). -/
example (verify : Resolved) (tag other message : ByteArray) :
    (install.model.forgery keyed verify signer [] .bytes .bool).advantage
      (replay install.model keyed verify signer [] .bytes .bool tag other message true) = 0 :=
  replay_loses ..

end DemonstrandumTests.Statement.Unforgeability
