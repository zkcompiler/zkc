module

import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Goal
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Replay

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

/-- The scheme of a verifier, after the key generation. -/
def signing (verify : Resolved) : CheckedScheme :=
  ⟨[keyStage, silentStage vocabulary 0 signedClaim], related, fixedDeployment verify signer, [],
    [unforgeable]⟩

def first : Fin (signing acceptsAll).goals.length := ⟨0, Nat.zero_lt_one⟩

example : (signing acceptsAll).admitted vocabulary = true := by decide +kernel
example : (signing acceptsAll).signingInputs vocabulary = some (⟨.bytes, .bool, .bool⟩, 0) := by
  decide +kernel
-- The goal is covered: its error counts the signing oracle's queries, a class of the game.
example : install.model.covers (signing acceptsAll) first = true := by decide +kernel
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
example : install.model.covers { signing acceptsAll with stages := [silentStage vocabulary 0 .bytes] }
    first = false := by decide +kernel

/-- The generated keys. -/
def keys : Resolved := ((signing acceptsAll).keys vocabulary).get (by decide +kernel)

theorem keyed (verify : Resolved) : (signing verify).keys vocabulary = some keys :=
  (Option.some_get _).symm

/-- The honest run of the keys: the public key false, and the signer's secret true. -/
theorem setup_run : install.model.setup keys [] 2 =
    pure (some (.bool false, .tuple [.bool true, .tuple []])) := rfl

theorem generated (verify : Resolved) : (signing verify).verifier vocabulary = some verify := by
  unfold CheckedScheme.verifier
  rw [show (signing verify).hearer vocabulary = (signing acceptsAll).hearer vocabulary from rfl,
    show (signing verify).decision vocabulary = (signing acceptsAll).decision vocabulary from rfl]
  obtain ⟨hearer, heard⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : ((signing acceptsAll).hearer vocabulary).isSome = true)
  obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : ((signing acceptsAll).decision vocabulary).isSome = true)
  rw [heard, decided]
  rfl

theorem signed (verify : Resolved) : (signing verify).prover vocabulary = some signer := by
  unfold CheckedScheme.prover
  obtain ⟨speaker, spoken⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : ((signing acceptsAll).speaker vocabulary).isSome = true)
  rw [show (signing verify).speaker vocabulary = (signing acceptsAll).speaker vocabulary from rfl,
    spoken]
  rfl

/-- The template of unforgeability gives the game of forgery of the generated programs. -/
theorem played (verify : Resolved)
    (convention : (signing verify).signingInputs vocabulary = some (⟨.bytes, .bool, .bool⟩, 0))
    (budget : Budget) :
    unforgeability install.model (signing verify) none budget =
      some (install.model.forgery keys verify signer [] 2 0 .bytes .bool) := by
  unfold unforgeability
  rw [convention, generated, signed, keyed]
  rfl

/-! ## A forger -/

/-- The player that asks nothing and gives the empty message with the proof false. -/
noncomputable def forger : (install.model.forgery keys acceptsAll signer [] 2 0 .bytes .bool).Player :=
  fun _ => pure (ByteArray.empty, ByteArray.empty, false, ())

/-- Against the verifier that accepts every proof, the forger always wins. -/
theorem forger_wins :
    (install.model.forgery keys acceptsAll signer [] 2 0 .bytes .bool).advantage forger = 1 := by
  have certain : ∀ played : ProbComp Bool, played = pure true →
      Pr{let won ← played}[won = true] - 0 = 1 := by
    rintro _ rfl
    simp
  exact certain _ rfl

open Classical in
/-- The goal of unforgeability with the error zero is false at the verifier that accepts every
proof: the forger asks nothing and wins. -/
theorem forged_false : ¬ GoalStatement install.model (signing acceptsAll) first := by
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
    (install.model.forgery keys verify signer [] 2 0 .bytes .bool).advantage
      (replay install.model keys verify signer [] 2 0 .bytes .bool tag other message true) = 0 :=
  replay_loses ..

end DemonstrandumTests.Statement.Unforgeability
