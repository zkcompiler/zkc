module

import QuodSchemes.Schnorr.Spec
import Demonstrandum.Bridge.Goal
import DemonstrandumTests.Support.Replay

/-!
The Schnorr scheme as the statement reads it. The scheme is admitted, its key generation has
one signer whose secret is the prover's witness, and the template of unforgeability gives the
game of forgery of the generated keys, verifier and prover. The goal names a generic part that
the registry does not have, so no model covers it and its statement is false: no solver is
built for its reduction, whatever the player. With a registered part in its place the model
covers the goal, so that part is the only one missing. The code computes the check
`z * G = R + c * X`, the relation `X = x * G` and the extraction `(z - z') / (c - c')`. A player
that replays a signature that the oracle gave wins nothing.
-/

namespace QuodSchemesTests.Schnorr

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodSchemes.Schnorr
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Group (group)

/-- The types of the claim, the signature as the transcript, and the secret, at no natural. -/
abbrev messageG : GroundTy := .bytes
abbrev transcriptG : GroundTy := .tuple [.tuple [.primitive key% "group", .primitive key% "field"]]
abbrev secretG : GroundTy := .primitive key% "field"

/-- The registry of deployments of the scheme's assembly: the statement layer's readers. -/
abbrev registry : Deployments := .transcriptAndChannel

example (order : Nat) : (scheme order).admitted vocabulary registry = true := by
  change (CheckedScheme.mk [keyStage, signingStage] linkedRelation .direct [] []).admitted
    vocabulary registry = true
  decide +kernel

theorem signingInputs (order : Nat) :
    (scheme order).signingInputs vocabulary registry =
      some (⟨messageG, transcriptG, secretG⟩, 0) := by
  change (CheckedScheme.mk [keyStage, signingStage] linkedRelation .direct [] []).signingInputs
    vocabulary registry = some (⟨messageG, transcriptG, secretG⟩, 0)
  decide +kernel

/-- The generated keys, verifier and prover, which are the same at every order of the group. -/
def keys : Resolved := ((scheme 0).keys vocabulary).get (by decide +kernel)
def verify : Resolved := ((scheme 0).verifier vocabulary registry).get (by decide +kernel)
def prove : Resolved := ((scheme 0).prover vocabulary registry).get (by decide +kernel)

theorem keyed (order : Nat) : (scheme order).keys vocabulary = some keys := (Option.some_get _).symm
theorem verified (order : Nat) : (scheme order).verifier vocabulary registry = some verify :=
  (Option.some_get _).symm
theorem proved (order : Nat) : (scheme order).prover vocabulary registry = some prove :=
  (Option.some_get _).symm

variable (F : Type) [Field F] [DecidableEq F] (G : Type) [AddCommGroup G] [Module F G]
  [DecidableEq G] [SampleableType F] (generator : G)

/-- The registry of deployments of the scheme's assembly is the statement layer's readers. -/
example : (assembly F G generator).deployments = registry := rfl

/-! The code computes what the scheme is: the check, the relation and the extraction of the
logarithm, each at values that it names, by its meaning in the interpretation. -/

def groupValue (element : G) : Val (QuodLibrary.Group.carrier F G) :=
  .primitive key% "group" element
def fieldValue (scalar : F) : Val (QuodLibrary.Group.carrier F G) := .primitive key% "field" scalar

/-- The check of a signature `(R, z)` at the challenge `c` and the public key `X`:
`z * G = R + c * X`. -/
example (publicKey commitment : G) (message : ByteArray) (challenged response : F) :
    meaning (interpretation F G generator) linkedCheck []
        [.tuple [groupValue F G publicKey, .bytes message], groupValue F G commitment,
          fieldValue F G challenged, fieldValue F G response] =
      pure (.bool (decide (response • generator = commitment + challenged • publicKey))) :=
  rfl

/-- The relation: `X = x * G`. -/
example (publicKey : G) (message : ByteArray) (secret : F) :
    meaning (interpretation F G generator) linkedRelation []
        [.tuple [groupValue F G publicKey, .bytes message], fieldValue F G secret] =
      pure (.bool (decide (publicKey = secret • generator))) :=
  rfl

/-- The extraction from two signatures with one commitment: `(z - z') / (c - c')`. -/
example (challenged challenged' response response' : F) :
    meaning (interpretation F G generator) linkedExtract []
        [fieldValue F G challenged, fieldValue F G challenged', fieldValue F G response,
          fieldValue F G response'] =
      pure (fieldValue F G ((response - response') * (challenged - challenged')⁻¹)) :=
  rfl

/-- The template of unforgeability gives the game of forgery: the keys run honestly, the signing
oracle runs the generated prover at the signer's secret, and the referee the generated
verifier. -/
theorem played (order : Nat) (budget : Budget) :
    unforgeability registry (model F G generator) (scheme order) none budget =
      some ((model F G generator).forgery keys verify prove [] 2 0 messageG transcriptG) := by
  unfold unforgeability
  rw [signingInputs, verified, proved, keyed]
  rfl

def first (order : Nat) : Fin (scheme order).goals.length := ⟨0, Nat.zero_lt_one⟩

/-- The registry has no part at the key of the reduction, so no solver is built for it, from
any player of any game. -/
theorem unsolved (model : Model vocabulary) (naturals : List Nat) (game : Game) (budget : Budget)
    (player : game.Player) : model.solve naturals game budget player reduction = none := by
  unfold Model.solve
  have absent : genericParts reduction.construction.generic = none := by
    simp [genericParts, reduction, forking, GenericPart.identityKey, GenericPart.straightLineKey]
  split
  · rw [absent]
  · rfl

/-- No model covers the goal: its reduction names a part that the registry does not have. -/
theorem uncovered (model : Model vocabulary) (order : Nat) :
    model.covers registry (scheme order) (first order) = false := by
  simp [Model.covers, scheme, goal, first, reduction, genericKeys, forking,
    GenericPart.identityKey, GenericPart.straightLineKey]

/-- The scheme with its reduction naming a part that the registry has, in place of the part that
forks the adversary. -/
def registered (order : Nat) : CheckedScheme :=
  { scheme order with goals := [{ goal order with reductions :=
      [{ reduction with construction :=
        { reduction.construction with generic := GenericPart.straightLineKey } }] }] }

/-! What coverage reads of the model: its services, its counted classes and its problems. -/

theorem serviceKeys : (model F G generator).serviceKeys =
    [Core.send.key, Core.coin.key, Core.sample.key, QuodLibrary.MessageHash.challenge.key] := rfl

theorem classes : (model F G generator).classes.map (·.1) = [oracle] := rfl

theorem problem :
    ((model F G generator).problem QuodLibrary.Group.discreteLogarithm).isSome = true := rfl

/-- The rest of the goal is covered: with a registered part in place of the forking part, the
model runs the keys, the verifier, the prover and the relation, has the problem, and gives the
error a value at a positive order. So the goal is refused for the missing part alone. -/
theorem registered_covered :
    (model F G generator).covers registry (registered 7) ⟨0, Nat.zero_lt_one⟩ = true := by
  unfold Model.covers Model.runsCode
  rw [serviceKeys, classes]
  simp only [registered, goal, reduction, Fin.getElem_fin, List.getElem_cons_zero,
    List.all_cons, List.all_nil, problem]
  decide +kernel

/-- At the order zero the error's ratios have no value, and the goal is not covered. -/
theorem registered_order_zero :
    (model F G generator).covers registry (registered 0) ⟨0, Nat.zero_lt_one⟩ = false := by
  unfold Model.covers Model.runsCode
  rw [serviceKeys, classes]
  simp only [registered, goal, reduction, Fin.getElem_fin, List.getElem_cons_zero,
    List.all_cons, List.all_nil, problem]
  decide +kernel

/-- **The goal as worded is false**: at every budget, a player that asks nothing is within it,
and no solver is built for the reduction. -/
theorem goal_false (order : Nat) :
    ¬ GoalStatement registry (model F G generator) (scheme order) (first order) := by
  rintro ⟨maker, known, claim⟩
  obtain rfl : maker = unforgeability := (Option.some.inj known).symm
  obtain ⟨game, plays, -, claim⟩ := claim (fun _ => 0)
  obtain rfl := Option.some.inj ((played F G generator order _).symm.trans plays)
  obtain ⟨_, built, -⟩ := claim
    (fun _ => pure (ByteArray.empty, ByteArray.empty, (((0 : G), (0 : F), ()), ()), ()))
    (fun _ _ _ => isQueryBoundP_pure _ _ _)
  simp [scheme, goal, first, unsolved] at built

/-- **The replay of a signature wins nothing** in the game of forgery of the scheme. -/
example (tag other message : ByteArray)
    (fallback : El (model F G generator).interpretation.carrier transcriptG) :
    ((model F G generator).forgery keys verify prove [] 2 0 messageG transcriptG).advantage
      (DemonstrandumTests.replay (model F G generator) keys verify prove [] 2 0 messageG
        transcriptG tag other message fallback) = 0 :=
  DemonstrandumTests.replay_loses ..

end QuodSchemesTests.Schnorr
