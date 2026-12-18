module

import QuodSchemes.Schnorr.Spec
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coverage
import DemonstrandumTests.Support.Replay

/-!
The Schnorr scheme as the statement reads it. The scheme is admitted, its key generation has
one signer whose secret is the prover's witness, and the template of unforgeability gives the
game of forgery of the generated keys, verifier and prover: the goal is ready. Its reduction
names a generic part that the registry does not have, so no model covers it and the goal as
worded is false: no solver is built for its reduction, whatever the player. With a registered
part in its place the model covers the goal, so that part is the only one missing. The scheme's
statement is made at a generator whose multiples are the group, each once: at the zero generator
the check accepts the pair of zeros. The code computes the check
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

theorem proverInputs (order : Nat) :
    (scheme order).proverInputs vocabulary registry = some ⟨messageG, transcriptG, secretG⟩ := by
  change (CheckedScheme.mk [keyStage, signingStage] linkedRelation .direct [] []).proverInputs
    vocabulary registry = some ⟨messageG, transcriptG, secretG⟩
  decide +kernel

/-- The generated key generation with its signer, verifier and prover, which are the same at
every order of the group. -/
def keyed : KeysAt := ((scheme 0).keysAt vocabulary secretG).get (by decide +kernel)
def verify : Resolved := ((scheme 0).verifier vocabulary registry).get (by decide +kernel)
def prove : Resolved := ((scheme 0).prover vocabulary registry).get (by decide +kernel)

-- The signer is the first role of the key generation, and its result is the secret.
example : keyed.front = [] ∧ keyed.secret = secretG := by decide +kernel

theorem keysFound (order : Nat) : (scheme order).keysAt vocabulary secretG = some keyed :=
  (Option.some_get _).symm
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

/-- **The control of the generator**: at the zero generator the public key of every secret is
zero and the check accepts the pair of zeros at every message and challenge, so the statement is
made at a generator whose multiples are the group, each once. -/
example (message : ByteArray) (challenged secret : F) :
    meaning (interpretation F G (0 : G)) linkedCheck []
        [.tuple [groupValue F G (secret • (0 : G)), .bytes message], groupValue F G 0,
          fieldValue F G challenged, fieldValue F G 0] = pure (.bool true) := by
  have check : meaning (interpretation F G (0 : G)) linkedCheck []
      [.tuple [groupValue F G (secret • (0 : G)), .bytes message], groupValue F G 0,
        fieldValue F G challenged, fieldValue F G 0] =
      pure (.bool (decide ((0 : F) • (0 : G) = 0 + challenged • secret • (0 : G)))) := rfl
  rw [check]
  simp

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

/-- The preparation of unforgeability at a scheme with the generated code of this one: the goal
is ready. -/
theorem prepared (checked : CheckedScheme)
    (inputs : checked.proverInputs vocabulary registry = some ⟨messageG, transcriptG, secretG⟩)
    (verified : checked.verifier vocabulary registry = some verify)
    (proved : checked.prover vocabulary registry = some prove)
    (found : checked.keysAt vocabulary secretG = some keyed) :
    (unforgeability (vocabulary := vocabulary)).prepare registry checked none =
      some ⟨⟨verify, checked.relation, checked.naturals, ⟨messageG, transcriptG, secretG⟩⟩, prove,
        keyed⟩ := by
  simp only [unforgeability, Option.isSome_none, Bool.false_eq_true, ite_false, inputs, verified,
    proved, Option.bind_some, found, Option.map_some]

/-- The template of unforgeability gives the game of forgery: the keys run honestly, the signing
oracle runs the generated prover at the signer's secret, and the referee the generated
verifier. -/
theorem played (order : Nat) (budget : Budget) :
    unforgeability.play registry (model F G generator) (scheme order) none budget =
      some ((model F G generator).forgery keyed verify prove [] messageG transcriptG) := by
  simp only [Template.play, unforgeability, Option.isSome_none, Bool.false_eq_true, ite_false,
    proverInputs, verified, proved, Option.bind_some, keysFound, Option.map_some,
    show (scheme order).naturals = [] from rfl]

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

/-- No model covers the goal, which is ready: its reduction names a part that the registry does
not have. -/
theorem uncovered (model : Model vocabulary) (order : Nat) :
    model.covers registry (scheme order) (first order) = false := by
  rw [model.covers_prepared (scheme := scheme order) (position := first order)
    (template := unforgeability)
    (by simp [scheme, goal, first, property, Property.completeness, Property.soundness,
      Property.knowledge, Property.unforgeability])
    (prepared _ (proverInputs order) (verified order) (proved order) (keysFound order))]
  simp [scheme, goal, first, reduction, Model.coversReduction, genericKeys, forking,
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

theorem names :
    (model F G generator).names unforgeability = [oracle, Property.signingClass] := rfl

theorem problem :
    (model F G generator).problem QuodLibrary.Group.discreteLogarithm =
      some (QuodLibrary.Group.logarithmGame F G generator) := rfl

omit [DecidableEq G] in
theorem problemNames : (QuodLibrary.Group.logarithmGame F G generator).names = [] := rfl

/-- The rest of the goal is covered: with a registered part in place of the forking part, the
model runs the keys, the verifier, the prover and the relation, has the problem, and gives the
error a value at a positive order. So the goal is refused for the missing part alone. -/
theorem registered_covered :
    (model F G generator).covers registry (registered 7) ⟨0, Nat.zero_lt_one⟩ = true := by
  rw [(model F G generator).covers_prepared (scheme := registered 7)
    (position := ⟨0, Nat.zero_lt_one⟩) (template := unforgeability)
    (by simp [registered, scheme, goal, property, Property.completeness, Property.soundness,
      Property.knowledge, Property.unforgeability])
    (prepared _ (proverInputs 7) (verified 7) (proved 7) (keysFound 7))]
  unfold Model.runsCode
  rw [serviceKeys, names]
  simp only [registered, goal, reduction, Fin.getElem_fin, List.getElem_cons_zero,
    List.all_cons, List.all_nil, Model.coversReduction, problem, Option.any_some]
  rw [problemNames]
  decide +kernel

/-- At the order zero the error's ratios have no value, and the goal is not covered. -/
theorem registered_order_zero :
    (model F G generator).covers registry (registered 0) ⟨0, Nat.zero_lt_one⟩ = false := by
  rw [(model F G generator).covers_prepared (scheme := registered 0)
    (position := ⟨0, Nat.zero_lt_one⟩) (template := unforgeability)
    (by simp [registered, scheme, goal, property, Property.completeness, Property.soundness,
      Property.knowledge, Property.unforgeability])
    (prepared _ (proverInputs 0) (verified 0) (proved 0) (keysFound 0))]
  unfold Model.runsCode
  rw [serviceKeys, names]
  simp only [registered, goal, reduction, Fin.getElem_fin, List.getElem_cons_zero,
    List.all_cons, List.all_nil, Model.coversReduction, problem, Option.any_some]
  rw [problemNames]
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
    ((model F G generator).forgery keyed verify prove [] messageG transcriptG).advantage
      (DemonstrandumTests.replay (model F G generator) keyed verify prove [] messageG transcriptG
        tag other message fallback) = 0 :=
  DemonstrandumTests.replay_loses ..

end QuodSchemesTests.Schnorr
