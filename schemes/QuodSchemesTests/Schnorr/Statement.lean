module

import QuodSchemes.Schnorr.Spec
import QuodSchemesTests.Schnorr.Programs
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coverage
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Steps
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Replay

/-!
The Schnorr scheme as the statement reads it. Its assembly is valid and has the names that the
statement asks for. The scheme is admitted, its key generation has one signer whose secret is the
prover's witness, and the template of unforgeability gives the game of forgery of the generated
keys, verifier and prover: the goal is ready. Its reduction names a generic part that the registry
does not have, so no model covers it and the goal as worded is false: no solver is built for its
reduction, whatever the player. With a registered part in its place the model covers the goal, at
every order but zero, so that part is the only one missing. The scheme's statement is made at a
generator whose multiples are the group, each once: at the zero generator the check accepts the pair
of zeros.

As the goal is not covered, no theorem about a game holds it to a value. The value of its error, and
which code its reduction calls and how often, are stated here.

The code computes the check `z * G = R + c * X`, the relation `X = x * G` and the extraction
`(z - z') / (c - c')`, and the generated keys are a drawn secret `x` and the public key `x * G`. The
generated prover draws a nonce `r` and says `(r * G, r + c * x)` at the challenge of `r * G` and the
message, and nothing else. The generated verifier asks the same challenge and accepts where the
check holds, so it accepts `(r * G, r + c * x)`. A player that replays a signature that the oracle
gave wins nothing.
-/

namespace QuodSchemesTests.Schnorr

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodSchemes.Schnorr
open Programs (verifier prover)
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Group (group)

/-- The types of the claim, the signature as the transcript, and the secret, at no natural. -/
abbrev messageG : GroundTy := .bytes
abbrev transcriptG : GroundTy := .tuple [.tuple [.primitive key% "group", .primitive key% "field"]]
abbrev secretG : GroundTy := .primitive key% "field"

/-- The registry of deployments of the scheme's assembly: the statement layer's readers. -/
abbrev registry : Deployments := .transcriptAndChannel

-- The order is in the goal alone, so the kernel decides the admission, the convention and the
-- programs at one.
example (order : Nat) : (scheme order).admitted vocabulary registry = true :=
  ((scheme 0).goals_unread vocabulary (scheme order).goals registry).2.2.1.trans
    (by decide +kernel)

theorem proverInputs (order : Nat) :
    (scheme order).proverInputs vocabulary registry = some ⟨messageG, transcriptG, secretG⟩ :=
  ((scheme 0).goals_unread vocabulary (scheme order).goals registry).2.2.2.trans
    (by decide +kernel)

/-- The generated key generation with its signer. It is the same at every order of the group, as the
generated verifier and prover are (`Programs`). -/
def keyed : KeysAt := ((scheme 0).keysAt vocabulary secretG).get (by decide +kernel)

-- The signer is the first role of the key generation, and its result is the secret.
example : keyed.front = [] ∧ keyed.secret = secretG := by decide +kernel

theorem keysFound (order : Nat) : (scheme order).keysAt vocabulary secretG = some keyed :=
  ((scheme 0).goals_unread_keys vocabulary (scheme order).goals secretG).2.trans
    (Option.some_get _).symm
theorem verified (order : Nat) : (scheme order).verifier vocabulary registry = some verifier :=
  ((scheme 0).goals_unread vocabulary (scheme order).goals registry).1.trans
    (Option.some_get _).symm
theorem proved (order : Nat) : (scheme order).prover vocabulary registry = some prover :=
  ((scheme 0).goals_unread vocabulary (scheme order).goals registry).2.1.trans
    (Option.some_get _).symm

variable (F : Type) [Field F] [DecidableEq F] (G : Type) [AddCommGroup G] [Module F G]
  [DecidableEq G] [SampleableType F] (generator : G)

/-- The registry of deployments of the scheme's assembly is the statement layer's readers. -/
example : (assembly F G generator).deployments = registry := rfl

/-- The assembly has the units, the service and the problem that the request names, and is valid:
each unit that the text uses has one place in it. A statement over an assembly that is not valid
holds at no goal. -/
example : (assembly F G generator).names = request := rfl
example : (assembly F G generator).valid = true := rfl

/-! The code computes what the scheme is: the check, the relation and the extraction of the
logarithm, each at values that it names, by its meaning in the interpretation. -/

def groupValue (element : G) : Val (QuodLibrary.Group.carrier F G) :=
  .primitive key% "group" element
def fieldValue (scalar : F) : Val (QuodLibrary.Group.carrier F G) := .primitive key% "field" scalar

/-- The check of a signature `(R, z)` at the challenge `c` and the public key `X`:
`z * G = R + c * X`. -/
example (publicKey commitment : G) (message : ByteArray) (challenged response : F) :
    meaning (interpretation F G generator) check.linked []
        [.tuple [groupValue F G publicKey, .bytes message], groupValue F G commitment,
          fieldValue F G challenged, fieldValue F G response] =
      pure (.bool (decide (response • generator = commitment + challenged • publicKey))) :=
  rfl

/-- **The control of the generator**: at the zero generator the public key of every secret is
zero and the check accepts the pair of zeros at every message and challenge, so the statement is
made at a generator whose multiples are the group, each once. -/
example (message : ByteArray) (challenged secret : F) :
    meaning (interpretation F G (0 : G)) check.linked []
        [.tuple [groupValue F G (secret • (0 : G)), .bytes message], groupValue F G 0,
          fieldValue F G challenged, fieldValue F G 0] = pure (.bool true) := by
  have check : meaning (interpretation F G (0 : G)) check.linked []
      [.tuple [groupValue F G (secret • (0 : G)), .bytes message], groupValue F G 0,
        fieldValue F G challenged, fieldValue F G 0] =
      pure (.bool (decide ((0 : F) • (0 : G) = 0 + challenged • secret • (0 : G)))) := rfl
  rw [check]
  simp

/-- The relation: `X = x * G`. -/
example (publicKey : G) (message : ByteArray) (secret : F) :
    meaning (interpretation F G generator) KeyPair.linked []
        [.tuple [groupValue F G publicKey, .bytes message], fieldValue F G secret] =
      pure (.bool (decide (publicKey = secret • generator))) :=
  rfl

/-- The draw of a secret. -/
def draws : Operation (interpretation F G generator) :=
  ⟨Core.sample, [], [.primitive key% "field"], rfl, ()⟩

/-- A public key said in public. -/
def publishes (publicKey : G) : Operation (interpretation F G generator) :=
  ⟨Core.send, [], [.primitive key% "group"], rfl, (publicKey, ())⟩

/-- The generated keys, as the games run them: the signer draws the secret `x` and says the public
key `x * G`. The key is what was said and what both roles have, and the secret is the signer's. -/
example : meaning (interpretation F G generator) keyed.keys (List.range keyed.roles)
      (.tuple [] :: List.replicate keyed.roles (.tuple [])) =
    (do
      let secret : F ← perform (draws F G generator)
      let _ ← perform (publishes F G generator (secret • generator))
      pure (.tuple [.tuple [groupValue F G (secret • generator)],
        groupValue F G (secret • generator), .tuple [fieldValue F G secret, .tuple []]])) := by
  kernel_rfl

/-- So the secret is a witness of the public key, with every message. -/
example (message : ByteArray) (secret : F) :
    meaning (interpretation F G generator) KeyPair.linked []
        [.tuple [groupValue F G (secret • generator), .bytes message], fieldValue F G secret] =
      pure (.bool true) := by
  have related : meaning (interpretation F G generator) KeyPair.linked []
      [.tuple [groupValue F G (secret • generator), .bytes message], fieldValue F G secret] =
      pure (.bool (decide (secret • generator = secret • generator))) := rfl
  rw [related]
  simp

/-- The generation of a key decides nothing: at every key that is said, its decision gives this
key. -/
example (publicKey : G) :
    (KeyGeneration.linked.roleProgram? vocabulary .decide).map (fun decision =>
      meaning (interpretation F G generator) decision [] [.tuple [],
        .tuple [groupValue F G publicKey]]) = some (pure (groupValue F G publicKey)) := by
  kernel_rfl

/-! ## What a signer says and what a verifier checks -/

/-- The challenge, asked at a commitment and a message. -/
def asks (commitment : G) (message : ByteArray) : Operation (interpretation F G generator) :=
  ⟨QuodLibrary.MessageHash.challenge, [], [], rfl, (commitment, message, ())⟩

/-- A signature said in public: the commitment and the response, in one message. -/
def signs (commitment : G) (response : F) : Operation (interpretation F G generator) :=
  ⟨Core.send, [], [.tuple [.primitive key% "group", .primitive key% "field"]], rfl,
    ((commitment, response, ()), ())⟩

/-- A signature as a value. -/
def signatureValue (commitment : G) (response : F) : Val (QuodLibrary.Group.carrier F G) :=
  .tuple [groupValue F G commitment, fieldValue F G response]

/-- **The generated prover**, at every secret and every message: it draws a nonce `r`, asks the
challenge `c` at `r * G` and the message, and says `(r * G, r + c * x)`. -/
theorem meaning_prove (tag message : ByteArray) (publicKey : G) (secret : F) :
    meaning (interpretation F G generator) prover []
        [.bytes tag, groupValue F G publicKey, .bytes message, fieldValue F G secret] =
      (do
        let nonce : F ← perform (draws F G generator)
        let challenged : F ← perform (asks F G generator (nonce • generator) message)
        let _ ← perform (signs F G generator (nonce • generator) (nonce + challenged * secret))
        pure (.tuple [signatureValue F G (nonce • generator) (nonce + challenged * secret)])) := by
  kernel_rfl

/-- The check of a signature asks the challenge at the commitment and the message. -/
example (publicKey commitment : G) (message : ByteArray) (response : F) :
    meaning (interpretation F G generator) check_signature.linked []
        [.tuple [groupValue F G publicKey, .bytes message],
          signatureValue F G commitment response] =
      (do
        let challenged : F ← perform (asks F G generator commitment message)
        pure (.bool (decide (response • generator = commitment + challenged • publicKey)))) :=
  rfl

/-- The decision of the signing from its branch on, where the check of the signature gave this
value. -/
noncomputable def decides (publicKey commitment : G) (message : ByteArray) (response : F)
    (passes : Bool) :
    Process (interpretation F G generator) (Val (QuodLibrary.Group.carrier F G)) :=
  evalStatements (interpretation F G generator)
    ⟨[], meanings (interpretation F G generator) [] [(check_signature.linked, [])],
      packageMeanings (interpretation F G generator) [] []⟩ [] [
    .branch Core.unit .boolean 0 [
      .mk [.exit .reject, .branch Core.unit .variant 0 []] 0,
      .mk [.compute Core.unit (.tuple [])] 0],
    .compute Core.unit (.tuple [])] 0 []
    [.bool passes, signatureValue F G commitment response,
      .tuple [signatureValue F G commitment response],
      .tuple [groupValue F G publicKey, .bytes message]]

theorem decides_eq (publicKey commitment : G) (message : ByteArray) (response : F)
    (passes : Bool) :
    decides F G generator publicKey commitment message response passes =
      if passes then pure (.tuple []) else exit .reject := by
  unfold decides
  rw [evalStatements_cons, evalStatement_branch_boolean (interpretation F G generator) _ _ _ _ _ _ _
    passes rfl]
  cases passes
  · show ((exit .reject : Process (interpretation F G generator) _) >>= _) >>= _ = _
    simp
    rfl
  · rfl

/-- **The generated verifier**, at every public key, message and signature `(R, z)`: it asks the
challenge `c` at `R` and the message, and accepts where `z * G = R + c * X`. -/
theorem meaning_verify (tag message : ByteArray) (publicKey commitment : G) (response : F) :
    meaning (interpretation F G generator) verifier []
        [.bytes tag, groupValue F G publicKey, .bytes message,
          .tuple [signatureValue F G commitment response]] =
      (do
        let challenged : F ← perform (asks F G generator commitment message)
        if response • generator = commitment + challenged • publicKey then pure (.tuple [])
        else exit .reject) := by
  have opened : meaning (interpretation F G generator) verifier []
        [.bytes tag, groupValue F G publicKey, .bytes message,
          .tuple [signatureValue F G commitment response]] =
      (perform (asks F G generator commitment message) >>= fun challenged : F =>
        decides F G generator publicKey commitment message response
          (decide (response • generator = commitment + challenged • publicKey))) >>= pure := by
    kernel_rfl
  rw [opened, bind_pure]
  exact bind_congr fun challenged => (decides_eq ..).trans (if_congr decide_eq_true_iff rfl rfl)

/-- **The verifier accepts a signature `(r * G, r + c * x)`**, as the prover says it at a nonce `r`
where the challenge was `c` (`meaning_prove`): it asks the challenge at `r * G` and the message,
which the prover asked too, and at the answer `c` it accepts. -/
theorem honest (tag message : ByteArray) (secret nonce challenged : F) :
    ∃ rest : F → Process (interpretation F G generator) (Val (QuodLibrary.Group.carrier F G)),
      meaning (interpretation F G generator) verifier []
          [.bytes tag, groupValue F G (secret • generator), .bytes message,
            .tuple [signatureValue F G (nonce • generator) (nonce + challenged * secret)]] =
        perform (asks F G generator (nonce • generator) message) >>= rest ∧
      rest challenged = pure (.tuple []) :=
  ⟨_, meaning_verify F G generator tag message _ _ _, ite_eq_left (by rw [add_smul, mul_smul])⟩

/-! ## The goal -/

/-- **The scheme has this goal and no other**, at every order of the group. So what is stated here
of `goal` is so of the goal that the scheme states. -/
theorem goals_eq (order : Nat) : (scheme order).goals = [goal order] := rfl

/-- **The statement of the scheme** is that of its goal at the number of scalars, and is made at a
generator whose multiples are the elements of the group, each once. There the number of scalars is
the order of the group. -/
example [Fintype F] (names : ModelRequest)
    (position : Fin (scheme (Fintype.card F)).goals.length) :
    (statement F G generator names position ↔
      (Function.Bijective (fun scalar : F => scalar • generator) →
        (assembly F G generator).statement names (scheme (Fintype.card F)) position)) ∧
    (Function.Bijective (fun scalar : F => scalar • generator) → Nat.card G = Fintype.card F) :=
  ⟨Iff.rfl, fun once => (Nat.card_congr (Equiv.ofBijective _ once)).symm.trans
    Nat.card_eq_fintype_card⟩

/-- **The error of the goal**, at every order of the group but zero, every budget and every
advantage `Adv` of the solver: `sqrt (q * Adv) + (q / p + s * ((s + q) / p))`, where `q` is the
number of challenges in the budget and one more, `s` its number of signatures, and `p` the
order. -/
theorem goal_error (order : Nat) (positive : order ≠ 0) (budget : Budget) (advantage : ENNReal) :
    errorAt [] budget [advantage] (goal order).error =
      some (((budget oracle + 1) * advantage) ^ (1 / 2 : ℝ) +
        ((budget oracle + 1) * (1 / order) + budget Property.signingClass *
          ((budget Property.signingClass + (budget oracle + 1)) * (1 / order)))) := by
  simp [goal, challenges, errorAt, ratioTerms, NatExpr.eval?, positive]

/-- **The reduction of the goal** is one, to the discrete logarithm, of whose game it asks nothing.
Its part is the one that forks the adversary, which it runs twice, and it calls its code once. -/
example (order : Nat) (budget : Budget) :
    (goal order).reductions.map (fun reduction => (reduction.construction.generic,
      countAt [] budget reduction.construction.runs, countAt [] budget reduction.construction.calls,
      reduction.problem, reduction.counts)) =
    [(forking, some 2, some 1, QuodLibrary.Group.discreteLogarithm, [])] := rfl

/-- The code that the reduction calls is the extraction from two signatures with one commitment:
`(z - z') / (c - c')`. -/
example (order : Nat) (challenged challenged' response response' : F) :
    (goal order).reductions.map (fun reduction =>
      meaning (interpretation F G generator) reduction.construction.code []
        [fieldValue F G challenged, fieldValue F G challenged', fieldValue F G response,
          fieldValue F G response']) =
    [pure (fieldValue F G ((response - response') * (challenged - challenged')⁻¹))] :=
  rfl

/-! ## The game, and what covers the goal -/

/-- The preparation of unforgeability at a scheme with the generated code of this one: the goal
is ready. -/
theorem prepared (checked : CheckedScheme)
    (inputs : checked.proverInputs vocabulary registry = some ⟨messageG, transcriptG, secretG⟩)
    (verified : checked.verifier vocabulary registry = some verifier)
    (proved : checked.prover vocabulary registry = some prover)
    (found : checked.keysAt vocabulary secretG = some keyed) :
    (unforgeability (vocabulary := vocabulary)).prepare registry checked none =
      some ⟨⟨verifier, checked.relation, checked.naturals, ⟨messageG, transcriptG, secretG⟩⟩,
        prover, keyed⟩ := by
  simp only [unforgeability, Option.isSome_none, Bool.false_eq_true, ite_false, inputs, verified,
    proved, Option.bind_some, found, Option.map_some]

/-- The template of unforgeability gives the game of forgery: the keys run honestly, the signing
oracle runs the generated prover at the signer's secret, and the referee the generated
verifier. -/
theorem played (order : Nat) (budget : Budget) :
    unforgeability.play registry (model F G generator) (scheme order) none budget =
      some ((model F G generator).forgery keyed verifier prover [] messageG transcriptG) := by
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
error a value at every positive order. So the goal is refused for the missing part alone. -/
theorem registered_covered (order : Nat) (positive : order ≠ 0) :
    (model F G generator).covers registry (registered order) ⟨0, Nat.zero_lt_one⟩ = true := by
  rw [(model F G generator).covers_prepared (scheme := registered order)
    (position := ⟨0, Nat.zero_lt_one⟩) (template := unforgeability)
    (by simp [registered, scheme, goal, property, Property.completeness, Property.soundness,
      Property.knowledge, Property.unforgeability])
    (prepared _ (proverInputs order) (verified order) (proved order) (keysFound order))]
  unfold Model.runsCode
  rw [serviceKeys, names]
  simp only [registered, goal, reduction, Fin.getElem_fin, List.getElem_cons_zero,
    List.all_cons, List.all_nil, Model.coversReduction, problem, Option.any_some]
  rw [problemNames, show (scheme order).relation = KeyPair.linked from rfl,
    show (scheme order).naturals = [] from rfl]
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
  simp [Model.coversError, challenges, ratioTerms, NatExpr.eval?, positive]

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
    ((model F G generator).forgery keyed verifier prover [] messageG transcriptG).advantage
      (DemonstrandumTests.replay (model F G generator) keyed verifier prover [] messageG transcriptG
        tag other message fallback) = 0 :=
  DemonstrandumTests.replay_loses ..

end QuodSchemesTests.Schnorr
