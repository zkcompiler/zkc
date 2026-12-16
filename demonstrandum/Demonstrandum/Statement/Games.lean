module

public import Demonstrandum.Statement.Model
public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Generic
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Spec.Run
public import Quod.Datum.Equality

/-!
# The games of the properties

The game of a property is a template written once over the generated programs of a checked
scheme (`Demonstrandum.CheckedScheme`): the verifier, the prover, the keys of a setup stage
and the scheme's relation. Its referee runs the meaning of a generated program, by the
interpreter, under the model's world, on what the player gives. So a claim is about the
verifier that the description's projection and the deployment give and about no other, and
what ties that verifier to a protocol is a theorem about its run and no part of the claim.

A template of a property (`Demonstrandum.Statement.Template`) prepares, from a scheme, the
pieces that its game takes, and its game is a total function of them, the model and the budget.

A player is a process over operations of the vocabulary: it asks the operations of the
model's ideal implementations, and draws by the operation `sample`. It says nothing on the
wire, draws no coin of a verifier and sends no oracle message: those are the honest code's,
and the model's world answers them where a program performs them. The counted classes are
the ideal services, each by its charge key. A sample is counted by none.

The verifier takes a tag, as bytes, the context, the claim and a proof; the prover takes a
tag, the context, the claim and a witness and gives a proof; the relation takes the claim and
a witness. The context is the public output of the setup stage, where the scheme has one:
the setup's program runs honestly before the player chooses anything, the player is given its
public output, and the verifier and the prover are given it as their context. The claim that
the player chooses is then a statement, and what the claim's stage and the relation read is the
pair of the setup's public output and the statement (`CheckedScheme.claimAt`): the game builds
it, so the stage's code and the relation read the output that the setup gave and no other. The
player gives the tag with the claim: a claim holds at every tag, since a tag is what a line
absorbs and no part of what is proved. A game exists where the generated programs and the
relation have these parameters at the scheme's naturals.

What code gives, a game reads at a ground type before it hands it on (`Model.runsAt`): the
prover's proof at the proof type, the setup's public output and the roles' results at the types
of the context and the roles, which the preparation supplies, and the signer's result at the
witness type. A value that does not read ends the run as a fault does. So no game passes a
universal value from code to code or to a relation: the relation is tested only at values of
their types (`inRelation`), and after a setup at the typed pair of the public output and a
statement. The relation is code, whose meaning at a value outside the type of its parameter is
whatever its branches say.

The verdict of a verifier is how its run ends, and nothing else: the claim's stage has the
empty tuple as its output, so the verifier accepts exactly where its run returns a value, and
it rejects by the exit `reject`. A relation holds where its meaning is the value true with no
operation: it computes, asks nothing and has no exit.

How an end with no verdict is read is part of each game. In the soundness game the player has
won where the verifier accepts and no witness is in the relation with the claim: a stop or a
fault of the verifier is no acceptance and counts for no one. In the completeness game the
player gives a claim and a witness and has won where they are in the relation and the prover
and then the verifier do not end with an acceptance: a stop or a fault of either is a failure
of the honest code, and so is a proof that does not read at the proof type. A verifier is total
at a model (`Model.total`) where none of its runs ends in a stop or a fault; at a total verifier
the soundness game has the advantage, player by player, of the game in which the verifier does
not reject a false claim (`Model.unrejected`).

The games of the templates (`property`):

- soundness (`Model.sound`, and `Model.soundAfter` after a setup);
- completeness (`completeness`), of which the deployment's source of coins decides the run:
  offline, where the verifier takes a proof, the prover runs and then the verifier on its proof
  (`Model.complete`, and `Model.completeAfter` after a setup); over a channel
  (`BlockSource.channel`), where the verifier takes no proof and hears, the two programs run
  against each other (`Model.completeOverChannel`): the verifier, at the addresses of the
  public verifier's roles, asks, and the prover, at those of the speaking roles, answers, by
  the run of two sides (`Demonstrandum.link`), the verifier drawing its coins as it hears;
- straight-line knowledge (`Model.knows`): the extractor is the goal's constructed algorithm,
  built by the theory's registry of generic parts (`genericParts`) from the adversary around
  the code part; the player has won where the verifier accepts and the extractor, run after
  the verifier in the world as the verifier left it, gives no witness in the relation. The
  preparation takes the part where its entry is marked as applying at every extractor's face
  (`GenericPart.extracts`), and takes the code part where it is checked code at the port of an
  extractor (`extractorPort`): at the scheme's naturals, with no operation, given a tag, the
  claim and the proof and giving a witness. The game is stated over values of their types: the
  extractor that the template builds reads what the part gives at the witness type
  (`Model.readExtractor`), and a value that does not read there is no witness. So a claim that
  has no witness gives none, and every player wins the game of knowledge at least as often as
  the game of soundness. A scheme with a setup has none;
- existential unforgeability under chosen messages (`Model.forgery`), at a scheme whose setup
  is a key generation with one speaking role, the signer: a search game with an oracle of the
  game's own (`Model.signingOracles`), which runs the generated prover at a statement that the
  player chooses, the setup's public output and the signer's result as the witness, in the
  model's world as it stands, and notes the statement. The setup writes its output and the
  signer's result into the game's state (`Signing`), where only the oracle reads them; the
  player is given the output. The player has won where the verifier, given the output, accepts
  its forgery and the oracle was never asked the forgery's statement, at any tag. The oracle's
  queries are a class of their own (`Property.signingClass`), which an error may count
  (`Template.ownClasses`). The model needs no operation for it: the oracle is the game's, not
  code's.

A goal that names another key (zero knowledge, honest-verifier zero knowledge, strong
unforgeability) has no template and claims what is false.

SKELETON: owed are the game of soundness over a channel (the adversary in the seat of the
speaking group against the verifier that hears); the game of zero knowledge, which is two
worlds and a distance (`Game.distinguish`), the real one running the generated prover and the
ideal one a simulator that is a constructed algorithm, which programs the random oracle: an
operation that the model's port does not have, and a face of a generic part that reads the
adversary's queries as values; the same reading is what a rewinding part of the registry needs
to fork the adversary at a query of the hash and to answer the signing oracle without the
secret, so a goal of unforgeability with a reduction to a problem builds no solver yet.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-! ## What a player asks -/

/-- The operations of a player of a property's game: a sample of its own, and the operations
of the model's ideal implementations. -/
def Model.asked (model : Model vocabulary) : List OperationKey :=
  Core.sample.key :: model.ideals.flatMap (·.provides)

/-- What a player asks, the model's world answers. -/
theorem Model.asked_provided (model : Model vocabulary) (key : OperationKey)
    (asked : model.asked.contains key = true) : model.serviceKeys.contains key = true := by
  simp only [Model.asked, Model.serviceKeys, List.contains_cons, List.contains_append,
    List.contains_nil, Bool.or_eq_true, Bool.or_false] at asked ⊢
  rcases asked with sample | ideal
  · exact .inr (.inr (.inl sample))
  · exact .inr (.inr (.inr ideal))

/-- One counter per installed service. Its class includes every request
at any of the ports, even when an answer is already cached. -/
def Model.classes (model : Model vocabulary) :
    List (Key × ({ operation : Operation model.interpretation //
      within model.asked operation = true } → Bool)) :=
  model.ideals.map fun ideal =>
    (ideal.service.charge, fun operation => ideal.provides.contains operation.val.declaration.key)

/-! ## The entries and the relation -/

/-- The ground types of the parameters of code in hand, at naturals. Code in hand has its
families bound, so its types read no family. -/
def parametersAt (code : Resolved) (naturals : List Nat) : List GroundTy :=
  code.signature.parameters.map (Ty.eval naturals [] [])

/-- A relation in code holds of values where its meaning at them is the value true with no
operation. -/
def relates (I : Interpretation vocabulary) (relation : Resolved) (naturals : List Nat)
    (values : List (Val I.carrier)) : Prop :=
  meaning I relation naturals values = pure (.bool true)

/-- A witness of a type is in a relation in code with a claim of a type where the relation holds
of their universal forms. Every game tests the relation by it, at a claim and a witness that are
both values of their types: what a player gives, what an extractor gives once it is read at the
witness type, and after a setup the typed pair of the public output and a statement. -/
def inRelation (I : Interpretation vocabulary) (relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy) (stated : El I.carrier claim) (known : El I.carrier witness) :
    Prop :=
  relates I relation naturals [encode I.carrier claim stated, encode I.carrier witness known]

/-- The run of an entry of a scheme under the model's world, from a state of the world. An
operation that the model's world does not answer is a fault. -/
noncomputable def Model.runs (model : Model vocabulary) (entry : Resolved) (naturals : List Nat)
    (values : List (Val model.interpretation.carrier)) :
    StateT model.world.State ProbComp (Except Ending (Val model.interpretation.carrier)) :=
  Execution.run model.services (meaning model.interpretation entry naturals values)

/-- How a run of code ends, read at a ground type: a value that reads at the type is its typed
form, and a value that does not ends the run as a fault does. -/
def readEnd (carrier : Carriers) (type : GroundTy) :
    Except Ending (Val carrier) → Except Ending (El carrier type)
  | .ok value =>
    match decode carrier type value with
    | some typed => .ok typed
    | none => .error .fault
  | .error ended => .error ended

/-- **The typed run of code**: the run of an entry under the model's world, its value read at a
ground type (`readEnd`). Every game reads what code gives by it before it hands the value on. -/
noncomputable def Model.runsAt (model : Model vocabulary) (entry : Resolved)
    (naturals : List Nat) (values : List (Val model.interpretation.carrier)) (type : GroundTy) :
    StateT model.world.State ProbComp (Except Ending (El model.interpretation.carrier type)) :=
  readEnd model.interpretation.carrier type <$> model.runs entry naturals values

/-! ## The games -/

/-- A game of a model that a player of operations wins or loses: nothing is hidden and
nothing is shown, and the referee reads what the player gives in the model's world as the
player left it. -/
noncomputable def Model.search (model : Model vocabulary) {Output : Type}
    (referee : Output → StateT model.world.State ProbComp Bool) : Game :=
  Game.search (restrict model.interpretation (within model.asked))
    (model.world.narrow model.asked_provided).handler model.world.initial
    (pure ((), ())) (fun _ => referee) 0 model.classes

open Classical in
/-- The game of a false claim, at a reading of the outcome of a verifier, at the types of a
claim, a proof and a witness. A player gives a tag, a claim and a proof. It has won where the
reading of the outcome of `verify` of them is true and no witness is in the relation with the
claim. -/
noncomputable def Model.falseClaim (model : Model vocabulary)
    (reading : Except Ending (Val model.interpretation.carrier) → Bool)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy) : Game :=
  model.search fun (given : ElAll model.interpretation.carrier [.bytes, claim, proof]) => do
    let outcome ← model.runs verify naturals (encodeAll model.interpretation.carrier _ given)
    pure (reading outcome &&
      decide (¬ ∃ witnessed : El model.interpretation.carrier witness,
        inRelation model.interpretation relation naturals claim witness given.2.1 witnessed))

/-- The game of soundness of a verifier and a relation at the types of a claim, a proof and
a witness. A player gives a tag, a claim and a proof. It has won where `verify` of them
accepts, that is returns a value, and no witness is in the relation with the claim. A stop or
a fault of `verify` is no acceptance. -/
noncomputable def Model.sound (model : Model vocabulary) (verify relation : Resolved)
    (naturals : List Nat) (claim proof witness : GroundTy) : Game :=
  model.falseClaim accepts verify relation naturals claim proof witness

/-- The game in which a verifier does not reject a false claim: a player has won where `verify`
of what it gives does not end with a rejection (it accepts, stops or faults) and no witness is
in the relation with the claim. No property names it. Every bound of it is a bound of the game
of soundness, and at a verifier that is total at the model the two games have the same
advantage for every player; the bound of a verifier on hashed lines is proved for it. -/
noncomputable def Model.unrejected (model : Model vocabulary) (verify relation : Resolved)
    (naturals : List Nat) (claim proof witness : GroundTy) : Game :=
  model.falseClaim notRejected verify relation naturals claim proof witness

/-- A verifier is total at a model and at the types of a claim and a proof where no run of it,
from any state of the model's world and on any tag, claim and proof of those types, ends in a
stop or a fault: every outcome of every run is a verdict.

The interpreter may stop where printed code goes on: at a value outside a domain, at an
operation outside an interface. The game of soundness counts a stop for no one, so of printed
code that agrees with the interpreter only up to the interpreter's first stop it says what it
says of the interpreter's run where the verifier is total, and there the game of soundness
and the game in which the verifier does not reject a false claim (`Model.unrejected`) are won
alike by every player. -/
def Model.total (model : Model vocabulary) (verify : Resolved) (naturals : List Nat)
    (claim proof : GroundTy) : Prop :=
  ∀ (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
    (state : model.world.State),
    ∀ ended ∈ support ((model.runs verify naturals
        (encodeAll model.interpretation.carrier _ given)).run state),
      verdict ended.1 ≠ none

/-- The verdict of the honest run, at the values that the prover and the verifier are both given
first (the tag, the context and the claim) and the witness: whether `prove` of them and the
witness gives a proof of the proof type that `verify` of them and the proof accepts. The proof is
read at its type before the verifier is given it. A stop or a fault of either is no acceptance,
and so is a proof that does not read. -/
noncomputable def Model.honest (model : Model vocabulary) (verify prove : Resolved)
    (naturals : List Nat) (proof : GroundTy) (leading : List (Val model.interpretation.carrier))
    (known : Val model.interpretation.carrier) : StateT model.world.State ProbComp Bool := do
  match ← model.runsAt prove naturals (leading ++ [known]) proof with
  | .ok made =>
    accepts <$> model.runs verify naturals
      (leading ++ [encode model.interpretation.carrier proof made])
  | .error _ => pure false

open Classical in
/-- The game of completeness of a prover, a verifier and a relation at the types of a claim, a
proof and a witness. A player gives a tag, a claim and a witness. It has won where the witness
is in the relation with the claim and the honest run of them is no acceptance. -/
noncomputable def Model.complete (model : Model vocabulary) (verify prove relation : Resolved)
    (naturals : List Nat) (claim proof witness : GroundTy) : Game :=
  model.search fun (given : ElAll model.interpretation.carrier [.bytes, claim, witness]) => do
    let tag := encode model.interpretation.carrier .bytes given.1
    let stated := encode model.interpretation.carrier claim given.2.1
    let known := encode model.interpretation.carrier witness given.2.2.1
    let accepted ← model.honest verify prove naturals proof [tag, stated] known
    pure (decide (inRelation model.interpretation relation naturals claim witness given.2.1
      given.2.2.1) && !accepted)

/-! ## A setup run honestly -/

/-- A setup as the games run it: the generated keys, the number of the setup stage's roles, and
the types of the keys' result, which is the transcript, the public output and the tuple of the
roles' results. -/
structure SetupAt where
  keys : Resolved
  roles : Nat
  transcript : GroundTy
  output : GroundTy
  results : List GroundTy
  deriving DecidableEq

/-- The type of the keys' result. -/
abbrev SetupAt.result (setup : SetupAt) : GroundTy :=
  .tuple [setup.transcript, setup.output, .tuple setup.results]

/-- The honest run of the keys of a setup stage, before the player chooses anything: at the
scheme's naturals and the addresses of the stage's roles, on the empty tuple as the claim and
as every role's witness, read at the type of the keys' result. It gives the public output and
the results of the roles at their types, or none where the run does not end with a value of
that type. -/
noncomputable def Model.setup (model : Model vocabulary) (setup : SetupAt) (naturals : List Nat) :
    StateT model.world.State ProbComp (Option (El model.interpretation.carrier setup.output ×
      ElAll model.interpretation.carrier setup.results)) := do
  match ← model.runsAt setup.keys (naturals ++ List.range setup.roles)
      (.tuple [] :: List.replicate setup.roles (.tuple [])) setup.result with
  | .ok (_, output, results, ()) => pure (some (output, results))
  | .error _ => pure none

/-- A game of a model after a setup: the setup runs in the model's world, what it shows is the
player's input and the referee's, and the referee reads what the player gives in the model's
world as the player left it. -/
noncomputable def Model.searchAfter (model : Model vocabulary) {Shown Kept Output : Type}
    (setup : StateT model.world.State ProbComp (Option (Shown × Kept)))
    (referee : Option Shown → Output → StateT model.world.State ProbComp Bool) : Game :=
  Game.search (restrict model.interpretation (within model.asked))
    (model.world.narrow model.asked_provided).handler model.world.initial
    ((fun made => (made.map Prod.fst, made.map Prod.fst)) <$> setup) referee 0 model.classes

open Classical in
/-- The game of soundness after a setup: the keys run honestly and the player is given their
public output, at its type; it gives a tag, a statement and a proof, and has won where the
verifier, given the public output as its context, accepts and no witness is in the relation with
the claim, which is the typed pair of the public output and the statement. A setup that does not
end with a value of its type is won by no one. -/
noncomputable def Model.soundAfter (model : Model vocabulary) (setup : SetupAt)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy) : Game :=
  model.searchAfter (model.setup setup naturals)
    fun made (given : ElAll model.interpretation.carrier [.bytes, claim, proof]) =>
      match made with
      | none => pure false
      | some output => do
        let values := encodeAll model.interpretation.carrier _ given
        let outcome ← model.runs verify naturals
          (values.take 1 ++ encode model.interpretation.carrier setup.output output ::
            values.drop 1)
        pure (accepts outcome &&
          decide (¬ ∃ witnessed : El model.interpretation.carrier witness,
            inRelation model.interpretation relation naturals (.tuple [setup.output, claim])
              witness (output, given.2.1, ()) witnessed))

open Classical in
/-- The game of completeness after a setup: the keys run honestly and the player is given their
public output, at its type; it gives a tag, a statement and a witness, and has won where the
witness is in the relation with the claim, which is the typed pair of the public output and the
statement, and the honest run, given the public output as its context, is no acceptance. A setup
that does not end with a value of its type is won by every player: the keys are the scheme's, so
their failure is a failure of the honest run. -/
noncomputable def Model.completeAfter (model : Model vocabulary) (setup : SetupAt)
    (verify prove relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy) :
    Game :=
  model.searchAfter (model.setup setup naturals)
    fun made (given : ElAll model.interpretation.carrier [.bytes, claim, witness]) =>
      match made with
      | none => pure true
      | some output => do
        let tag := encode model.interpretation.carrier .bytes given.1
        let stated := encode model.interpretation.carrier claim given.2.1
        let known := encode model.interpretation.carrier witness given.2.2.1
        let accepted ← model.honest verify prove naturals proof
          [tag, encode model.interpretation.carrier setup.output output, stated] known
        pure (decide (inRelation model.interpretation relation naturals
            (.tuple [setup.output, claim]) witness (output, given.2.1, ()) given.2.2.1) &&
          !accepted)

/-! ## Completeness over a channel -/

/-- The verdict of the honest run over a channel at a tag, a claim and a witness as values: the
verifier, at the addresses `verifiers`, given the tag and the claim, and the prover, at the
addresses `speakers`, given the tag, the claim and the witness, run against each other under
the model's world (`Demonstrandum.link`): the verifier asks, and what one says in public the
other hears, the verifier drawing its coins from the model's world as it hears. It accepts
where the run ends with a value. A stop, a fault or a rejection of either, and a node of one
that the other does not meet, is no acceptance. -/
noncomputable def Model.honestOverChannel (model : Model vocabulary) (verify prove : Resolved)
    (naturals verifiers speakers : List Nat) (tag stated known : Val model.interpretation.carrier) :
    StateT model.world.State ProbComp Bool :=
  accepts <$> Execution.run model.services
    (link verifiers speakers (meaning model.interpretation verify naturals [tag, stated])
      (meaning model.interpretation prove naturals [tag, stated, known]))

open Classical in
/-- The game of completeness over a channel of a prover, a verifier and a relation at the types
of a claim and a witness, with the addresses of the two sides. A player gives a tag, a claim
and a witness. It has won where the witness is in the relation with the claim and the honest
run over the channel is no acceptance. -/
noncomputable def Model.completeOverChannel (model : Model vocabulary)
    (verify prove relation : Resolved) (naturals verifiers speakers : List Nat)
    (claim witness : GroundTy) : Game :=
  model.search fun (given : ElAll model.interpretation.carrier [.bytes, claim, witness]) => do
    let tag := encode model.interpretation.carrier .bytes given.1
    let stated := encode model.interpretation.carrier claim given.2.1
    let known := encode model.interpretation.carrier witness given.2.2.1
    let accepted ← model.honestOverChannel verify prove naturals verifiers speakers tag stated
      known
    pure (decide (inRelation model.interpretation relation naturals claim witness given.2.1
      given.2.2.1) && !accepted)

/-! ## Unforgeability -/

/-- A setup that is a key generation with one signer: the keys, the number of the roles, the
types of the transcript and the public output, and the types of the roles' results, split at the
signer's: those of the roles before it, the signer's, which is the prover's witness, and those
after it. -/
structure KeysAt where
  keys : Resolved
  roles : Nat
  transcript : GroundTy
  output : GroundTy
  front : List GroundTy
  secret : GroundTy
  back : List GroundTy
  deriving DecidableEq

/-- The setup that a key generation runs. -/
abbrev KeysAt.setup (keyed : KeysAt) : SetupAt :=
  ⟨keyed.keys, keyed.roles, keyed.transcript, keyed.output,
    keyed.front ++ keyed.secret :: keyed.back⟩

/-- The values of a tuple after its first items. -/
def ElAll.after {carrier : Carriers} :
    (front : List GroundTy) → {rest : List GroundTy} → ElAll carrier (front ++ rest) →
      ElAll carrier rest
  | [], _, values => values
  | _ :: front, _, values => ElAll.after front values.2

/-- What a game with a signing oracle keeps beside the model's world: the setup's public output
and the signer's result, at their types, where the setup ended with them, and the statements
that the oracle was asked, in order. -/
structure Signing (carrier : Carriers) (output secret : GroundTy) where
  keys : Option (El carrier output × El carrier secret)
  asked : List (Val carrier)

/-- The oracles of a game with a signing oracle: the operations that a player of a property's
game asks, and the signing oracle, asked at a tag and a statement, which gives a proof, or none
where the honest prover gives none. -/
abbrev Model.signingOracles (model : Model vocabulary) (statement proof : GroundTy) :=
  restrict model.interpretation (within model.asked) +
    (ElAll model.interpretation.carrier [.bytes, statement] →ₒ
      Option (El model.interpretation.carrier proof))

/-- The classes of a game with a signing oracle: one counter per installed service, of the
operations, and the signing oracle's, of its queries. -/
def Model.signingClasses (model : Model vocabulary) (statement proof : GroundTy) :
    List (Key × ((model.signingOracles statement proof).Domain → Bool)) :=
  model.classes.map (fun (charge, counted) => (charge, Sum.elim counted fun _ => false)) ++
    [(Property.signingClass, Sum.isRight)]

/-- The world of a game with a signing oracle. The model's world answers what a player asks.
The signing oracle, asked at a tag and a statement, runs the prover at the tag, the setup's
public output, the statement and the signer's result, in the model's world as it stands, its
value read at the proof's type; it notes the statement and gives the proof where the prover ends
with a value of the proof's type. Before a setup that ended with its output and the signer's
result, it gives none. -/
noncomputable def Model.signingWorld (model : Model vocabulary) (prove : Resolved)
    (naturals : List Nat) (output secret statement proof : GroundTy) :
    QueryImpl.Stateful unifSpec (model.signingOracles statement proof)
      (model.world.State × Signing model.interpretation.carrier output secret) :=
  ⟨fun
    | .inl asked => StateT.mk fun held =>
      (fun (answer, next) => (answer, (next, held.2))) <$>
        ((model.world.narrow model.asked_provided).handler asked).run held.1
    | .inr given => StateT.mk fun held =>
      match held.2.keys with
      | none => pure (none, held)
      | some (made, signer) => do
        let stated := encode model.interpretation.carrier statement given.2.1
        let (outcome, next) ← (model.runsAt prove naturals
          [encode model.interpretation.carrier .bytes given.1,
            encode model.interpretation.carrier output made, stated,
            encode model.interpretation.carrier secret signer] proof).run held.1
        pure (outcome.toOption, (next, { held.2 with asked := held.2.asked ++ [stated] }))⟩

/-- The setup of a game with a signing oracle: the keys run honestly in the model's world; the
public output and the signer's result, at their types, are written into the game's state, and
the player is given the public output. -/
noncomputable def Model.signingSetup (model : Model vocabulary) (keyed : KeysAt)
    (naturals : List Nat) :
    StateT (model.world.State × Signing model.interpretation.carrier keyed.output keyed.secret)
      ProbComp (Unit × Option (El model.interpretation.carrier keyed.output)) :=
  StateT.mk fun held => do
    let (made, next) ← (model.setup keyed.setup naturals).run held.1
    let pair := made.map fun (output, results) => (output, (ElAll.after keyed.front results).1)
    pure (((), pair.map Prod.fst), (next, { held.2 with keys := pair }))

open Classical in
/-- **The game of existential unforgeability under chosen messages** of a key generation with
one signer, a verifier and a prover, at the types of a statement and a proof. The setup runs
honestly and the player is given its public output; it asks the model's operations and the
signing oracle, and gives a tag, a statement and a proof. It has won where the verifier, at the
tag, the setup's public output, the statement and the proof, run in the model's world as the
player left it, accepts, and the signing oracle was never asked the statement, at any tag: a
statement that the oracle was asked is not a forgery, whatever proof it gave. A setup that does
not end with values of its types is won by no one. -/
noncomputable def Model.forgery (model : Model vocabulary) (keyed : KeysAt)
    (verify prove : Resolved) (naturals : List Nat) (statement proof : GroundTy) : Game :=
  Game.search (model.signingOracles statement proof)
    (model.signingWorld prove naturals keyed.output keyed.secret statement proof)
    (model.world.initial, ⟨none, []⟩) (model.signingSetup keyed naturals)
    (fun _ (given : ElAll model.interpretation.carrier [.bytes, statement, proof]) =>
      StateT.mk fun held =>
        match held.2.keys with
        | none => pure (false, held)
        | some (output, _) => do
          let stated := encode model.interpretation.carrier statement given.2.1
          let (outcome, next) ← (model.runs verify naturals
            [encode model.interpretation.carrier .bytes given.1,
              encode model.interpretation.carrier keyed.output output, stated,
              encode model.interpretation.carrier proof given.2.2.1]).run held.1
          pure (accepts outcome && decide (stated ∉ held.2.asked), (next, held.2)))
    0 (model.signingClasses statement proof)

/-! ## Straight-line knowledge -/

/-- The value of code that performs no operation, as a call of a generic part: none where the
code performs an operation or ends without a value. -/
noncomputable def Model.call (model : Model vocabulary) (code : Resolved) (naturals : List Nat)
    {Index : Type} (oracles : OracleSpec.{0, 0} Index) :
    QueryImpl (Call (Val model.interpretation.carrier)) (OracleComp oracles) :=
  ⟨fun values => (simulateQ
    (⟨fun _ => failure⟩ : QueryImpl (signature model.interpretation) (OptionT (OracleComp oracles)))
    (meaning model.interpretation code naturals values)).run⟩

/-- What code is given and what it gives, at ground types. -/
structure Port where
  parameters : List GroundTy
  result : GroundTy

/-- **The port of an extractor** at the types of a claim, a proof and a witness: it is given a
tag, the claim and the proof, and gives a witness. The face of an extractor is stated at it
(`Model.extractorFace`), and the code part of a goal's extractor is checked at it
(`Port.takes`). -/
abbrev extractorPort (claim proof witness : GroundTy) : Port :=
  ⟨[.bytes, claim, proof], witness⟩

/-- **Code that a generic part calls** at naturals: it is checked code, it takes as many
naturals, and it performs no operation, so that the call of it as a code part answers it
(`Model.call`). The code part of an extractor and of a reduction alike. -/
def callable (v : Vocabulary) (naturals : List Nat) (code : Resolved) : Bool :=
  code.checked v false && naturals.length == code.signature.naturals &&
    code.signature.interface.keys.isEmpty

/-- Code takes a port at naturals: a generic part calls it (`callable`), and its parameters and
its result at the naturals are the port's. -/
def Port.takes (v : Vocabulary) (port : Port) (naturals : List Nat) (code : Resolved) : Bool :=
  callable v naturals code &&
    GroundTy.sameAll (parametersAt code naturals) port.parameters &&
    (code.signature.result.eval naturals [] []).same port.result

/-- What a player of a game of the model is given and asks and what it gives, at the types of a
claim and a proof: it is given nothing and gives a tag, a claim and a proof; its queries are
counted by the model's classes. -/
def Model.proverFace (model : Model vocabulary) (claim proof : GroundTy) : Face :=
  ⟨_, restrict model.interpretation (within model.asked), Unit,
    ElAll model.interpretation.carrier [.bytes, claim, proof], model.classes⟩

/-- What an extractor is given and asks and what it gives, at the port of an extractor
(`extractorPort`): the tag, the claim and the proof as the player gave them; it asks what a
player asks, in the world as the verifier left it; it gives a witness of the witness type or
none. -/
def Model.extractorFace (model : Model vocabulary) (claim proof witness : GroundTy) : Face :=
  ⟨_, restrict model.interpretation (within model.asked),
    ElAll model.interpretation.carrier (extractorPort claim proof witness).parameters,
    Option (El model.interpretation.carrier (extractorPort claim proof witness).result),
    model.classes⟩

/-- The face of an extractor over universal values, which a generic part of the registry
builds around a code part: it is given universal values, asks what a player asks and gives a
universal value or none. Only the reading of an extractor at the types of a game
(`Model.readExtractor`) sees it. -/
def Model.universalFace (model : Model vocabulary) : Face :=
  Face.extracting (restrict model.interpretation (within model.asked))
    (Val model.interpretation.carrier) model.classes

/-- An extractor over universal values read at the types of a game: it is given the universal
forms of the tag, the claim and the proof, and what it gives is read at the witness type. A
value that does not read at the witness type is no witness, as a missing one is. -/
def Model.readExtractor (model : Model vocabulary) (claim proof witness : GroundTy)
    (extract : model.universalFace.Player) : (model.extractorFace claim proof witness).Player :=
  fun given => (fun found => found.bind
      (decode model.interpretation.carrier (extractorPort claim proof witness).result)) <$>
    extract (encodeAll model.interpretation.carrier (extractorPort claim proof witness).parameters
      given)

/-- The extractor that a generic part marked as applying at every extractor's face builds from
a player, at a budget and at the types of a claim, a proof and a witness: the part from the face
of a prover to the face of an extractor over universal values, around the code part, read at the
types of the game (`Model.readExtractor`). -/
noncomputable def Model.extractor (model : Model vocabulary) (naturals : List Nat)
    (claim proof witness : GroundTy) (code : Resolved) (part : GenericPart)
    (marked : part.extracts = true) (budget : Budget) :
    (model.proverFace claim proof).Player → (model.extractorFace claim proof witness).Player :=
  fun player => model.readExtractor claim proof witness
    (((part.generic (Value := Val model.interpretation.carrier) (model.proverFace claim proof)
        model.universalFace).get (part.extracts_applies marked _ _ _)).build
      (model.call code naturals model.universalFace.oracles) budget player)

open Classical in
/-- The referee of the game of straight-line knowledge at an extractor: on a tag, a claim and a
proof, the verifier runs, and then the extractor, on them as the player gave them, in the world
as the verifier left it. The player has won where the verifier accepts and the extractor gives
no witness in the relation with the claim; a missing witness is none. -/
noncomputable def Model.knowledgeReferee (model : Model vocabulary) (verify relation : Resolved)
    (naturals : List Nat) (claim proof witness : GroundTy)
    (extract : (model.extractorFace claim proof witness).Player)
    (submitted : ElAll model.interpretation.carrier [.bytes, claim, proof]) :
    StateT model.world.State ProbComp Bool := do
  let outcome ← model.runs verify naturals (encodeAll model.interpretation.carrier _ submitted)
  let found ← simulateQ (model.world.narrow model.asked_provided).handler (extract submitted)
  pure (accepts outcome && !found.any fun witnessed =>
    decide (inRelation model.interpretation relation naturals claim witness submitted.2.1
      witnessed))

/-- The game of straight-line knowledge, at the types of a claim, a proof and a witness and at
an extractor built from the player: the player gives a tag, a claim and a proof; it has won
where the verifier accepts and the extractor built from it, run in the world as the verifier
left it on the tag, the claim and the proof, gives no witness in the relation with the claim.
At each player it is the search game of the model whose referee runs the extractor built from
that player (`Model.knowledgeReferee`). -/
noncomputable def Model.knows (model : Model vocabulary) (verify relation : Resolved)
    (naturals : List Nat) (claim proof witness : GroundTy)
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player) : Game where
  Index := _
  oracles := restrict model.interpretation (within model.asked)
  Input := Unit
  Output := ElAll model.interpretation.carrier [.bytes, claim, proof]
  classes := model.classes
  advantage := fun player =>
    (model.search (model.knowledgeReferee verify relation naturals claim proof witness
      (extract player))).advantage player

end

end Demonstrandum
