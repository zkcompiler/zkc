module

public import Demonstrandum.Statement.Model
public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Generic
public import Demonstrandum.Semantics.Spec.Eval

/-!
# The games of the properties

The game of a property is a template written once over the generated programs of a checked
scheme (`Demonstrandum.CheckedScheme`): the verifier, the prover, the keys of a setup stage
and the scheme's relation. Its referee runs the meaning of a generated program, by the
interpreter, under the model's world, on what the player gives. So a claim is about the
verifier that the description's projection and the deployment give and about no other, and
what ties that verifier to a protocol is a theorem about its run and no part of the claim.

A player is a process over operations of the vocabulary: it asks the operations of the
model's ideal implementations, and draws by the operation `sample`. It says nothing on the
wire, draws no coin of a verifier and sends no oracle message: those are the honest code's,
and the model's world answers them where a program performs them. The counted classes are
the ideal services, each by its charge key. A sample is counted by none.

The verifier takes a tag, as bytes, the context, the claim and a proof; the prover takes a
tag, the context, the claim and a witness and gives a proof; the relation takes the claim and
a witness. The context is the public output of the setup stage, where the scheme has one:
the setup's program runs honestly before the player chooses anything, the player is given its
public output, and the verifier and the prover are given it as their context (the line's
deployment absorbs it as a frame of the line's context). The player gives the tag with the
claim: a claim holds at every tag, since a tag is what a line absorbs and no part of what is
proved. A game exists where the generated programs and the relation have these parameters at
the scheme's naturals (`CheckedScheme.inputs`, `CheckedScheme.proverInputs`).

The verdict of a verifier is how its run ends, and nothing else: the claim's stage has the
empty tuple as its output, so the verifier accepts exactly where its run returns a value, and
it rejects by the exit `reject`. A relation holds where its meaning is the value true with no
operation: it computes, asks nothing and has no exit.

How an end with no verdict is read is part of each game. In the soundness game the player has
won where the verifier accepts and no witness is in the relation with the claim: a stop or a
fault of the verifier is no acceptance and counts for no one. In the completeness game the
player gives a claim and a witness and has won where they are in the relation and the prover
and then the verifier do not end with an acceptance: a stop or a fault of either is a failure
of the honest code. A verifier is total at a model (`Model.total`) where none of its runs
ends in a stop or a fault; at a total verifier the soundness game has the advantage, player
by player, of the game in which the verifier does not reject a false claim
(`Model.unrejected`).

The templates (`property`):

- soundness (`Model.sound`, and `Model.soundAfter` after a setup);
- completeness offline (`Model.complete`, and `Model.completeAfter` after a setup);
- straight-line knowledge (`Model.knows`): the extractor is the goal's constructed algorithm,
  built by the theory's registry of generic parts (`genericParts`) from the adversary around
  the code part; the player has won where the verifier accepts and the extractor, run after
  the verifier in the world as the verifier left it, gives no witness in the relation.

SKELETON: owed are completeness with a channel (the honest prover and the hearer run
together, the hearer's coins the channel's): its game needs the joint run of two processes,
which is a law of the meaning and no part of what a statement reads; unforgeability, whose
signing oracle is the generated prover at the setup's secret results, which no generated
program is given; zero knowledge, whose simulator programs the random oracle, an operation
that the model's port does not have.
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

/-- The run of an entry of a scheme under the model's world, from a state of the world. An
operation that the model's world does not answer is a fault. -/
noncomputable def Model.runs (model : Model vocabulary) (entry : Resolved) (naturals : List Nat)
    (values : List (Val model.interpretation.carrier)) :
    StateT model.world.State ProbComp (Except Ending (Val model.interpretation.carrier)) :=
  Execution.run model.services (meaning model.interpretation entry naturals values)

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
        relates model.interpretation relation naturals
          [encode model.interpretation.carrier claim given.2.1,
            encode model.interpretation.carrier witness witnessed]))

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

/-- The verdict of the honest run at a tag, a claim and a witness as values: whether `prove`
of them gives a proof that `verify` accepts. A stop or a fault of either is no acceptance. -/
noncomputable def Model.honest (model : Model vocabulary) (verify prove : Resolved)
    (naturals : List Nat) (tag stated known : Val model.interpretation.carrier) :
    StateT model.world.State ProbComp Bool := do
  match ← model.runs prove naturals [tag, stated, known] with
  | .ok made => accepts <$> model.runs verify naturals [tag, stated, made]
  | .error _ => pure false

open Classical in
/-- The game of completeness of a prover, a verifier and a relation at the types of a claim
and a witness. A player gives a tag, a claim and a witness. It has won where the witness is
in the relation with the claim and the honest run of them is no acceptance. -/
noncomputable def Model.complete (model : Model vocabulary) (verify prove relation : Resolved)
    (naturals : List Nat) (claim witness : GroundTy) : Game :=
  model.search fun (given : ElAll model.interpretation.carrier [.bytes, claim, witness]) => do
    let tag := encode model.interpretation.carrier .bytes given.1
    let stated := encode model.interpretation.carrier claim given.2.1
    let known := encode model.interpretation.carrier witness given.2.2.1
    let accepted ← model.honest verify prove naturals tag stated known
    pure (decide (relates model.interpretation relation naturals [stated, known]) && !accepted)

/-! ## A setup run honestly -/

/-- The honest run of the keys of a setup stage, before the player chooses anything: at the
scheme's naturals and the addresses of the stage's roles, on the empty tuple as the claim and
as every role's witness. It gives the public output and the results of the roles, or none where
the run does not end with a value of that form. -/
noncomputable def Model.setup (model : Model vocabulary) (keys : Resolved) (naturals : List Nat)
    (roles : Nat) :
    StateT model.world.State ProbComp (Option (Val model.interpretation.carrier ×
      Val model.interpretation.carrier)) := do
  match ← model.runs keys (naturals ++ List.range roles)
      (.tuple [] :: List.replicate roles (.tuple [])) with
  | .ok (.tuple [_, output, results]) => pure (some (output, results))
  | _ => pure none

/-- A game of a model after a setup: the setup runs in the model's world, its public output is
the player's input and the referee's, and the referee reads what the player gives in the
model's world as the player left it. -/
noncomputable def Model.searchAfter (model : Model vocabulary) {Output : Type}
    (setup : StateT model.world.State ProbComp (Option (Val model.interpretation.carrier ×
      Val model.interpretation.carrier)))
    (referee : Option (Val model.interpretation.carrier) → Output →
      StateT model.world.State ProbComp Bool) : Game :=
  Game.search (restrict model.interpretation (within model.asked))
    (model.world.narrow model.asked_provided).handler model.world.initial
    ((fun made => (made.map Prod.fst, made.map Prod.fst)) <$> setup) referee 0 model.classes

open Classical in
/-- The game of soundness after a setup: the keys run honestly and the player is given their
public output; it gives a tag, a claim and a proof, and has won where the verifier, given the
public output as its context, accepts and no witness is in the relation with the claim. A
setup that does not end with a value is won by no one. -/
noncomputable def Model.soundAfter (model : Model vocabulary) (keys verify relation : Resolved)
    (naturals : List Nat) (roles : Nat) (claim proof witness : GroundTy) : Game :=
  model.searchAfter (model.setup keys naturals roles)
    fun made (given : ElAll model.interpretation.carrier [.bytes, claim, proof]) =>
      match made with
      | none => pure false
      | some output => do
        let values := encodeAll model.interpretation.carrier _ given
        let outcome ← model.runs verify naturals (values.take 1 ++ output :: values.drop 1)
        pure (accepts outcome &&
          decide (¬ ∃ witnessed : El model.interpretation.carrier witness,
            relates model.interpretation relation naturals
              [encode model.interpretation.carrier claim given.2.1,
                encode model.interpretation.carrier witness witnessed]))

open Classical in
/-- The game of completeness after a setup: the keys run honestly and the player is given their
public output; it gives a tag, a claim and a witness, and has won where they are in the
relation and the honest run, given the public output as its context, is no acceptance. -/
noncomputable def Model.completeAfter (model : Model vocabulary)
    (keys verify prove relation : Resolved) (naturals : List Nat) (roles : Nat)
    (claim witness : GroundTy) : Game :=
  model.searchAfter (model.setup keys naturals roles)
    fun made (given : ElAll model.interpretation.carrier [.bytes, claim, witness]) =>
      match made with
      | none => pure false
      | some output => do
        let tag := encode model.interpretation.carrier .bytes given.1
        let stated := encode model.interpretation.carrier claim given.2.1
        let known := encode model.interpretation.carrier witness given.2.2.1
        let accepted ← match ← model.runs prove naturals [tag, output, stated, known] with
          | .ok made => accepts <$> model.runs verify naturals [tag, output, stated, made]
          | .error _ => pure false
        pure (decide (relates model.interpretation relation naturals [stated, known]) &&
          !accepted)

/-! ## Straight-line knowledge -/

/-- The value of code that performs no operation, as a call of a generic part: none where the
code performs an operation or ends without a value. -/
noncomputable def Model.call (model : Model vocabulary) (code : Resolved) (naturals : List Nat)
    {Index : Type} (oracles : OracleSpec.{0, 0} Index) :
    QueryImpl (Call (Val model.interpretation.carrier)) (OracleComp oracles) :=
  ⟨fun values => (simulateQ
    (⟨fun _ => failure⟩ : QueryImpl (signature model.interpretation) (OptionT (OracleComp oracles)))
    (meaning model.interpretation code naturals values)).run⟩

/-- What a player of a game of the model is given and asks and what it gives, at the types of a
claim and a proof: it is given nothing and gives a tag, a claim and a proof. -/
def Model.proverFace (model : Model vocabulary) (claim proof : GroundTy) : Face :=
  ⟨_, restrict model.interpretation (within model.asked), Unit,
    ElAll model.interpretation.carrier [.bytes, claim, proof]⟩

/-- What an extractor is given and asks and what it gives: the values of the tag, the claim
and the proof; it asks what a player asks, in the world as the verifier left it; it gives a
witness or none. -/
def Model.extractorFace (model : Model vocabulary) : Face :=
  ⟨_, restrict model.interpretation (within model.asked), List (Val model.interpretation.carrier),
    Option (Val model.interpretation.carrier)⟩

open Classical in
/-- The game of straight-line knowledge, at an extractor built from the player: the player
gives a tag, a claim and a proof; it has won where the verifier accepts and the extractor, run
in the world as the verifier left it on the values of the tag, the claim and the proof, gives
no witness in the relation with the claim. -/
noncomputable def Model.knows (model : Model vocabulary) (verify relation : Resolved)
    (naturals : List Nat) (claim proof : GroundTy)
    (extract : (model.proverFace claim proof).Player → model.extractorFace.Player) : Game where
  Index := _
  oracles := restrict model.interpretation (within model.asked)
  Input := Unit
  Output := ElAll model.interpretation.carrier [.bytes, claim, proof]
  classes := model.classes
  advantage := fun player =>
    Pr{let won ← (do
        let world := (model.world.narrow model.asked_provided).handler
        let given ← simulateQ world (player ())
        let values := encodeAll model.interpretation.carrier _ given
        let outcome ← model.runs verify naturals values
        let found ← simulateQ world (extract player values)
        pure (accepts outcome && !(match found with
          | some witnessed => decide (relates model.interpretation relation naturals
              [encode model.interpretation.carrier claim given.2.1, witnessed])
          | none => false)) :
        StateT model.world.State ProbComp Bool).run' model.world.initial}[won = true]

/-! ## The calling convention of a checked scheme -/

/-- The types of the games' values at a checked scheme. -/
structure GameInputs where
  claim : GroundTy
  proof : GroundTy
  witness : GroundTy
  deriving DecidableEq

namespace CheckedScheme

variable (v : Vocabulary) (scheme : CheckedScheme)

/-- The types of the context at the scheme's naturals. -/
def contextAt : List GroundTy :=
  scheme.context.map (Ty.eval scheme.naturals [] [])

/-- The calling convention of the games at a checked scheme, read off its generated verifier
and its relation: the verifier takes a tag, the context, a claim and a proof, and returns the
empty tuple; the relation takes the claim and a witness and gives a Boolean. The claim, the
proof and the witness are data; the claim and the proof have a value. -/
def inputs : Option GameInputs := do
  let verify ← scheme.verifier v
  let .bytes :: given := parametersAt verify scheme.naturals | none
  let [claim, proof] := given.drop scheme.contextAt.length | none
  let [related, witness] := parametersAt scheme.relation scheme.naturals | none
  if GroundTy.sameAll (given.take scheme.contextAt.length) scheme.contextAt &&
      (verify.signature.result.eval scheme.naturals [] []).same (.tuple []) &&
      claim.same related && GroundTy.isDataAll [claim, proof, witness] &&
      claim.hasValue && proof.hasValue &&
      (scheme.relation.signature.result.eval scheme.naturals [] []).same .bool then
    some ⟨claim, proof, witness⟩
  else none

/-- The calling convention of the prover: it takes a tag, the context, the claim and a witness
of the games' types, and gives a proof of the type that the verifier takes; the witness has a
value. -/
def proverInputs : Option GameInputs := do
  let inputs ← scheme.inputs v
  let prove ← scheme.prover v
  let .bytes :: given := parametersAt prove scheme.naturals | none
  let [claim, witness] := given.drop scheme.contextAt.length | none
  if GroundTy.sameAll (given.take scheme.contextAt.length) scheme.contextAt &&
      inputs.claim.same claim && inputs.witness.same witness && inputs.witness.hasValue &&
      inputs.proof.same (prove.signature.result.eval scheme.naturals [] []) then
    some inputs
  else none

/-- The number of roles of the setup stage, whose addresses the keys are given. -/
def setupRoles : Nat :=
  (scheme.setupStage.map (·.source.signature.roles.length)).getD 0

end CheckedScheme

/-! ## The templates -/

/-- A template of the game of a property: at a model, a checked scheme, the goal's constructed
algorithm and a budget of the player, the game; none where the scheme does not give what the
property takes. -/
abbrev Template (vocabulary : Vocabulary) :=
  Model vocabulary → CheckedScheme → Option (Constructed Resolved) → Budget → Option Game

/-- The template of soundness: the generated verifier and the relation, after the setup where
the scheme has one. -/
noncomputable def soundness : Template vocabulary := fun model scheme _ _ =>
  match scheme.inputs vocabulary, scheme.verifier vocabulary, scheme.setupStage,
      scheme.keys vocabulary with
  | some inputs, some verify, none, _ =>
    some (model.sound verify scheme.relation scheme.naturals inputs.claim inputs.proof
      inputs.witness)
  | some inputs, some verify, some _, some keys =>
    some (model.soundAfter keys verify scheme.relation scheme.naturals scheme.setupRoles
      inputs.claim inputs.proof inputs.witness)
  | _, _, _, _ => none

/-- The template of completeness offline: the generated prover and verifier and the relation,
after the setup where the scheme has one. -/
noncomputable def completeness : Template vocabulary := fun model scheme _ _ =>
  match scheme.proverInputs vocabulary, scheme.verifier vocabulary, scheme.prover vocabulary,
      scheme.setupStage, scheme.keys vocabulary with
  | some inputs, some verify, some prove, none, _ =>
    some (model.complete verify prove scheme.relation scheme.naturals inputs.claim
      inputs.witness)
  | some inputs, some verify, some prove, some _, some keys =>
    some (model.completeAfter keys verify prove scheme.relation scheme.naturals
      scheme.setupRoles inputs.claim inputs.witness)
  | _, _, _, _, _ => none

/-- The extractor that a constructed algorithm builds from a player, at a budget: the generic
part of the theory's registry at the key, from the face of a prover to the face of an
extractor, around the code part; none where the registry has no such part. -/
noncomputable def Model.extractor (model : Model vocabulary) (naturals : List Nat)
    (claim proof : GroundTy) (constructed : Constructed Resolved) (budget : Budget) :
    Option ((model.proverFace claim proof).Player → model.extractorFace.Player) :=
  match genericParts constructed.generic with
  | some part =>
    (part.generic (Value := Val model.interpretation.carrier)
      (model.proverFace claim proof) model.extractorFace).map fun generic =>
        generic.build (model.call constructed.code naturals model.extractorFace.oracles) budget
  | none => none

/-- The template of straight-line knowledge: the generated verifier, the relation, and the
extractor that the goal's constructed algorithm builds. A scheme with a setup has none. -/
noncomputable def knowledge : Template vocabulary := fun model scheme constructed budget =>
  match scheme.inputs vocabulary, scheme.verifier vocabulary, scheme.setupStage, constructed with
  | some inputs, some verify, none, some algorithm =>
    (model.extractor scheme.naturals inputs.claim inputs.proof algorithm budget).map fun extract =>
      model.knows verify scheme.relation scheme.naturals inputs.claim inputs.proof extract
  | _, _, _, _ => none

/-- The templates of the theory, by key: completeness, soundness and knowledge. A key that the
theory has no template for gives none, so a goal that names it claims what is false. -/
noncomputable def property (key : Key) : Option (Template vocabulary) :=
  if key = Property.completeness then some completeness
  else if key = Property.soundness then some soundness
  else if key = Property.knowledge then some knowledge
  else none

/-- The keys of the properties that the theory has a template for. -/
def templated : List Key := [Property.completeness, Property.soundness, Property.knowledge]

end

end Demonstrandum
