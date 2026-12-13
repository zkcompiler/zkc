module

public import Demonstrandum.Statement.Model
public import Demonstrandum.Semantics.Spec.Eval
public import Quod.Datum.Scheme

/-!
# The games of the properties

The game of a property is over the code that the scheme holds. Its referee runs the meaning
of an entry of the scheme, by the interpreter, under the model's world, on what the player
gives. So a claim is about the verifier that is printed and about no other, and what ties
that verifier to a protocol is a theorem about its run and no part of the claim.

A player is a process over operations of the vocabulary: it asks the operations of the
model's ideal implementations, and draws by the operation `sample`. It says nothing on the
wire, draws no coin of a verifier and sends no oracle message: those are the honest code's,
and the model's world answers them where an entry performs them. The counted classes are the
ideal services, each by its charge key. A sample is counted by none.

Both entries take the tag, as bytes, and the claim. `verify` takes a proof after them, and
`prove` takes a witness and gives a proof. The relation of a goal takes the claim and a
witness. The player gives the tag with the claim: a claim holds at every tag, since a tag is
what a line absorbs and no part of what is proved. A game exists where the entries and the
relation have these parameters at the scheme's naturals, the claim of each is of one type,
and the claim, the proof and the witness are data. The player must be
able to submit a value. Both games require a proof type with a value.
Completeness also requires a witness type with a value.

A relation holds where its meaning is the value true with no operation: it computes, asks
nothing and has no exit. A relation that is anything else holds of nothing.

How an end with no verdict is read is part of each game. In the soundness game the player
has won where `verify` does not reject and no witness is in the relation with the claim: a
stop or a fault of `verify` counts for the player. In the completeness game the player gives
a claim and a witness and has won where they are in the relation and `prove` and then
`verify` do not end with an acceptance: a stop or a fault of either is a failure of the
honest code.

The two games have names apart from a scheme (`Model.sound`, `Model.complete`, with the
honest run `Model.honest`): `soundness` and `completeness` only match the parameters of a
scheme's entries and give them. A proof about a scheme states its game by the name.

SKELETON: soundness and completeness are real. Owed: knowledge soundness and the two forms
of zero knowledge, whose extractor and simulator are the theory's general constructions
around a code part and read the deployment of the scheme (the programs of its description,
its line, its commitment packages), which the entries do not show the theory yet;
unforgeability, whose game has a signer to be asked and keys from a setup, for which a
scheme has no entry of its own beside `keys`; a setup: no game here draws keys, so a scheme
with `keys` has no claim in these games that its keys are part of; a claim that holds the
handle of an oracle message.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- The game of a property: at a scheme and a goal of it; none where the goal does not give
what the property takes. -/
abbrev PropertyGame := Scheme Resolved → Goal Resolved → Option Game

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
/-- The game of soundness of a verifier and a relation at the types of a claim, a proof and
a witness. A player gives a tag, a claim and a proof. It has won where `verify` of them does
not end with a rejection and no witness is in the relation with the claim. -/
noncomputable def Model.sound (model : Model vocabulary) (verify relation : Resolved)
    (naturals : List Nat) (claim proof witness : GroundTy) : Game :=
  model.search fun (given : ElAll model.interpretation.carrier [.bytes, claim, proof]) => do
    let outcome ← model.runs verify naturals (encodeAll model.interpretation.carrier _ given)
    pure (notRejected outcome &&
      decide (¬ ∃ witnessed : El model.interpretation.carrier witness,
        relates model.interpretation relation naturals
          [encode model.interpretation.carrier claim given.2.1,
            encode model.interpretation.carrier witness witnessed]))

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

/-- The common calling convention of the two games without setup. -/
structure GameInputs where
  claim : GroundTy
  proof : GroundTy
  witness : GroundTy

/-- The player may submit a tag, claim and proof. Exclude an empty
submission type. The relation must return a Boolean on this kind of claim.
A witness may be impossible for a false claim. -/
def soundnessInputs (scheme : Scheme Resolved) (goal : Goal Resolved) : Option GameInputs :=
  match parametersAt scheme.verify scheme.naturals,
      parametersAt goal.relation scheme.naturals with
  | [.bytes, claim, proof], [related, witness] =>
    if claim.same related && GroundTy.isDataAll [claim, proof, witness] &&
        claim.hasValue && proof.hasValue &&
        (goal.relation.signature.result.eval scheme.naturals [] []).same .bool then
      some ⟨claim, proof, witness⟩
    else none
  | _, _ => none

/-- For completeness the player submits a witness. The proof returned
by the prover must be of the type taken by the verifier. -/
def completenessInputs (scheme : Scheme Resolved) (goal : Goal Resolved) : Option GameInputs := do
  let inputs ← soundnessInputs scheme goal
  let [.bytes, claim, witness] := parametersAt scheme.prove scheme.naturals | none
  if inputs.claim.same claim && inputs.witness.same witness && inputs.witness.hasValue &&
      inputs.proof.same (scheme.prove.signature.result.eval scheme.naturals [] []) then
    some inputs
  else none

/-- Soundness uses only the verifier and the relation. -/
noncomputable def soundness (model : Model vocabulary) : PropertyGame := fun scheme goal =>
  (soundnessInputs scheme goal).map fun inputs =>
    model.sound scheme.verify goal.relation scheme.naturals inputs.claim inputs.proof inputs.witness

/-- Completeness runs both entries, with the witness of the relation. -/
noncomputable def completeness (model : Model vocabulary) : PropertyGame := fun scheme goal =>
  (completenessInputs scheme goal).map fun inputs =>
    model.complete scheme.verify scheme.prove goal.relation scheme.naturals inputs.claim inputs.witness

/-- The games of the properties of the theory, by key: completeness and soundness. A key
that the theory has no game for gives none, so a goal that names it claims what is false. -/
noncomputable def property (model : Model vocabulary) (key : Key) : Option PropertyGame :=
  if key = Property.completeness then some (completeness model)
  else if key = Property.soundness then some (soundness model)
  else none

end

end Demonstrandum
