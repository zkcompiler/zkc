module

public import Demonstrandum.Statement.Games

/-!
# The templates of the properties

A template of the game of a property is two parts (`Template`). Its preparation reads, from
the registry of deployments, the scheme and the goal's constructed algorithm, the pieces that
its game takes: the generated code, the types of the calling convention (`CheckedScheme.inputs`,
`CheckedScheme.proverInputs`, `CheckedScheme.channelInputs`), the setup with the types of its
result (`CheckedScheme.setupAt`), the stage's sides, the generic part of an extractor; or none,
where the scheme or the goal does not give them. Its game is a total function of the pieces,
the model and the budget (`Demonstrandum.Statement.Games`). So whether a property applies at a
scheme is decided once, by the preparation, and the coverage of a goal reads that decision
(`Demonstrandum.Model.covers`). A property that takes no constructed algorithm refuses a goal
that gives one, and the game of knowledge refuses a goal whose generic part is not marked as
applying at every extractor's face (`GenericPart.extracts`) or whose code part does not take
the port of an extractor (`extractorPort`, `Port.takes`).

No program of a scheme reads its goals: neither the verifier and the prover
(`CheckedScheme.goals_unread`) nor the keys (`CheckedScheme.goals_unread_keys`). So where a number
stands in the goals alone, as the size of a field in a bound, the programs are decided at one value
of it.

A prepared game is played: what its player gives has a value at every model and budget
(`Template.inhabited`), so a player within every budget exists, and a bound of a covered goal
is not one that holds because no player does.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-! ## The calling convention of a checked scheme -/

/-- The types of the games' values at a checked scheme. -/
structure GameInputs where
  claim : GroundTy
  proof : GroundTy
  witness : GroundTy
  deriving DecidableEq

/-- What the games run at a checked scheme: the generated verifier, the relation, the scheme's
naturals and the types of the calling convention. -/
structure Convention where
  verify : Resolved
  relation : Resolved
  naturals : List Nat
  types : GameInputs

/-- Code that a game runs in the model's world: whether it is a statement's (the relation), the
naturals it runs at, and the code. -/
structure CodeAt where
  statement : Bool
  naturals : List Nat
  code : Resolved

/-- The code of the calling convention that a game runs: the verifier and the relation. -/
def Convention.code (convention : Convention) : List CodeAt :=
  [⟨false, convention.naturals, convention.verify⟩,
    ⟨true, convention.naturals, convention.relation⟩]

/-- The code that a setup runs: the keys, at the naturals and the addresses of the roles. -/
def SetupAt.code (setup : SetupAt) (naturals : List Nat) : CodeAt :=
  ⟨false, naturals ++ List.range setup.roles, setup.keys⟩

namespace CheckedScheme

variable (v : Vocabulary) (scheme : CheckedScheme)

/-- The claim that the claim's stage and the relation read, of the statement that a player
gives: the statement, and after a setup the pair of the setup's public output and the
statement. -/
def claimAt (statement : GroundTy) : GroundTy :=
  if scheme.contextAt.isEmpty then statement else .tuple (scheme.contextAt ++ [statement])

/-- The calling convention of the games at a checked scheme, read off its generated verifier
and its relation: the verifier takes a tag, the context, a claim and a proof, and returns the
empty tuple; the relation takes the claim, with the context before it where there is one, and
a witness, and gives a Boolean. The claim, the proof and the witness are data; the claim and
the proof have a value. -/
def inputs (deployments : Deployments) : Option GameInputs := do
  let verify ← scheme.verifier v deployments
  let .bytes :: given := parametersAt verify scheme.naturals | none
  let [claim, proof] := given.drop scheme.contextAt.length | none
  let [related, witness] := parametersAt scheme.relation scheme.naturals | none
  if GroundTy.sameAll (given.take scheme.contextAt.length) scheme.contextAt &&
      (verify.signature.result.eval scheme.naturals [] []).same (.tuple []) &&
      (scheme.claimAt claim).same related && GroundTy.isDataAll [claim, proof, witness] &&
      claim.hasValue && proof.hasValue &&
      (scheme.relation.signature.result.eval scheme.naturals [] []).same .bool then
    some ⟨claim, proof, witness⟩
  else none

/-- The calling convention of the prover: it takes a tag, the context, the claim and a witness
of the games' types, and gives a proof of the type that the verifier takes; the witness has a
value. -/
def proverInputs (deployments : Deployments) : Option GameInputs := do
  let inputs ← scheme.inputs v deployments
  let prove ← scheme.prover v deployments
  let .bytes :: given := parametersAt prove scheme.naturals | none
  let [claim, witness] := given.drop scheme.contextAt.length | none
  if GroundTy.sameAll (given.take scheme.contextAt.length) scheme.contextAt &&
      inputs.claim.same claim && inputs.witness.same witness && inputs.witness.hasValue &&
      inputs.proof.same (prove.signature.result.eval scheme.naturals [] []) then
    some inputs
  else none

/-- **The verifier and the prover of a scheme do not read its goals**: whichever goals are put in
the place of a scheme's, it has the verifier, the prover, the admission and the calling convention
of the prover that it has, at every vocabulary and every registry of deployments. -/
theorem goals_unread (goals : List (Goal Resolved)) (deployments : Deployments) :
    { scheme with goals }.verifier v deployments = scheme.verifier v deployments ∧
      { scheme with goals }.prover v deployments = scheme.prover v deployments ∧
      { scheme with goals }.admitted v deployments = scheme.admitted v deployments ∧
      { scheme with goals }.proverInputs v deployments = scheme.proverInputs v deployments :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The convention of the games at the scheme: the generated verifier, the relation, the
scheme's naturals and the types of the calling convention (`inputs`). -/
def convention (deployments : Deployments) : Option Convention := do
  let types ← scheme.inputs v deployments
  let verify ← scheme.verifier v deployments
  pure ⟨verify, scheme.relation, scheme.naturals, types⟩

/-- The setup that the games run, at a scheme with a setup stage whose keys are of the shape
that the games run (`keysShape`): its generated keys, the number of the stage's roles, and the
types of the keys' result, a transcript, a public output of the type of the context, and a
tuple of the roles' results. -/
def setupAt : Option SetupAt :=
  (scheme.keysShape v).map fun (keys, transcript, output, results) =>
    ⟨keys, scheme.setupRoles, transcript, output, results⟩

/-- What the games run before the player: nothing where the scheme has no setup stage (the
inner none), and the setup (`setupAt`) where it has one. A scheme with a setup stage whose keys
the games cannot run has no game: the outer none. -/
def staging : Option (Option SetupAt) :=
  match scheme.setupStage with
  | none => some none
  | some _ => (scheme.setupAt v).map some

/-- **An admitted scheme has what its games run before the player**: nothing where it has no
setup stage, and the setup of its keys where it has one. Admission reads the shape of the keys
that the setup is built from. -/
theorem staging_of_admitted {deployments : Deployments}
    (admits : scheme.admitted v deployments = true) : (scheme.staging v).isSome = true := by
  simp only [admitted, Bool.and_eq_true] at admits
  have shaped := admits.1.1.1.2
  unfold setupShaped at shaped
  unfold staging
  split
  · rfl
  · next staged =>
    rw [staged] at shaped
    simpa [setupAt] using shaped

/-- The calling convention over a channel, at a scheme with no setup, read off its generated
verifier and prover and its relation: the verifier takes a tag and a claim, takes no proof
(what it decides on, it hears), and returns the empty tuple; the prover takes a tag, the claim
and a witness; the relation takes the claim and the witness and gives a Boolean. The claim and
the witness are data and have a value. It gives the types of the claim and the witness. -/
def channelInputs (deployments : Deployments) : Option (GroundTy × GroundTy) := do
  let verify ← scheme.verifier v deployments
  let prove ← scheme.prover v deployments
  let [.bytes, claim] := parametersAt verify scheme.naturals | none
  let [.bytes, stated, witness] := parametersAt prove scheme.naturals | none
  let [related, known] := parametersAt scheme.relation scheme.naturals | none
  if scheme.contextAt.isEmpty &&
      (verify.signature.result.eval scheme.naturals [] []).same (.tuple []) &&
      claim.same stated && claim.same related && witness.same known &&
      GroundTy.isDataAll [claim, witness] && claim.hasValue && witness.hasValue &&
      (scheme.relation.signature.result.eval scheme.naturals [] []).same .bool then
    some (claim, witness)
  else none

/-- The addresses of the two sides of the claim's stage over a channel: the roles of the public
verifier, and the speaking roles. -/
def sides : Option (List Nat × List Nat) :=
  scheme.claimStage.map fun stage =>
    (stage.source.signature.verifiers, speakers stage.source.signature)

/-- The key generation of a game with a signing oracle, at the type of the prover's witness: the
scheme's setup has one speaking role, the signer, whose result is of the witness's type. -/
def keysAt (witness : GroundTy) : Option KeysAt := do
  let stage ← scheme.setupStage
  let [signer] := speakers stage.source.signature | none
  let setup ← scheme.setupAt v
  let secret ← setup.results[signer]?
  if secret.same witness then
    some ⟨setup.keys, setup.roles, setup.transcript, setup.output, setup.results.take signer,
      secret, setup.results.drop (signer + 1)⟩
  else none

/-- **The keys of a scheme do not read its goals**: whichever goals are put in the place of a
scheme's, it has the generated keys that it has, and the key generation of a game with a signing
oracle, at every vocabulary and every type of the witness. -/
theorem goals_unread_keys (goals : List (Goal Resolved)) (witness : GroundTy) :
    { scheme with goals }.keys v = scheme.keys v ∧
      { scheme with goals }.keysAt v witness = scheme.keysAt v witness :=
  ⟨rfl, rfl⟩

/-! ### What the calling convention fixes -/

variable {v scheme} {deployments : Deployments}

/-- The claim and the proof of the calling convention have a value. -/
theorem inputs_valued {types : GameInputs} (found : scheme.inputs v deployments = some types) :
    types.claim.hasValue = true ∧ types.proof.hasValue = true := by
  unfold inputs at found
  obtain ⟨verify, -, found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try cases found
  split at found <;> try cases found
  split at found <;> try cases found
  split at found <;> cases found
  rename_i held
  simp only [Bool.and_eq_true] at held
  exact ⟨held.1.1.2, held.1.2⟩

/-- The witness of the calling convention of the prover has a value, and the convention is the
games'. -/
theorem proverInputs_valued {types : GameInputs}
    (found : scheme.proverInputs v deployments = some types) :
    scheme.inputs v deployments = some types ∧ types.witness.hasValue = true := by
  unfold proverInputs at found
  obtain ⟨inputs, given, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨prove, -, found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try cases found
  split at found <;> try cases found
  split at found <;> cases found
  rename_i held
  simp only [Bool.and_eq_true] at held
  exact ⟨given, held.1.2⟩

/-- The claim and the witness of the calling convention over a channel have a value. -/
theorem channelInputs_valued {claim witness : GroundTy}
    (found : scheme.channelInputs v deployments = some (claim, witness)) :
    claim.hasValue = true ∧ witness.hasValue = true := by
  unfold channelInputs at found
  obtain ⟨verify, -, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨prove, -, found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try cases found
  split at found <;> try cases found
  split at found <;> try cases found
  split at found <;> cases found
  rename_i held
  simp only [Bool.and_eq_true] at held
  exact ⟨held.1.1.2, held.1.2⟩

/-- The convention's claim and proof have a value. -/
theorem convention_valued {convention : Convention}
    (found : scheme.convention v deployments = some convention) :
    convention.types.claim.hasValue = true ∧ convention.types.proof.hasValue = true := by
  unfold CheckedScheme.convention at found
  obtain ⟨types, given, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨verify, -, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  exact inputs_valued given

end CheckedScheme

/-! ## The templates -/

/-- **A template of the game of a property**: a preparation, which reads from the registry of
deployments, the scheme and the goal's constructed algorithm the pieces that the game takes, or
none; the code that the game runs in the model's world, of its pieces; the game, a total
function of the pieces, the model and the budget of the player; and the classes of the game's
own queries, beside the model's, which an error may count. A prepared game is played: its
player gives a value of a type that has one, so a player within every budget exists. -/
structure Template (vocabulary : Vocabulary) where
  /-- What the game takes of a scheme. -/
  Pieces : Type 1
  /-- What the game takes, from the registry of deployments, the scheme and the goal's
  constructed algorithm; none where they do not give it. -/
  prepare : Deployments → CheckedScheme → Option (Constructed Resolved) → Option Pieces
  /-- The code that the game runs in the model's world. -/
  code : Pieces → List CodeAt
  /-- The game, at a model and a budget of the player. -/
  game : Pieces → Model vocabulary → Budget → Game
  /-- The classes of the game's own queries, beside the model's. -/
  ownClasses : List Key
  /-- The names of a game's classes are the names of the model's classes and then the game's
  own: what coverage reads the names from is what the game counts. -/
  named : ∀ (pieces : Pieces) model budget,
    (game pieces model budget).names = model.classes.map (·.1) ++ ownClasses
  /-- What a player of a prepared game gives has a value. -/
  inhabited : ∀ deployments scheme construction (pieces : Pieces),
    prepare deployments scheme construction = some pieces →
      ∀ model budget, Nonempty (game pieces model budget).Output

/-- The game of a template at a registry of deployments, a model, a checked scheme, the goal's
constructed algorithm and a budget of the player: the game of the prepared pieces; none where the
preparation gives none. -/
def Template.play (template : Template vocabulary) (deployments : Deployments)
    (model : Model vocabulary) (scheme : CheckedScheme)
    (construction : Option (Constructed Resolved)) (budget : Budget) : Option Game :=
  (template.prepare deployments scheme construction).map fun pieces =>
    template.game pieces model budget

/-- A tag, a claim and a proof of types that have a value can be given. -/
theorem nonempty_given (I : Interpretation vocabulary) {claim proof : GroundTy}
    (claimed : claim.hasValue = true) (proved : proof.hasValue = true) :
    Nonempty (ElAll I.carrier [.bytes, claim, proof]) :=
  let ⟨stated⟩ := nonempty_of_hasValue I claim claimed
  let ⟨made⟩ := nonempty_of_hasValue I proof proved
  ⟨(ByteArray.empty, stated, made, ())⟩

/-- What the game of soundness takes: the convention, and the setup where the scheme has one. -/
structure Sounding : Type 1 where
  convention : Convention
  setup : Option SetupAt

/-- The template of soundness: the generated verifier and the relation, after the setup where
the scheme has one. -/
noncomputable def soundness : Template vocabulary where
  Pieces := Sounding
  prepare := fun deployments scheme construction =>
    if construction.isSome then none else
      (scheme.convention vocabulary deployments).bind fun convention =>
        (scheme.staging vocabulary).map fun setup => (⟨convention, setup⟩ : Sounding)
  code := fun pieces =>
    pieces.convention.code ++ pieces.setup.toList.map (·.code pieces.convention.naturals)
  game := fun pieces model _ =>
    match pieces.setup with
    | none =>
      model.sound pieces.convention.verify pieces.convention.relation pieces.convention.naturals
        pieces.convention.types.claim pieces.convention.types.proof
        pieces.convention.types.witness
    | some setup =>
      model.soundAfter setup pieces.convention.verify pieces.convention.relation
        pieces.convention.naturals pieces.convention.types.claim pieces.convention.types.proof
        pieces.convention.types.witness
  ownClasses := []
  named := fun pieces model _ => by
    obtain ⟨convention, setup⟩ := pieces
    cases setup <;> exact (List.append_nil _).symm
  inhabited := fun deployments scheme construction pieces prepared model _ => by
    split at prepared
    · cases prepared
    · obtain ⟨convention, found, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨setup, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
      have valued := CheckedScheme.convention_valued found
      cases setup <;> exact nonempty_given model.interpretation valued.1 valued.2

/-- What the game of completeness offline takes: the convention, the generated prover, and the
setup where the scheme has one. -/
structure Proving where
  convention : Convention
  prove : Resolved
  setup : Option SetupAt

/-- What the game of completeness over a channel takes: the generated verifier and prover, the
relation, the scheme's naturals, the types of the claim and the witness, and the addresses of
the two sides. -/
structure OverChannel where
  verify : Resolved
  prove : Resolved
  relation : Resolved
  naturals : List Nat
  claim : GroundTy
  witness : GroundTy
  verifiers : List Nat
  speakers : List Nat

/-- What the game of completeness takes: the pieces of the run offline or over a channel. -/
inductive Completing : Type 1 where
  | offline (pieces : Proving)
  | overChannel (pieces : OverChannel)

/-- The template of completeness: the generated prover and verifier and the relation. The run is
the deployment's, read off its source of coins: over a channel, the two programs at the
addresses of the two sides of the claim's stage, at the calling convention over a channel
(`CheckedScheme.channelInputs`); otherwise offline, after the setup where the scheme has one. -/
noncomputable def completeness : Template vocabulary where
  Pieces := Completing
  prepare := fun deployments scheme construction =>
    if construction.isSome then none else
    match scheme.deployment.coins with
    | .channel =>
      (scheme.channelInputs vocabulary deployments).bind fun types =>
      (scheme.verifier vocabulary deployments).bind fun verify =>
      (scheme.prover vocabulary deployments).bind fun prove =>
      scheme.sides.map fun sides =>
        .overChannel ⟨verify, prove, scheme.relation, scheme.naturals, types.1, types.2, sides.1,
          sides.2⟩
    | _ =>
      (scheme.proverInputs vocabulary deployments).bind fun types =>
      (scheme.verifier vocabulary deployments).bind fun verify =>
      (scheme.prover vocabulary deployments).bind fun prove =>
      (scheme.staging vocabulary).map fun setup =>
        .offline ⟨⟨verify, scheme.relation, scheme.naturals, types⟩, prove, setup⟩
  code := fun
    | .offline pieces => pieces.convention.code ++
        ⟨false, pieces.convention.naturals, pieces.prove⟩ ::
          pieces.setup.toList.map (·.code pieces.convention.naturals)
    | .overChannel pieces => [⟨false, pieces.naturals, pieces.verify⟩,
        ⟨false, pieces.naturals, pieces.prove⟩, ⟨true, pieces.naturals, pieces.relation⟩]
  game := fun pieces model _ =>
    match pieces with
    | .offline pieces =>
      match pieces.setup with
      | none =>
        model.complete pieces.convention.verify pieces.prove pieces.convention.relation
          pieces.convention.naturals pieces.convention.types.claim
          pieces.convention.types.proof pieces.convention.types.witness
      | some setup =>
        model.completeAfter setup pieces.convention.verify pieces.prove
          pieces.convention.relation pieces.convention.naturals pieces.convention.types.claim
          pieces.convention.types.proof pieces.convention.types.witness
    | .overChannel pieces =>
      model.completeOverChannel pieces.verify pieces.prove pieces.relation pieces.naturals
        pieces.verifiers pieces.speakers pieces.claim pieces.witness
  ownClasses := []
  named := fun pieces model _ => by
    rcases pieces with ⟨convention, prove, setup⟩ | pieces
    · cases setup <;> exact (List.append_nil _).symm
    · exact (List.append_nil _).symm
  inhabited := fun deployments scheme construction pieces prepared model _ => by
    split at prepared
    · cases prepared
    · split at prepared
      · obtain ⟨types, found, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨verify, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨prove, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨sides, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
        have valued := CheckedScheme.channelInputs_valued found
        exact nonempty_given model.interpretation valued.1 valued.2
      · obtain ⟨types, found, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨verify, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨prove, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨setup, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
        have valued := CheckedScheme.proverInputs_valued found
        have given := CheckedScheme.inputs_valued valued.1
        cases setup <;> exact nonempty_given model.interpretation given.1 valued.2

/-- What the game of straight-line knowledge takes: the convention, the code part of the goal's
extractor, and the generic part of the registry that the goal names, marked as applying at every
extractor's face. -/
structure Extracting : Type 1 where
  convention : Convention
  code : Resolved
  part : GenericPart
  marked : part.extracts = true

/-- The template of straight-line knowledge: the generated verifier, the relation, and the
extractor that the goal's constructed algorithm builds, at the types of the calling convention.
The preparation takes the goal's generic part where the registry has it and marks it as
applying at every extractor's face, and the code part where it takes the port of an extractor
(`extractorPort`, `Port.takes`). A scheme with a setup has none, and a goal with no constructed
algorithm none. -/
noncomputable def knowledge : Template vocabulary where
  Pieces := Extracting
  prepare := fun deployments scheme construction =>
    (scheme.convention vocabulary deployments).bind fun convention =>
    construction.bind fun constructed =>
    (genericParts constructed.generic).bind fun part =>
      if scheme.setupStage.isSome then none else
      if marked : part.extracts = true then
        if (extractorPort convention.types.claim convention.types.proof
            convention.types.witness).takes vocabulary scheme.naturals constructed.code then
          some ⟨convention, constructed.code, part, marked⟩
        else none
      else none
  code := fun pieces => pieces.convention.code
  game := fun pieces model budget =>
    model.knows pieces.convention.verify pieces.convention.relation pieces.convention.naturals
      pieces.convention.types.claim pieces.convention.types.proof pieces.convention.types.witness
      (model.extractor pieces.convention.naturals pieces.convention.types.claim
        pieces.convention.types.proof pieces.convention.types.witness pieces.code pieces.part
        pieces.marked budget)
  ownClasses := []
  named := fun _ _ _ => (List.append_nil _).symm
  inhabited := fun deployments scheme construction pieces prepared model _ => by
    obtain ⟨convention, found, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨constructed, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨part, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    have valued := CheckedScheme.convention_valued found
    split at prepared
    · cases prepared
    · split at prepared
      · split at prepared
        · cases prepared
          exact nonempty_given model.interpretation valued.1 valued.2
        · cases prepared
      · cases prepared

/-- What the game of unforgeability takes: the convention, the generated prover, and the key
generation with its signer. -/
structure Signer : Type 1 where
  convention : Convention
  prove : Resolved
  keyed : KeysAt

/-- The template of existential unforgeability under chosen messages: the generated keys,
verifier and prover, at a scheme whose setup is a key generation with one signer whose result
is the prover's witness. A scheme with no setup, or with another, has none. -/
noncomputable def unforgeability : Template vocabulary where
  Pieces := Signer
  prepare := fun deployments scheme construction =>
    if construction.isSome then none else
      (scheme.proverInputs vocabulary deployments).bind fun types =>
      (scheme.verifier vocabulary deployments).bind fun verify =>
      (scheme.prover vocabulary deployments).bind fun prove =>
      (scheme.keysAt vocabulary types.witness).map fun keyed =>
        (⟨⟨verify, scheme.relation, scheme.naturals, types⟩, prove, keyed⟩ : Signer)
  code := fun pieces =>
    [⟨false, pieces.convention.naturals, pieces.convention.verify⟩,
      ⟨false, pieces.convention.naturals, pieces.prove⟩,
      pieces.keyed.setup.code pieces.convention.naturals]
  game := fun pieces model _ =>
    model.forgery pieces.keyed pieces.convention.verify pieces.prove pieces.convention.naturals
      pieces.convention.types.claim pieces.convention.types.proof
  ownClasses := [Property.signingClass]
  named := fun pieces model _ => by
    change (model.signingClasses pieces.convention.types.claim
      pieces.convention.types.proof).map (·.1) = model.classes.map (·.1) ++ [Property.signingClass]
    simp [Model.signingClasses, List.map_map, Function.comp_def]
  inhabited := fun deployments scheme construction pieces prepared model _ => by
    split at prepared
    · cases prepared
    · obtain ⟨types, found, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨verify, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨prove, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨keyed, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
      have given := CheckedScheme.inputs_valued (CheckedScheme.proverInputs_valued found).1
      exact nonempty_given model.interpretation given.1 given.2

/-- The templates of the theory, by key: completeness, soundness, knowledge and
unforgeability. A key that the theory has no template for gives none, so a goal that names it
claims what is false. -/
noncomputable def property (key : Key) : Option (Template vocabulary) :=
  if key = Property.completeness then some completeness
  else if key = Property.soundness then some soundness
  else if key = Property.knowledge then some knowledge
  else if key = Property.unforgeability then some unforgeability
  else none

end

end Demonstrandum
