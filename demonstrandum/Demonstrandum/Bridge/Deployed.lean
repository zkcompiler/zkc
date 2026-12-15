module

public import Demonstrandum.Bridge.Goal
public import Demonstrandum.Bridge.OracleTable
public import Demonstrandum.Theory.Provider.Ideal
public import Demonstrandum.Theory.Provider.Route
public import Demonstrandum.Theory.Provider.Tree
import Demonstrandum.Bridge.Verdict

/-!
# From the deployed route of a provider to the statement of a goal

The statement of a goal reads a game of a model over the generated verifier; the theory's route
of a deployment (`Provider.deployed`) starts at the non-interactive game of a compiled
interaction. The chain from one to the other has four links:

- **the entry**: a route from the game of soundness of the generated verifier at the model to
  the non-interactive game of the interaction compiled by the provider of its kinds of oracle
  messages, over the line. It is what the run of the verifier owes: its verdict, at whatever
  the model's services hold, is the verdict of the compiled interaction replayed on the line;
- **the transfer** of the provider, from the non-interactive game to the ideal game of the
  interaction and the provider's own game;
- **the evidence** of the author, a route from the ideal game with no target;
- **the provider's theorem**, a route from its own game with no problem.

`Provider.deployedFrom` composes the four, and `Provider.goal_of_deployed` concludes the
statement of a goal of soundness from them and the value of the goal's error. Nothing in it is
of one provider: the trivial provider, a provider all of whose labels extract and the provider
of a binary hash tree are instances of the same statement.

**The line is the instance at the trivial provider.** An interaction with no oracle message is
an interaction at names with no label (`Interaction.plain`), whose ideal game routes with no
loss to the state restoration of the interaction itself (`Interaction.plainRoute`), so a
round-by-round record of the interaction is the evidence. The entry at a table of one service
(`OracleTable.trivialEntry`) takes the one equation of the verifier's run, that it does not
reject exactly where the line accepts what is read of the proof, and the transfer of the
trivial provider (`Provider.trivialTransfer`) carries the rest. So the statement of a goal of a
verifier on hashed lines (`OracleTable.goal_of_reads`) is the deployed route at the trivial
provider, not a route beside it.

SKELETON: real but for one hole. Owed: that the player built by the entry at a table of one
service keeps to the budget and wins as often (`OracleTable.trivial_entry_le`). The entry of a
provider that is not trivial is not stated: it needs a model whose services answer the
provider's primitive beside the line's hash, a unit that gives the opening check as code, and
the equation of the run of a verifier that reads an opening, none of which exists yet.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

/-! ## The deployed route from a game of a model -/

section Deployed

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

@[expose] public section

/-- **The deployed route from a game.** An entry from a game into the non-interactive game of
an interaction compiled by a provider, the provider's transfer, the author's evidence at the
ideal game with no target and the provider's theorem with no problem: a route from the game
with no target. -/
noncomputable def Provider.deployedFrom {Bytes : Type} [DecidableEq Bytes] {source : Game}
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (Context : Type) [DecidableEq Context] (messages openings : Nat)
    (entry : Route source [P.nonInteractive most names line drawing world start classes valid])
    (transfer : Route (P.nonInteractive most names line drawing world start classes valid)
      [P.ideal names drawing valid,
        P.game Context most messages openings drawing world start classes])
    (evidence : Route (P.ideal names drawing valid) [])
    (bound : Route (P.game Context most messages openings drawing world start classes) []) :
    Route source [] :=
  entry.substitute (P.deployed most names line drawing world start classes valid Context
    messages openings transfer evidence ⟨[], bound⟩)

end

public section

/-- **The statement of a goal from the deployed route.** A goal of soundness with no reduction
and no constructed algorithm, of a checked scheme with no setup whose generated verifier and
calling convention are given: from an entry of the game of soundness of that verifier at a
model into the non-interactive game of an interaction compiled by a provider, the provider's
transfer and theorem, the author's evidence at the ideal game, and the value of the goal's
error not below the bound of the composed route, the goal's statement holds at the model. -/
theorem Provider.goal_of_deployed {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme)
    (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} (generated : scheme.verifier v deployments = some verify)
    (bare : scheme.setupStage = none)
    {claim proof witness : GroundTy}
    (inputs : scheme.inputs v deployments = some ⟨claim, proof, witness⟩)
    {Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (Context : Type) [DecidableEq Context] (messages openings : Nat)
    (entry : Route (model.sound verify scheme.relation scheme.naturals claim proof witness)
      [P.nonInteractive most names line drawing world start classes valid])
    (transfer : Route (P.nonInteractive most names line drawing world start classes valid)
      [P.ideal names drawing valid,
        P.game Context most messages openings drawing world start classes])
    (evidence : Route (P.ideal names drawing valid) [])
    (bound : Route (P.game Context most messages openings drawing world start classes) [])
    (stated : ∀ budget, ∃ value,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some value ∧
        (P.deployedFrom most names line drawing world start classes valid Context messages
          openings entry transfer evidence bound).error budget [] ≤ value) :
    GoalStatement deployments model scheme position :=
  goalStatement_of_route model scheme position (template := soundness)
    (by rw [property]; simp [Demonstrandum.property, Property.soundness, Property.completeness])
    (fun budget => soundness_of_generated model scheme generated bare inputs _ budget)
    (fun _ => by rw [unconstructed]; simp)
    (P.deployedFrom most names line drawing world start classes valid Context messages openings
      entry transfer evidence bound)
    (fun _ _ => by rw [alone]; rfl) (fun _ => by rw [alone]; exact .nil)
    fun budget _ _ => stated budget

end

end Deployed

/-! ## The error of a goal with a provider's loss -/

section Loss

@[expose] public section

/-- The loss of the game of the tree provider at one opening as an error of a goal, at two
errors for the budget of that game: `hashed`, its queries of the hash, and `declared`, the roots
it declares. It is the queries of the hash and those a check asks, times three times them and
the roots noted, over the size of the digests. The budget of the provider's game is the
player's carried through the routes before it, so `hashed` and `declared` are written with the
counts of the model's classes that those routes carry there. -/
def treeLossError (hashed declared : Error) (messages width height size : Nat) : Error :=
  let asked : Error :=
    .add hashed (.ratio (.literal (messages * width * (height + 1))) (.literal 1))
  let noted : Error := .add declared (.ratio (.literal messages) (.literal 1))
  .mul (.mul asked (.add (.mul (.ratio (.literal 3) (.literal 1)) asked) noted))
    (.ratio (.literal 1) (.literal size))

end

public section

/-- **The error datum states the tree provider's loss**: where two errors take the values of a
budget of the provider's game at the hash and at the declared roots, the error of the loss at
them is the provider's loss at that budget. So a goal's error that bounds the deployed route at
the tree provider is written with counts of the model's classes and ratios of naturals, with no
form of error beside them. -/
theorem treeLoss_errorAt (Digest : Type) [Fintype Digest] [Nonempty Digest]
    (messages width height : Nat) (naturals : List Nat) (budget : Budget)
    (advantages : List ENNReal) {hashed declared : Error} (tree : Budget)
    (hashes : errorAt naturals budget advantages hashed = some (tree treeHashed : ENNReal))
    (declares : errorAt naturals budget advantages declared =
      some (tree CommitmentPackage.declared : ENNReal)) :
    errorAt naturals budget advantages
        (treeLossError hashed declared messages width height (Fintype.card Digest)) =
      some (treeLoss Digest messages width height tree) := by
  have sized : Fintype.card Digest ≠ 0 := Fintype.card_ne_zero
  simp [treeLossError, errorAt, hashes, declares, ratioTerms, NatExpr.eval?, sized, treeLoss]
  rw [div_eq_mul_inv]

end

end Loss

/-! ## An interaction as one with no oracle message -/

section Plain

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript : Type}

@[expose] public section

/-- The value of a heard value with no label: every such value is plain. -/
def Heard.plainValue {Handle : Empty → Type} : Heard Message Empty Handle → Message
  | .plain value => value
  | .oracle label _ => label.elim

open Classical in
/-- **An interaction as an interaction at names with no label.** It hears plain values, each
read as the value itself, asks nothing, and its decision accepts where the interaction
accepts. -/
noncomputable def Interaction.plain
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit) :
    NamedInteraction Message Empty CoinType Coin Empty.elim Empty.elim Claim Transcript Unit
    where
  hearing claim := (interaction.hearing claim).reading fun heard => some heard.plainValue
  decision claim transcript := if interaction.accepts claim transcript () then pure () else failure

end

public section

theorem Heard.plainValue_injective {Handle : Empty → Type} :
    Function.Injective (Heard.plainValue (Message := Message) (Handle := Handle)) := by
  rintro (first | ⟨label, _⟩) (second | ⟨other, _⟩) same
  · cases same; rfl
  · exact other.elim
  · exact label.elim
  · exact label.elim

/-- The hearing of the ideal interaction of an interaction with no label hears as the
interaction does, through the value of each heard value, with the transcript and no handle. -/
theorem Interaction.along_plain {Salt Payload : Empty → Type} :
    (hearing : Hearing Message CoinType Coin Transcript) →
    Hearing.Along (Heard.plainValue (Handle := Salted Salt Payload)) Prod.fst
      ((hearing.reading fun heard =>
          some (Heard.plainValue (Handle := Name Empty) heard)).positioned
        ([] : Handles Empty (Salted Salt Payload)))
      hearing
  | .done transcript => .done (transcript, [])
  | .reject => .reject
  | .hear next => by
    simp only [Hearing.reading, Hearing.positioned]
    refine .hear fun message => ?_
    rcases message with value | ⟨label, _⟩
    · exact Interaction.along_plain (next value)
    · exact label.elim
  | .coin type next => .coin type fun value => Interaction.along_plain (next value)

/-- The ideal interaction of an interaction with no label accepts a transcript with no handle
exactly where the interaction accepts the transcript. -/
theorem Interaction.plain_accepts_ideal {Salt Payload : Empty → Type}
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (read : (label : Empty) → Payload label → label.elim → label.elim)
    (claim : Claim) (transcript : Transcript) (table : Handles Empty (Salted Salt Payload)) :
    (interaction.plain.acceptance.ideal Salt read).accepts claim (transcript, table) () ↔
      interaction.accepts claim transcript () := by
  classical
  by_cases accepted : interaction.accepts claim transcript ()
  · simp [Interaction.plain, accepted, NamedInteraction.ideal, NamedInteraction.acceptance,
      AskingInteraction.answered, NamedInteraction.over, decideWith]
  · simp [Interaction.plain, accepted, NamedInteraction.ideal, NamedInteraction.acceptance,
      AskingInteraction.answered, NamedInteraction.over, decideWith]

end

@[expose] public section

variable [DecidableEq Message] [DecidableEq Claim] [∀ type, SampleableType (Coin type)]
  {ι τ : Type} {prim : OracleSpec.{0, 0} ι}

/-- **The ideal game of an interaction with no label routes to its state restoration**, with
no loss: the built player asks each cell at the values of the heard values, and gives the
values. -/
noncomputable def Interaction.plainRoute
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) :
    Route ((Provider.trivial prim Message CoinType Coin).ideal interaction.plain drawing valid)
      [interaction.stateRestoration drawing (fun claim (_ : Unit) => valid claim)
        (fun _ (_ : Unit) => True) fun _ _ _ _ => some ()] :=
  Route.added
    { build := renamedPlayer Heard.plainValue
      counts := fun budget => budget
      within := fun budget player held input entry member => by
        change entry ∈ (cells, Sum.isRight) :: ([] : List (Quod.Datum.Key × (_ → Bool))).map _
          at member
        rcases member with _ | ⟨_, ⟨⟩⟩
        have bounded := held input _ (List.mem_singleton_self _)
        refine (isQueryBoundP_map_iff _ _ _).mpr
          (IsQueryBoundP.mapLens (cellLens Heard.plainValue) ?_)
        refine (isQueryBoundP_congr_pred fun asked => ?_).mp bounded
        rcases asked with _ | _ <;> rfl }
    (fun _ => 0)
    (fun _ player _ => by
      rw [add_zero]
      refine le_of_eq ?_
      erw [NamedInteraction.idealGame_advantage, Interaction.stateRestoration_advantage]
      erw [restorationExperiment_renamed drawing _ _
        (fun claim => Interaction.along_plain (interaction.hearing claim))
        _ _ (fun claim path transcript answer => ?_) player]
      · exact (prEvent_randomOracleLoggedRun_cellLens Heard.plainValue_injective _).symm
      · simp only [Interaction.wins]
        congr 1
        exact propext (and_congr_left' (Interaction.plain_accepts_ideal interaction _ claim
          transcript.1 transcript.2).symm))

end

end Plain

/-! ## The entry at a table of one service -/

section Entry

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript X : Type}

@[expose] public section

open Classical in
/-- The line of keys written one-to-one: a string reads as the key whose line it is, and any
other string as none. -/
noncomputable def Line.ofInjective (write : Claim × List Message → X)
    (canonical : Function.Injective write) : Line Claim Message X where
  write := write
  read bytes := if seen : ∃ key, write key = bytes then some seen.choose else none
  read_write key := by
    have seen : ∃ other, write other = write key := ⟨key, rfl⟩
    rw [dite_eq_left seen, canonical seen.choose_spec]
  write_read bytes key found := by
    by_cases seen : ∃ key, write key = bytes
    · rw [dite_eq_left seen, Option.some.injEq] at found
      exact found ▸ seen.choose_spec
    · rw [dite_eq_right seen] at found
      cases found

/-- The line of a claim and plain heard values: the line of the claim and their values. -/
noncomputable def Line.plain (write : Claim × List Message → X)
    (canonical : Function.Injective write) : Line Claim (Heard Message Empty Empty.elim) X :=
  Line.ofInjective (fun key => write (key.1, key.2.map Heard.plainValue))
    fun first second same => by
      have both := Prod.mk.inj (canonical same)
      exact Prod.ext both.1 (List.map_injective_iff.mpr Heard.plainValue_injective both.2)

/-- The world of the primitive of nothing. -/
def emptyWorld : QueryImpl []ₒ (StateT Unit ProbComp) :=
  ⟨fun asked => asked.elim⟩

/-- Draws and a table, asked as draws and the table beside a primitive. -/
def besidePrimitive {ι Seed : Type} (prim : OracleSpec.{0, 0} ι) :
    QueryImpl (unifSpec + Table X Seed) (OracleComp ((unifSpec + prim) + Table X Seed)) :=
  ⟨fun
    | .inl draw => liftM (((unifSpec + prim) + Table X Seed).query (.inl (.inl draw)))
    | .inr key => liftM (((unifSpec + prim) + Table X Seed).query (.inr key))⟩

/-- What a submission reads as at plain heard values: a proof that reads as no messages is
heard as no value. -/
def plainSubmission (input : Claim × Option (List Message)) :
    Claim × List (Heard Message Empty Empty.elim) × Unit :=
  (input.1, (input.2.getD []).map .plain, ())

variable {v : Vocabulary} [DecidableEq X] {Seed : Type} [SampleableType Seed]

/-- The player built by the entry at a table of one service: the given player with each
operation answered by the table, its draws and the cells asked beside the primitive of
nothing, giving what its submission reads as. -/
noncomputable def OracleTable.toTrivial (a : OracleTable v X Seed) {A : Type}
    (read : A → Claim × Option (List Message)) (player : Unit → OracleComp a.PlayerSpec A) :
    Unit → OracleComp ((unifSpec + []ₒ) + Table X Seed)
      (Claim × List (Heard Message Empty Empty.elim) × Unit) :=
  fun input => (fun submitted => plainSubmission (read submitted)) <$>
    simulateQ (besidePrimitive []ₒ) (translated (a.handler id) () player input)

end

public section

variable {v : Vocabulary} [DecidableEq X] [DecidableEq Message] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)]

set_option warn.sorry false in
/-- The entry at a table of one service keeps to the budget and wins as often. The game of
soundness of a verifier whose run, from the state of any cache of the table and at what a
player gives, does not reject exactly where the line accepts what is read of it, and whose
relation holds of the claim exactly where the claim read is valid: the built player asks a cell
for each operation of the table's service that the given player performs, and wins the
non-interactive game of the interaction with no label, at the trivial provider over the line of
plain heard values, at least as often.

HOLE(deployed.entry): the carrying of `Route.Carried` with the table's handler and the map of
draws and cells beside the primitive: each operation is answered alike under the projection of
the table's cache (`OracleTable.step`), the referees agree (the verifier's run by `reads`, the
replay of the hearing of the interaction with no label as the line's replay through the values
of heard values, the decision by `Interaction.plain_accepts_ideal` and the relation by
`related`), a game of soundness is won only where the verifier does not reject
(`Model.sound_le_unrejected`); and the budget by `OracleTable.within_budget`, the map beside
the primitive asking one cell for each cell. -/
theorem OracleTable.trivial_entry_le (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) (write : Claim × List Message → X)
    (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted cache,
      (notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run' (a.state cache) =
      lineAccepts interaction drawing write (read submitted) cache) :
    let source := a.model.sound verify relation naturals claim proof witness
    let target := (Provider.trivial []ₒ Message CoinType Coin).nonInteractive
      (fun label => label.elim) interaction.plain (Line.plain write canonical) drawing emptyWorld
      () [] valid
    (∀ budget player, source.within budget player →
      target.within (fun key => if key = cells then budget a.charge else 0)
        (a.toTrivial read player)) ∧
    ∀ budget player, source.within budget player →
      source.advantage player ≤ target.advantage (a.toTrivial read player) :=
  sorry

end

@[expose] public section

variable {v : Vocabulary} [DecidableEq X] [DecidableEq Message] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)]

/-- **The entry at a table of one service**: from the game of soundness of a verifier whose run
is the line's acceptance, to the non-interactive game of the interaction with no label at the
trivial provider, with no loss. -/
noncomputable def OracleTable.trivialEntry (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) (write : Claim × List Message → X)
    (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted cache,
      (notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run' (a.state cache) =
      lineAccepts interaction drawing write (read submitted) cache) :
    Route (a.model.sound verify relation naturals claim proof witness)
      [(Provider.trivial []ₒ Message CoinType Coin).nonInteractive (fun label => label.elim)
        interaction.plain (Line.plain write canonical) drawing emptyWorld () [] valid] :=
  have law := a.trivial_entry_le drawing installed verify relation naturals claim proof witness
    interaction valid write canonical read related reads
  Route.added ⟨a.toTrivial read, fun budget key => if key = cells then budget a.charge else 0,
    law.1⟩ (fun _ => 0) fun budget player held => by
      rw [add_zero]
      exact law.2 budget player held

end

/-! ## The line, at the trivial provider -/

public section

variable {v : Vocabulary} [DecidableEq X] [DecidableEq Message] [DecidableEq Claim]
  [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]

omit [DecidableEq X] [DecidableEq Message] [DecidableEq Claim] [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)] in
/-- The extractor of the unit backward maps gives the unit. -/
theorem Backward.unit_extract_eq :
    (Backward.unit Message CoinType Coin Claim).extract = fun _ _ _ _ => some () := by
  funext claim path output witness
  exact Backward.unit_extract claim path

/-- **The deployed route of a verifier on hashed lines**, at the trivial provider: the entry
at the table, the transfer of the trivial provider, a record of soundness of the interaction as
the evidence at the ideal game of the interaction with no label, and the trivial provider's
theorem. -/
noncomputable def OracleTable.lineDeployed (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun stated (_ : Unit) => valid stated)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ stated, (interaction.hearing stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (write : Claim × List Message → X) (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted cache,
      (notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run' (a.state cache) =
      lineAccepts interaction drawing write (read submitted) cache) :
    Route (a.model.sound verify relation naturals claim proof witness) [] :=
  have bounded := sound.stateRestoration drawing blocks atMost largest below
  (Provider.trivial []ₒ Message CoinType Coin).deployedFrom (fun label => label.elim)
    interaction.plain (Line.plain write canonical) drawing emptyWorld () [] valid Unit 0 0
    (a.trivialEntry drawing installed verify relation naturals claim proof witness
      interaction valid write canonical read related reads)
    (Provider.trivialTransfer (fun label => label.elim) interaction.plain
      (Line.plain write canonical) drawing emptyWorld () [] valid 0 0)
    ((interaction.plainRoute drawing valid).discharge
      (by rwa [Backward.unit_extract_eq] at bounded))
    (Route.ofBounded (Provider.trivial_game_zero Unit _ 0 0 drawing emptyWorld () []))

/-- The bound of the deployed route of a verifier on hashed lines: the cells that the player
asks of the table's service and the blocks of a path, times the ratio of the drawing and the
largest error of a block. -/
theorem OracleTable.lineDeployed_error (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun stated (_ : Unit) => valid stated)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ stated, (interaction.hearing stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (write : Claim × List Message → X) (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted cache,
      (notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run' (a.state cache) =
      lineAccepts interaction drawing write (read submitted) cache) (budget : Budget) :
    (OracleTable.lineDeployed drawing a installed verify relation naturals claim proof witness
      interaction valid sound blocks atMost largest below write canonical read related
      reads).error budget [] =
      ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
  unfold OracleTable.lineDeployed
  simp [Provider.deployedFrom, Provider.deployed, Route.substitute,
    Route.substituteSecond, Route.added, Route.ofBounded, Route.discharge,
    Interaction.plainRoute, OracleTable.trivialEntry, Provider.trivialTransfer,
    Provider.trivialCommittedRoute, Provider.lineRoute, Line.route, Constructions.after,
    Constructions.append, Construction.andThen]

/-- **The bound of the game of soundness of a verifier on hashed lines**, by its deployed route
at the trivial provider: from the one equation of its run, the run of the verifier at what a
player gives, from the state of a cache, does not reject exactly where the verifier of the line
accepts what was read of it. -/
theorem OracleTable.sound_of_reads (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun stated (_ : Unit) => valid stated)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ stated, (interaction.hearing stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (write : Claim × List Message → X) (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted cache,
      (notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run' (a.state cache) =
      lineAccepts interaction drawing write (read submitted) cache) :
    (a.model.sound verify relation naturals claim proof witness).bounded fun budget =>
      ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
  intro budget player held
  show _ ≤ ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest)
  rw [← OracleTable.lineDeployed_error drawing a installed verify relation naturals claim proof
    witness interaction valid sound blocks atMost largest below write canonical read related reads
    budget]
  exact (OracleTable.lineDeployed drawing a installed verify relation naturals claim proof witness
    interaction valid sound blocks atMost largest below write canonical read related
    reads).bound budget player held

/-- **The statement of a goal of a verifier on hashed lines is the deployed route at the
trivial provider.** A goal of soundness with no reduction and no constructed algorithm, of a
checked scheme with no setup, from the one equation of the generated verifier's run, a record of
soundness of the interaction, and the value of the goal's error. -/
theorem OracleTable.goal_of_reads (drawing : Drawing CoinType Coin)
    (a : OracleTable v X drawing.Seed) (installed : a.assembly.valid = true)
    {deployments : Deployments} (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} (generated : scheme.verifier v deployments = some verify)
    (bare : scheme.setupStage = none)
    {claim proof witness : GroundTy}
    (inputs : scheme.inputs v deployments = some ⟨claim, proof, witness⟩)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (valid : Claim → Prop) {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun stated (_ : Unit) => valid stated)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error)
    (blocks : Nat) (atMost : ∀ stated, (interaction.hearing stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (write : Claim × List Message → X) (canonical : Function.Injective write)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Message))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation scheme.relation scheme.naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted cache,
      (notRejected <$> a.model.runs verify scheme.naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run' (a.state cache) =
      lineAccepts interaction drawing write (read submitted) cache)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound ∧
        ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) ≤ bound) :
    GoalStatement deployments a.model scheme position := by
  have bounded := sound.stateRestoration drawing blocks atMost largest below
  rw [Backward.unit_extract_eq] at bounded
  refine Provider.goal_of_deployed a.model scheme position property alone unconstructed generated
    bare inputs (Provider.trivial []ₒ Message CoinType Coin) (fun label => label.elim)
    interaction.plain (Line.plain write canonical) drawing emptyWorld () [] valid Unit 0 0
    (a.trivialEntry drawing installed verify scheme.relation scheme.naturals claim proof witness
      interaction valid write canonical read related reads)
    (Provider.trivialTransfer (fun label => label.elim) interaction.plain
      (Line.plain write canonical) drawing emptyWorld () [] valid 0 0)
    ((interaction.plainRoute drawing valid).discharge bounded)
    (Route.ofBounded (Provider.trivial_game_zero Unit _ 0 0 drawing emptyWorld () []))
    fun budget => ?_
  obtain ⟨value, valued, above⟩ := stated budget
  have same := a.lineDeployed_error drawing installed verify scheme.relation scheme.naturals claim
    proof witness interaction valid sound blocks atMost largest below write canonical read related
    reads budget
  refine ⟨value, valued, le_trans (le_of_eq ?_) above⟩
  rw [← same]
  rfl

end

end Entry

end Demonstrandum
