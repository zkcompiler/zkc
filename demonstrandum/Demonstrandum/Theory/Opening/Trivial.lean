module

public import Demonstrandum.Theory.Line.Route
public import Demonstrandum.Theory.Opening.Core
public import Demonstrandum.Theory.Oracle.Ideal
public import Demonstrandum.Theory.Route.Carried
public import Demonstrandum.Theory.StateRestoration.Renamed

/-!
# The trivial provider: an interaction with no oracle message

A provider gives the meaning of the programs of one kind of oracle message (`Provider`). A
commitment is heard in place of the message. After the interaction, an opening phase hears
plain values and coins (`Provider.opening`); its size is given by a bound on the number of
queries of each label, and nothing else of the decision. The check (`Provider.check`) turns the
commitments heard and what the opening phase heard into the table of answers that it verified,
asking the provider's primitive. The table is keyed by the name of a commitment, its position
among the commitments heard. The decision's queries, at names, are answered from that table read
within the handles heard (`AnswerTable.within`): a name is answered only where it holds a
commitment of the label asked, whatever the table says elsewhere, and a query outside it is a
refusal: the verifier has no plan of queries. The provider
gives how a position of a payload is read (`Provider.read`), and how a commitment holds its
payload (`Holding`, of `Core`): its payload is extracted from what was asked of the primitive, or
the commitment binds only.

The prover's side is part of a provider: a commitment to a payload with what the prover keeps
of it (`Provider.commit`), and the prover of the opening phase at the queries that the prover
recorded (`Provider.respond`), a program at the wire of plain values that may ask the primitive
(`Speaking`, in `Demonstrandum.Theory.Speaking`). A query recorded is at a name, the position of
its handle among the handles heard.

The compiled interaction of a provider (`Provider.compile`) hears the interaction at
commitments and then the opening phase, and decides from the checked table. The one provider
here is the trivial provider (`Provider.trivial`), with no label: its hearing is the
interaction's with a unit beside the transcript (`Provider.trivial_hearing`), and its decision is
the interaction's, whatever answers the queries, since no query has a label
(`Provider.trivial_decision`), so the compiled interaction accepts what the interaction accepts
(`Provider.trivial_accepts`). An interaction with oracle messages is compiled at rules of openings
(`Demonstrandum.Opening.Rules.compile`).

The games of soundness. The game of the compiled non-interactive argument
(`Provider.nonInteractive`) runs the compiled interaction over a line; the committed game
(`Provider.committed`) is its state restoration; the ideal game is that of the interaction at names
(`NamedInteraction.idealGame`). The provider's own
game (`Provider.game`) is state restoration of a number of openings of the same commitments, with
a context, the commitments and the number as the claim: a player wins where an accepted table
answers a position of an extracting label otherwise than the payload extracted at its
declaration, or where accepted tables answer a commitment of a binding label and no one payload
agrees with all of them (`Provider.gameVerdict`). Nothing of the
provider's game mentions an interaction. A provider's theorem (`ProviderTheorem`) is a route
from its game to problems: to none with a bound, or to a named problem. The deployed
route (`Provider.deployed`) composes a transfer from the non-interactive game to the ideal game
and the provider's game, the author's evidence, a route from the ideal game, and the provider's
theorem into a route from the non-interactive game to the targets of the evidence and the problems
of the provider.

The non-interactive game of a compiled interaction routes to its committed game by the route
of the line, with no loss (`Provider.lineRoute`).

The trivial provider's game has nothing to win (`Provider.trivial_game_zero`), so its theorem
is a bound of zero with no problem (`Provider.trivialTheorem`). Its transfer
(`Provider.trivialTransfer`) is the route of the line and then the carrying of the committed
game onto the ideal game: a player of the committed game asks cells at heard values with no
handle, and the built player (`Provider.toIdealAtTrivial`) asks the same cells of the ideal
game and answers the primitive by a world of its own. So the bound of the theory for an
interaction with no oracle message is the deployed route at the trivial provider
(`Provider.trivial_bounded`).

SKELETON: real. The transfer of a provider and its theorem are arguments of the deployed route; at
the trivial provider both are proved. For commitments that extract, the transfer and the bound of
the game are at rules (`Demonstrandum.Opening.Rules.transfer`,
`Demonstrandum.Opening.Hash.bounded`). Owed, unstated: the transfer of commitments that bind only (a
player run ahead several times to find a payload that every accepted opening agrees with).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

@[expose] public section

/-- The table of answers that a check verified: at a label, a key of a commitment and a
position, the reply, or none. A provider's check keys it by names (`Name`). -/
abbrev AnswerTable (Label : Type) (Com Position Reply : Label → Type) : Type :=
  (label : Label) → Com label → Position label → Option (Reply label)

/-- A table at names that answers only where a name holds a commitment of the label asked, of
the handles heard: elsewhere it answers nothing. -/
def AnswerTable.within {Label : Type} [DecidableEq Label] {Com Position Reply : Label → Type}
    (handles : Handles Label Com) (table : AnswerTable Label (Name Label) Position Reply) :
    AnswerTable Label (Name Label) Position Reply :=
  fun label name position =>
    match handles[name]? with
    | some entry => if entry.1 = label then table label name position else none
    | none => none

/-- What the opening phase hears is plain; a handle there is a rejection. -/
def plainOnly {Plain Label : Type} {Com : Label → Type} : Heard Plain Label Com → Option Plain
  | .plain value => some value
  | .oracle _ _ => none

/-- The provider of a kind of oracle message. `prim` is its primitive: a hash, or a setup
drawn once beside a group. `Plain` is what the opening phase hears, which is what the
interaction hears plainly. -/
structure Provider {ι : Type} (prim : OracleSpec.{0, 0} ι) (Plain Label CoinType : Type)
    (Coin : CoinType → Type) (Position Reply Com Payload : Label → Type) where
  /-- What the opening phase gives. -/
  Opened : Type
  /-- The opening phase: plain values and coins after the interaction, for the commitments
  heard and a bound on the queries of each label. -/
  opening : Handles Label Com → (Label → Nat) → Hearing Plain CoinType Coin Opened
  /-- The check: the table of answers that it verified at the names of the commitments heard,
  asking the primitive; a failure is a rejection. -/
  check : Handles Label Com → Opened →
    OptionT (OracleComp prim) (AnswerTable Label (Name Label) Position Reply)
  /-- What a position of a payload answers. -/
  read : (label : Label) → Payload label → Position label → Reply label
  /-- How a commitment of each label holds its payload. -/
  holding : (label : Label) → Holding prim (Com label) (Payload label)
  /-- What the prover keeps of a commitment, to open it. -/
  Kept : Label → Type
  /-- The prover's commitment to a payload, asking the primitive. -/
  commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label)
  /-- The prover of the opening phase, a program at the wire of plain values that may ask the
  primitive: for what it committed to, in the order of the oracle messages, the bound on the
  queries of each label and the queries of the decision that it recorded, each at a name. -/
  respond : List ((label : Label) × Com label × Payload label × Kept label) → (Label → Nat) →
    List ((label : Label) × Nat × Position label) → Speaking prim Plain Coin Unit

namespace Provider

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type}

/-- The compiled interaction: the interaction at names with commitments for handles, then the
opening phase at the bound of each label; the decision answers the queries of the interaction's
decision, at names, from the checked table read within the handles heard
(`AnswerTable.within`), and a query that it does not answer is a refusal. -/
def compile [DecidableEq Label]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :
    AskingInteraction (Heard Plain Label Com) CoinType Coin prim Claim
      ((View × Handles Label Com) × P.Opened) Output where
  hearing := fun claim => ((names.over Com).hearing claim).bind fun transcript =>
    (((P.opening transcript.2 most).reading plainOnly).map fun opened => (transcript, opened))
  decision := fun claim transcript => do
    let table ← P.check transcript.1.2 transcript.2
    decideWith (answerFrom (table.within transcript.1.2)) (names.decision claim transcript.1.1)

/-- The opening phase heard a number of times for the same commitments. -/
def openings (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (handles : Handles Label Com) (most : Label → Nat) :
    Nat → Hearing Plain CoinType Coin (List P.Opened)
  | 0 => .done []
  | count + 1 => (P.opening handles most).bind fun first =>
    (P.openings handles most count).map fun rest => first :: rest

end Provider

/-! ## The trivial provider -/

/-- No label has a commitment or a payload to compare. -/
instance Empty.decidableEqElim : (label : Empty) → DecidableEq (label.elim : Type) :=
  fun label => label.elim

/-- The trivial provider: no label, nothing opened and an empty table. An interaction with no
oracle message is deployed by it, and its compiled interaction is the interaction itself. -/
def Provider.trivial {ι : Type} (prim : OracleSpec.{0, 0} ι) (Plain CoinType : Type)
    (Coin : CoinType → Type) :
    Provider prim Plain Empty CoinType Coin Empty.elim Empty.elim Empty.elim Empty.elim where
  Opened := Unit
  opening := fun _ _ => .done ()
  check := fun _ _ => pure fun label => label.elim
  read := fun label => label.elim
  holding := fun label => label.elim
  Kept := Empty.elim
  commit := fun label => label.elim
  respond := fun _ _ _ => pure ()

/-! ## The games -/

section Games

open Classical

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- The ideal game of an interaction at a provider's commitments and reading. -/
noncomputable abbrev Provider.ideal
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) : Game :=
  names.idealGame Com P.read drawing valid

/-- The verdict of soundness of a compiled interaction: the decision, in the world of the
primitive, accepts a claim that is not valid. -/
noncomputable def Provider.verdict
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (world : QueryImpl prim (StateT τ ProbComp)) (valid : Claim → Prop) :
    τ → Claim → Path (Heard Plain Label Com) CoinType Coin →
      (View × Handles Label Com) × P.Opened → Unit → StateT τ ProbComp Bool :=
  fun _ claim _ transcript _ => do
    let decided ← simulateQ world ((P.compile most names).decision claim transcript).run
    pure (decide (decided.isSome ∧ ¬ valid claim))

/-- **The game of a compiled non-interactive argument over a hearing of wire messages**: a
hearing of wire messages that gives the compiled interaction's transcripts, with the coins of a
block from the hash of a line of wire messages, beside the primitive; the verdict is the
compiled verdict at the transcript, which reads no path. -/
noncomputable def Provider.nonInteractiveOver {Wire Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (wire : Claim → Hearing Wire CoinType Coin ((View × Handles Label Com) × P.Opened))
    (line : Line Claim Wire Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) : Game :=
  Demonstrandum.nonInteractive line drawing wire (unifSpec + prim) (drawsAnd world) start
    (beside classes) fun state claim _ transcript answer =>
      P.verdict most names world valid state claim [] transcript answer

/-- The game of the compiled non-interactive argument: the compiled interaction with the coins
of a block from the hash of a line of heard values, beside the primitive. It is the game over a
hearing of wire messages at the compiled hearing itself, the reading of each value as itself. -/
noncomputable abbrev Provider.nonInteractive {Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) : Game :=
  P.nonInteractiveOver most names (P.compile most names).hearing line drawing world start classes
    valid

/-- The committed game: state restoration of the compiled interaction beside the primitive. -/
noncomputable def Provider.committed
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) : Game :=
  stateRestoration drawing (P.compile most names).hearing (unifSpec + prim) (drawsAnd world)
    start (beside classes) (P.verdict most names world valid)

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] in
/-- Accepted tables that break a provider at commitments, each read at its name: one answers a
position of the name of a commitment of an extracting label otherwise than the payload extracted
from the log at which the commitment was seen; or some of them answer the name of a commitment of
a binding label, and no one payload agrees with all their answers at it. A name that no accepted
table answers breaks nothing, so a label whose payloads are none is not broken by its
commitments alone. -/
def Provider.Broken (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (handles : Handles Label Com) (seen : Seen prim Label Com)
    (accepted : List (AnswerTable Label (Name Label) Position Reply)) : Prop :=
  (∃ answers ∈ accepted, ∃ name entry, handles[name]? = some entry ∧ ∃ extract,
      P.holding entry.1 = .extracts extract ∧ ∃ position reply,
        answers entry.1 name position = some reply ∧
          reply ≠ P.read entry.1 (extract entry.2 (seen.logOf entry)) position) ∨
    ∃ name entry, handles[name]? = some entry ∧ P.holding entry.1 = .binds ∧
      (∃ answers ∈ accepted, ∃ position reply, answers entry.1 name position = some reply) ∧
      ∀ payload : Payload entry.1, ∃ answers ∈ accepted, ∃ position reply,
        answers entry.1 name position = some reply ∧ reply ≠ P.read entry.1 payload position

omit [DecidableEq Plain] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- The verdict of the provider's game, at the state of the primitive as the player left it,
the claim and what the openings opened: where there are at most `messages` commitments and
`openings` openings, the checked tables break the provider at the commitments, seen at the logs
of their declarations. Of the checked tables the accepted ones count. -/
noncomputable def Provider.gameVerdict
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) {Context : Type}
    (messages openings : Nat) (world : QueryImpl prim (StateT τ ProbComp))
    (left : CommitmentPackage.Trace τ prim Label Com) (claim : Context × Handles Label Com × Nat)
    (_path : Path Plain CoinType Coin) (opened : List P.Opened) (_answer : Unit) :
    StateT (CommitmentPackage.Trace τ prim Label Com) ProbComp Bool :=
  if claim.2.1.length ≤ messages ∧ claim.2.2 ≤ openings then do
    let tables ← opened.mapM fun one =>
      simulateQ (CommitmentPackage.logged world) (P.check claim.2.1 one).run
    pure (decide (P.Broken claim.2.1 (left.2.2.note left.2.1 claim.2.1) (tables.filterMap id)))
  else pure false

/-- The provider's own game. It is state restoration of `openings` openings of the same
commitments at the bound `most` of each label, with a context, the commitments and the number
of openings as the claim, chosen by the player; at most `messages` commitments and `openings`
openings count, so that what the referee asks is bounded by the provider. A player asks the
primitive, declares commitments, and asks cells of the coins of the openings; it gives the
claim and what each opening heard. Of the checked tables the accepted ones count, and the
player has won where they break the provider at the commitments, seen at the logs of their
declarations (`Provider.gameVerdict`). The context keeps apart the openings of commitments
heard in different runs. -/
noncomputable def Provider.game
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (Context : Type) [DecidableEq Context] (most : Label → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) : Game :=
  stateRestoration drawing
    (fun claim : Context × Handles Label Com × Nat => P.openings claim.2.1 most claim.2.2)
    (unifSpec + (prim + CommitmentPackage.Declares Label Com))
    (CommitmentPackage.extractionWorld world) (start, [], [])
    (beside ((CommitmentPackage.declared, Sum.elim (fun _ => false) fun _ => true) ::
      classes.map fun entry => (entry.1, Sum.elim entry.2 fun _ => false)))
    (P.gameVerdict messages openings world)

/-- The theorem that a library gives with a provider: a route from the provider's own game to
problems, none for a bound (a hash), or a named problem. -/
structure ProviderTheorem
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (Context : Type) [DecidableEq Context] (most : Label → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) where
  problems : List Game
  route : Route (P.game Context most messages openings drawing world start classes) problems

end Games

/-! ## The deployed route -/

section Deployed

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- **The deployed route.** An interaction at names deployed by a provider over a line of the
wire messages of a hearing that gives the compiled interaction's transcripts: from a transfer of
its non-interactive game to its ideal game and the provider's game, the author's evidence of
soundness as a route from the ideal game, and the provider's theorem, a route from the
non-interactive game to the targets of the evidence and the problems of the provider. With a
record as the evidence and a provider's theorem with no problem, the targets are none and the route
is a bound. The
hearing of wire messages is read off the transfer; the line of heard values is the hearing at
the compiled hearing itself (`Provider.nonInteractive`). -/
noncomputable def Provider.deployed {Wire Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    {wire : Claim → Hearing Wire CoinType Coin ((View × Handles Label Com) × P.Opened)}
    (line : Line Claim Wire Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (Context : Type) [DecidableEq Context] (messages openings : Nat) {targets : List Game}
    (transfer : Route
      (P.nonInteractiveOver most names wire line drawing world start classes valid)
      [P.ideal names drawing valid,
        P.game Context most messages openings drawing world start classes])
    (evidence : Route (P.ideal names drawing valid) targets)
    (theorem_ : ProviderTheorem P Context most messages openings drawing world start classes) :
    Route (P.nonInteractiveOver most names wire line drawing world start classes valid)
      (targets ++ theorem_.problems) :=
  (transfer.substituteSecond theorem_.route).substitute evidence

end Deployed

end

/-! ## The compiled interaction of the trivial provider -/

public section

/-- A computation over oracles with no query is a value. -/
theorem computation_eq_pure_of_isEmpty {ι : Type} {spec : OracleSpec.{0, 0} ι} [IsEmpty ι]
    {α : Type} (computation : OracleComp spec α) : ∃ value, computation = pure value := by
  match computation with
  | .pure value => exact ⟨value, rfl⟩
  | .liftBind asked _ => exact (IsEmpty.false asked).elim

instance {Position : Empty → Type} {Handle : Empty → Type} :
    IsEmpty ((label : Empty) × Handle label × Position label) :=
  ⟨fun entry => entry.1.elim⟩

section Trivial

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain : Type} {Claim View Output : Type}

/-- **The trivial provider compiles the hearing of an interaction to itself**, with a unit
beside its transcript. -/
theorem Provider.trivial_hearing (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (claim : Claim) :
    ((Provider.trivial prim Plain CoinType Coin).compile most names).hearing claim =
      ((names.over Empty.elim).hearing claim).map fun transcript => (transcript, ()) := by
  simp only [Provider.compile, Provider.trivial, Hearing.reading, Hearing.map]
  exact (Hearing.map_eq_bind _ _).symm

/-- **The trivial provider compiles the decision of an interaction to itself**: the compiled
decision is the interaction's decision with its queries answered by any handler, as it asks
none. -/
theorem Provider.trivial_decision (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (claim : Claim) (transcript : View × Handles Empty Empty.elim)
    (handler : QueryImpl (Queries Empty Empty.elim Empty.elim Empty.elim)
      (OptionT (OracleComp prim))) :
    ((Provider.trivial prim Plain CoinType Coin).compile most names).decision claim
        (transcript, ()) =
      decideWith handler ((names.over Empty.elim).decision claim transcript) := by
  simp only [Provider.compile, Provider.trivial, pure_bind, NamedInteraction.over]
  obtain ⟨value, same⟩ := computation_eq_pure_of_isEmpty (names.decision claim transcript.1).run
  apply OptionT.ext
  simp [decideWith, same]

/-- So the compiled interaction, answered by any world of the primitive, accepts a transcript
with an output exactly where the interaction itself, with no query answered, accepts it. -/
theorem Provider.trivial_accepts (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (answers : QueryImpl prim Id) (claim : Claim)
    (transcript : View × Handles Empty Empty.elim) (output : Output) :
    (((Provider.trivial prim Plain CoinType Coin).compile most names).answered answers).accepts
        claim (transcript, ()) output ↔
      ((names.over Empty.elim).answered ⟨fun asked => asked.1.elim⟩).accepts claim transcript
        output := by
  simp only [AskingInteraction.answered]
  rw [Provider.trivial_decision most names claim transcript ⟨fun asked => asked.1.elim⟩]
  obtain ⟨value, same⟩ :=
    computation_eq_pure_of_isEmpty ((names.over Empty.elim).decision claim transcript).run
  simp only [decideWith, OptionT.run_mk, same, simulateQ_pure, OptionT.run_pure, map_pure,
    Option.join_some]

end Trivial

end

/-! ## The route of the line -/

section Line

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

@[expose] public section

/-- The route of the line of a compiled interaction: from the non-interactive game to the
committed game, with no loss. -/
noncomputable def Provider.lineRoute {Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route (P.nonInteractive most names line drawing world start classes valid)
      [P.committed most names drawing world start classes valid] :=
  line.route drawing (P.compile most names).hearing prim world start classes
    (P.verdict most names world valid) fun _ state => state

end

end Line

/-! ## The trivial provider's theorem -/

public section

/-- A game of state restoration whose verdict never says yes has nothing to win. -/
theorem stateRestorationAt_zero {Message Claim Transcript : Type}
    [∀ type, SampleableType (Coin type)]
    {K : Type} [DecidableEq K] (key : Claim × List Message → K)
    (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : K → σ → σ)
    (never : ∀ left claim path transcript answer state,
      ∀ outcome ∈ support ((won left claim path transcript answer).run state),
        outcome.1 = false) :
    (stateRestorationAt key drawing hearing others world initial classes won noted).bounded
      fun _ => 0 := by
  intro budget player _
  refine le_of_eq ((Game.search_advantage _ _ _ _ _ player).trans ?_)
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun result member winning => ?_
  rw [mem_support_bind_iff] at member
  obtain ⟨played, -, member⟩ := member
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, support_map,
    support_bind, Set.mem_image, Set.mem_iUnion] at member
  obtain ⟨outcome, ⟨replayed, -, inside⟩, rfl⟩ := member
  rcases replayed with ⟨_ | ⟨path, transcript⟩, state⟩
  · simp at inside
    rw [inside] at winning
    exact Bool.false_ne_true winning
  · simp only [StateT.run_mk, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff] at inside
    obtain ⟨verdict, found, rfl⟩ := inside
    exact Bool.false_ne_true ((never _ _ _ _ _ _ verdict found) ▸ winning)

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain : Type}

/-- Nothing breaks the trivial provider: it has no commitment. -/
theorem Provider.trivial_not_broken (handles : Handles Empty Empty.elim)
    (seen : Seen prim Empty Empty.elim)
    (accepted : List (AnswerTable Empty (Name Empty) Empty.elim Empty.elim)) :
    ¬ (Provider.trivial prim Plain CoinType Coin).Broken handles seen accepted := by
  rintro (⟨_, _, _, entry, _⟩ | ⟨_, entry, _⟩)
  · exact entry.1.elim
  · exact entry.1.elim

/-- **The trivial provider's game has nothing to win.** -/
theorem Provider.trivial_game_zero [DecidableEq Plain] [∀ type, SampleableType (Coin type)]
    (Context : Type) [DecidableEq Context] (most : Empty → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) :
    ((Provider.trivial prim Plain CoinType Coin).game Context most messages openings drawing
      world start classes).bounded fun _ => 0 := by
  classical
  unfold Provider.game stateRestoration
  refine stateRestorationAt_zero id drawing
    (fun claim : Context × Handles Empty Empty.elim × Nat =>
      (Provider.trivial prim Plain CoinType Coin).openings claim.2.1 most claim.2.2)
    _ (CommitmentPackage.extractionWorld world) (start, [], []) _ _ (fun _ state => state)
    fun left claim _ opened _ state => ?_
  intro outcome member
  unfold Provider.gameVerdict at member
  split at member
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at member
    obtain ⟨tables, -, rfl⟩ := member
    exact decide_eq_false (Provider.trivial_not_broken _ _ _)
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
    rw [member]

end

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain : Type}

/-- The theorem of the trivial provider: no problem, and a bound of zero. -/
noncomputable def Provider.trivialTheorem [DecidableEq Plain]
    [∀ type, SampleableType (Coin type)]
    (Context : Type) [DecidableEq Context] (most : Empty → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) :
    ProviderTheorem (Provider.trivial prim Plain CoinType Coin) Context most messages openings
      drawing world start classes where
  problems := []
  route := Route.ofBounded (Provider.trivial_game_zero Context most messages openings drawing
    world start classes)

end

/-! ## The trivial provider's transfer -/

@[expose] public section

/-- A heard value with no handle, at another representation of handles. -/
def Heard.noHandle {Plain : Type} {Handle Other : Empty → Type} :
    Heard Plain Empty Handle → Heard Plain Empty Other
  | .plain value => .plain value
  | .oracle label _ => label.elim

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim Seed : Type}

/-- The handler of the built player of the ideal game at the trivial provider: a draw is passed
on, the primitive is answered by a world of the built player's own, and a cell is asked at the
same claim and heard values, at payloads. -/
def Provider.idealAtTrivialHandler (world : QueryImpl prim (StateT τ ProbComp)) :
    QueryImpl ((unifSpec + prim) + Cells Claim (Heard Plain Empty Empty.elim) Seed)
      (StateT τ (OracleComp
        (unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) Seed))) :=
  ⟨fun
    | .inl (.inl asked) => liftM
      ((unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) Seed).query
        (.inl asked))
    | .inl (.inr asked) => StateT.mk fun state => liftComp ((world asked).run state) _
    | .inr key => liftM
      ((unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) Seed).query
        (.inr (key.1, key.2.map Heard.noHandle)))⟩

/-- The built player of the ideal game at the trivial provider: the given player under the
handler, giving the same claim and heard values at payloads. -/
def Provider.toIdealAtTrivial (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Empty Empty.elim)
      Seed) (Claim × List (Heard Plain Empty Empty.elim) × Unit)) :
    Unit → OracleComp (unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim))
      Seed) (Claim × List (Heard Plain Empty (Salted Empty.elim Empty.elim)) × (Unit × Unit)) :=
  fun input => (fun given => (given.1, given.2.1.map Heard.noHandle, ((), ()))) <$>
    (simulateQ (Provider.idealAtTrivialHandler world) (player input)).run' start

end

public section

/-- What is heard with no handle is a plain value: through another representation of handles
it is told apart as before. -/
theorem Heard.noHandle_injective {Plain : Type} {Handle Other : Empty → Type} :
    Function.Injective (Heard.noHandle : Heard Plain Empty Handle → Heard Plain Empty Other) := by
  rintro (first | ⟨label, _⟩) (second | ⟨label', _⟩) same
  · cases same
    rfl
  · exact label'.elim
  · exact label.elim
  · exact label.elim

/-- A heard value with no handle is the heard value through any map of handles. -/
theorem Heard.noHandle_eq_mapHandle {Plain : Type} {Handle Other : Empty → Type}
    (change : ∀ label, Handle label → Other label) :
    (Heard.noHandle : Heard Plain Empty Handle → Heard Plain Empty Other) =
      Heard.mapHandle change := by
  funext heard
  cases heard with
  | plain _ => rfl
  | oracle label _ => exact label.elim

end

@[expose] public section

/-- A table of seeds read through a map of keys: the seed of a key is the seed of its image. -/
def Table.comap {K K' Seed : Type} (change : K → K') (table : (Table K' Seed).QueryCache) :
    (Table K Seed).QueryCache :=
  QueryCache.ofFn fun key => table (change key)

end

public section

/-- A step of a lazily sampled table at the image of a key, through a one-to-one map of keys, is
the step at the key of the table read through the map. -/
theorem randomOracle_run_comap {K K' Seed : Type} [DecidableEq K] [DecidableEq K']
    [SampleableType Seed] {change : K → K'} (injective : Function.Injective change) (key : K)
    (table : (Table K' Seed).QueryCache) :
    Prod.map id (Table.comap change) <$> ((Table K' Seed).randomOracle (change key)).run table =
      ((Table K Seed).randomOracle key).run (Table.comap change table) :=
  randomOracle_run_map (Table.comap change) (change key) key (fun _ => rfl) (fun cache seed => by
    refine QueryCache.ext fun other => ?_
    by_cases hit : other = key
    · subst hit
      simp [Table.comap]
    · simp [Table.comap, hit, injective.ne hit]) table

/-- A replay that asks the cells at the values through a one-to-one map, from a table, is the
replay that asks the cells at the values themselves, from the table read through the map. -/
theorem replay_run_comap {Message Other Claim Transcript Seed : Type} [DecidableEq Claim]
    [DecidableEq Message] [DecidableEq Other] [SampleableType Seed] {change : Message → Other}
    (injective : Function.Injective change)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (table : (Cells Claim Other Seed).QueryCache) :
    Prod.map id (Table.comap (cellAt change)) <$>
        (replay draw (fun before => (Cells Claim Other Seed).randomOracle
          (claim, before.map change)) hearing before heard).run table =
      (replay draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
        hearing before heard).run (Table.comap (cellAt change) table) := by
  rw [replay_eq_simulateQ, replay_eq_simulateQ (cell := fun before =>
    (Cells Claim Message Seed).randomOracle (claim, before)),
    map_run_simulateQ_eq_of_query_map_eq]
  intro before cache
  exact randomOracle_run_comap (cellAt_injective injective) (claim, before) cache

end

public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim View Output : Type}
  [DecidableEq Plain] [DecidableEq Claim] [∀ type, SampleableType (Coin type)]

/-- The committed game at the trivial provider is carried onto the ideal game: the built player
keeps to the budget of the given one, and wins as often. The cells of the two games are asked
at the same claim and heard values, the decision asks no query and reads no state of the
primitive, so the two verdicts agree on every play, and the world of the built player's own
answers the primitive as the game's world does. -/
theorem Provider.trivial_committed_le (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    let committed := (Provider.trivial prim Plain CoinType Coin).committed most names drawing
      world start classes valid
    let ideal := (Provider.trivial prim Plain CoinType Coin).ideal names drawing valid
    (∀ budget player, committed.within budget player →
      ideal.within budget (Provider.toIdealAtTrivial world start player)) ∧
    ∀ budget player, committed.within budget player →
      committed.advantage player ≤
        ideal.advantage (Provider.toIdealAtTrivial world start player) := by
  intro committed ideal
  refine ⟨fun budget player held => ?_, fun budget player _ => le_of_eq ?_⟩
  · refine within_translated_map (Provider.idealAtTrivialHandler world) start _ _ _ _ _ _ _ _ 0 0
      _ _ budget budget ?_ _ player held
    intro entry member
    simp only [List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    refine ⟨(cells, Sum.isRight), List.mem_cons_self, le_rfl, fun asked own => ?_⟩
    rcases asked with ((n | asked) | key)
    · simp [Provider.idealAtTrivialHandler]
    · simpa [Provider.idealAtTrivialHandler] using
        isQueryBoundP_liftComp_left (fun index => index.isRight = true) (by simp) _
    · simp [Provider.idealAtTrivialHandler]
  · refine advantage_translated_map (Provider.idealAtTrivialHandler world) start _ _ _ _ _ _ _ _ _
      0 _ _ (fun restored => (restored.1, Table.comap (cellAt Heard.noHandle) restored.2.2))
      ?setups ?queries ?referees player
    case setups => rfl
    case queries =>
      rintro ((n | asked) | key) own ⟨⟨⟩, table⟩
      · simp [Provider.idealAtTrivialHandler, tableWorld, ownDraws, drawsAnd]
      · simp only [Provider.idealAtTrivialHandler, StateT.run_mk]
        rw [simulateQ_tableWorld_ownDraws_liftComp, tableWorld_run_inl]
        simp [drawsAnd]
      · rw [tableWorld_run_inr, ← randomOracle_run_comap (cellAt_injective Heard.noHandle_injective)
          key table]
        simp only [Provider.idealAtTrivialHandler, StateT.run_monadLift, simulateQ_bind,
          simulateQ_pure, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, tableWorld_run_inr, StateT.run_pure, bind_map_left,
          map_bind, Functor.map_map, map_pure]
        rw [map_eq_bind_pure_comp]
        rfl
    case referees =>
      rintro ⟨⟩ ⟨claim, heard, ⟨⟩⟩ own ⟨⟨⟩, table⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind, id]
      rw [replay_tableWorld, replay_tableWorld, ← replay_run_comap Heard.noHandle_injective]
      have along : Hearing.Along Heard.noHandle
          (fun found : (View × Handles Empty Empty.elim) × Unit =>
            (found.1.1, Handles.mapHandle (fun label => label.elim) found.1.2))
          (((Provider.trivial prim Plain CoinType Coin).compile most names).hearing claim)
          ((names.acceptance.ideal Empty.elim
            (Provider.trivial prim Plain CoinType Coin).read).hearing claim) := by
        rw [Provider.trivial_hearing, Heard.noHandle_eq_mapHandle (fun label => label.elim)]
        exact (Hearing.along_positioned (fun label => label.elim) (names.hearing claim)
          []).map_left _ fun _ => rfl
      have replayed := replay_along drawing.draw (fun before =>
        (Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) drawing.Seed).randomOracle
          (claim, before)) heard along []
      simp only [List.map_nil] at replayed
      rw [replayed]
      simp only [StateT.run_map, Functor.map_map, map_bind, bind_map_left]
      refine bind_congr fun found => ?_
      rcases found with ⟨_ | ⟨path, ⟨view, handles⟩, ⟨⟩⟩, cache⟩
      · rfl
      · obtain ⟨decided, same⟩ := computation_eq_pure_of_isEmpty (names.decision claim view).run
        have accepts : ∀ table : Handles Empty (Salted Empty.elim Empty.elim),
            (names.acceptance.ideal Empty.elim
              (Provider.trivial prim Plain CoinType Coin).read).accepts claim (view, table) () ↔
              decided.isSome := by
          intro table
          simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
            decideWith, NamedInteraction.acceptance, OptionT.run_mk]
          rw [OptionT.run_map, same]
          cases decided <;> simp
        dsimp only [Prod.map, Option.map, Provider.verdict, id]
        rw [Provider.trivial_decision most names claim (view, handles) ⟨fun asked => asked.1.elim⟩]
        simp [decideWith, NamedInteraction.over, same, accepts]

end

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim View Output : Type}
  [DecidableEq Plain] [DecidableEq Claim] [∀ type, SampleableType (Coin type)]

/-- A player of the trivial provider's game that gives no commitment, no opening and the
unit context, and asks nothing. -/
def Provider.trivialGameIdle (most : Empty → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) :
    ((Provider.trivial prim Plain CoinType Coin).game Unit most messages openings drawing world
      start classes).Player :=
  fun _ => pure (((), [], 0), [], ())

/-- The route of the committed game at the trivial provider: to the ideal game, by the
carrying, and to the trivial provider's game, whose built player asks nothing. The bound is the
ideal advantage. -/
noncomputable def Provider.trivialCommittedRoute (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) (messages openings : Nat) :
    Route ((Provider.trivial prim Plain CoinType Coin).committed most names drawing world start
        classes valid)
      [(Provider.trivial prim Plain CoinType Coin).ideal names drawing valid,
        (Provider.trivial prim Plain CoinType Coin).game Unit most messages openings drawing world
          start classes] :=
  have law := Provider.trivial_committed_le most names drawing world start classes valid
  { constructions :=
      (⟨Provider.toIdealAtTrivial world start, fun budget => budget, law.1⟩,
        ⟨fun _ => Provider.trivialGameIdle most messages openings drawing world start classes,
          fun budget => budget, fun _ _ _ _ _ _ => isQueryBoundP_pure _ _ _⟩, ())
    error := fun _ advantages => advantages.headD 0
    monotone := fun _ _ _ related => by
      cases related with
      | nil => exact le_rfl
      | cons first _ => exact first
    bound := law.2 }

/-- **The transfer at the trivial provider**: from the non-interactive game of an interaction
with no oracle message, by the route of the line and then the route of the committed game, to
the ideal game and the trivial provider's game. -/
noncomputable def Provider.trivialTransfer {Bytes : Type} [DecidableEq Bytes]
    (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (line : Line Claim (Heard Plain Empty Empty.elim) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) (messages openings : Nat) :
    Route ((Provider.trivial prim Plain CoinType Coin).nonInteractive most names line drawing
        world start classes valid)
      [(Provider.trivial prim Plain CoinType Coin).ideal names drawing valid,
        (Provider.trivial prim Plain CoinType Coin).game Unit most messages openings drawing world
          start classes] :=
  ((Provider.trivial prim Plain CoinType Coin).lineRoute most names line drawing world start
    classes valid).substitute
    (Provider.trivialCommittedRoute most names drawing world start classes valid messages openings)

end

public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim View Output : Type}
  [DecidableEq CoinType] [DecidableEq Plain] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)]

/-- **The bound of an interaction with no oracle message is the deployed route at the trivial
provider.** From a round-by-round record of the interaction at payloads, the non-interactive
game of the compiled interaction is bounded by the number of cells and blocks times the ratio
of the drawing and the largest error of a block. -/
theorem Provider.trivial_bounded {Bytes : Type} [DecidableEq Bytes] (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (line : Line Claim (Heard Plain Empty Empty.elim) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    {error : Claim → Path (Heard Plain Empty (Salted (fun _ => Unit) Empty.elim)) CoinType Coin →
      ENNReal}
    (sound : RoundByRound (names.acceptance.ideal (fun _ => Unit) fun label => label.elim)
      (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
      (Backward.unit _ CoinType Coin Claim) error)
    (blocks : Nat)
    (atMost : ∀ claim,
      ((names.ideal (Payload := Empty.elim) Empty.elim fun label => label.elim).hearing
        claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    ((Provider.trivial prim Plain CoinType Coin).nonInteractive most names line drawing world
        start classes valid).bounded
      fun budget => ((budget cells + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
  exact fun budget player held =>
    ((Provider.trivial prim Plain CoinType Coin).deployed most names line drawing world start
      classes valid Unit 0 0
      (Provider.trivialTransfer most names line drawing world start classes valid 0 0)
      (sound.idealRoute Empty.elim drawing blocks atMost largest below)
      (Provider.trivialTheorem Unit most 0 0 drawing world start classes)).bound budget player
      held

end

end Demonstrandum
