module

public import Demonstrandum.Theory.Commitment
public import Demonstrandum.Theory.Route
public import Demonstrandum.Theory.StateRestoration
public import Demonstrandum.Theory.Speaking

/-!
# Providers: one structure for a kind of oracle message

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
payload (`Holding`): its payload is extracted from what was asked of the primitive, or the
commitment binds only.

The prover's side is part of a provider: a commitment to a payload with what the prover keeps
of it (`Provider.commit`), and the prover of the opening phase at the queries that the prover
recorded (`Provider.respond`), a program at the wire of plain values that may ask the primitive
(`Speaking`, in `Demonstrandum.Theory.Speaking`). A query recorded is at a name, the position of
its handle among the handles heard.

The compiled interaction of a provider (`Provider.compile`) hears the interaction at
commitments and then the opening phase, and decides from the checked table. The one provider
here is the trivial provider (`Provider.trivial`), with no label, whose compiled interaction is
the interaction itself. An interaction with oracle messages is compiled at rules of openings
(`Demonstrandum.Opening.Rules.compile`).

The games of soundness. The ideal game of an interaction at names
(`NamedInteraction.idealGame`) is state restoration of its ideal interaction at payloads
salted with commitments; the game of the compiled non-interactive argument
(`Provider.nonInteractive`) runs the compiled interaction over a line; the committed game
(`Provider.committed`) is its state restoration. The interaction may have any output: the
games read only whether its decision accepts (`NamedInteraction.acceptance`). The provider's own
game (`Provider.game`) is state restoration of a number of openings of the same commitments, with
a context, the commitments and the number as the claim: a player wins where an accepted table
answers a position of an extracting label otherwise than the payload extracted at its
declaration, or where accepted tables answer a commitment of a binding label and no one payload
agrees with all of them (`Provider.gameVerdict`). Nothing of the
provider's game mentions an interaction. A provider's theorem (`ProviderTheorem`) is a route
from its game to problems: to none with a bound, or to a named problem.

The author's evidence of soundness is a route from the ideal game, of any form: a
round-by-round record gives one with no target, and is the standard constructor of it; a
protocol with no coin has no record and its evidence is a route to a problem. The deployed
route (`Provider.deployed`) composes a transfer from the non-interactive game to the ideal game
and the provider's game, the evidence and the provider's theorem into a route from the
non-interactive game to the targets of the evidence and the problems of the provider.

The queries of a log over two primitives that are of one of them, in order, are `leftLog` and
`rightLog`.

SKELETON: real. The transfer of a provider and its theorem are arguments of the deployed route; at
the trivial provider both are proved (`Provider.trivialTransfer`, `Provider.trivialTheorem`). For
commitments that extract, the transfer and the bound of the game are at rules
(`Demonstrandum.Opening.Rules.transfer`, `Demonstrandum.Opening.Hash.bounded`). Owed, unstated: the
transfer of commitments that bind only (a player run ahead several times to find a payload that
every accepted opening agrees with).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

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

/-- How a commitment of one label holds a payload. -/
inductive Holding {ι : Type} (prim : OracleSpec.{0, 0} ι) (Com Payload : Type) : Type where
  /-- The payload is extracted from what has been asked of the primitive when the commitment
  was declared: a hash, or a group under an idealization that logs representations. -/
  | extracts (extract : Com → QueryLog prim → Payload)
  /-- The commitment binds only: no function of the commitment and the log gives its payload,
  as for a commitment of a pairing in the standard model. -/
  | binds

variable {CoinType : Type} {Coin : CoinType → Type}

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

/-! ## The log of two primitives, one at a time -/

/-- The queries of a log of two primitives that are of the left one, in order. -/
def leftLog {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {other : OracleSpec.{0, 0} κ} :
    QueryLog (prim + other) → QueryLog prim
  | [] => []
  | ⟨.inl asked, reply⟩ :: rest => ⟨asked, reply⟩ :: leftLog rest
  | ⟨.inr _, _⟩ :: rest => leftLog rest

/-- The queries of a log of two primitives that are of the right one, in order. -/
def rightLog {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {other : OracleSpec.{0, 0} κ} :
    QueryLog (prim + other) → QueryLog other
  | [] => []
  | ⟨.inl _, _⟩ :: rest => rightLog rest
  | ⟨.inr asked, reply⟩ :: rest => ⟨asked, reply⟩ :: rightLog rest

/-! ## The games -/

section Games

open Classical

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- The ideal game of an interaction at names, for soundness: state restoration of its ideal
interaction at payloads salted with commitments. A player wins where the decision accepts a
claim that is not valid; the game reads whether the decision accepts, not its output
(`NamedInteraction.acceptance`). -/
noncomputable def NamedInteraction.idealGame
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (Com : Label → Type) [∀ label, DecidableEq (Com label)]
    (read : (label : Label) → Payload label → Position label → Reply label)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) : Game :=
  (names.acceptance.ideal Com read).stateRestoration drawing
    (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True) fun _ _ _ _ => some ()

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

/-- A route to two targets with a route for the second put in its place. -/
def Route.substituteSecond {source first second : Game} {inner : List Game}
    (route : Route source [first, second]) (within : Route second inner) :
    Route source (first :: inner) where
  constructions := (route.constructions.1, within.constructions.after route.constructions.2.1)
  error := fun budget advantages =>
    route.error budget [advantages.headD 0,
      within.error (route.constructions.2.1.counts budget) advantages.tail]
  monotone := fun budget below above related => by
    cases related with
    | nil => exact le_rfl
    | cons head tail =>
      exact route.monotone budget _ _
        (.cons head (.cons (within.monotone _ _ _ tail) .nil))
  bound := fun budget player held => by
    have outer := route.bound budget player held
    have inside := within.bound _ _ (route.constructions.2.1.within budget player held)
    refine outer.trans (route.monotone budget _ _ ?_)
    simp only [Constructions.advantages, Constructions.advantages_after, List.headD_cons,
      List.tail_cons]
    exact .cons le_rfl (.cons inside .nil)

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

end Demonstrandum
