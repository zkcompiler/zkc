module

public import Demonstrandum.Security.Spec.Oracle
public import Demonstrandum.Security.Spec.Line
public import VCVio.OracleComp.QueryTracking.Structures

/-!
# Commitment packages

A commitment package puts a commitment where an oracle message was. The compiled interaction
hears a commitment where a handle was heard and one plain value more at the end, the
opening; its decision reads the opening, runs the package's check against the commitments
heard, which gives a table of answers, and then the old decision on the table. A query that
the table does not answer is a rejection. The check asks the package's oracles, a hash in
the main case.

The package's extraction gives the payload of a commitment from what has been asked of the
hash. The committed game is state restoration of the compiled interaction beside the hash,
and its verdict is the ideal game's at the payloads behind the commitments: each commitment
among the first values of a key is taken note of with what had been asked of the hash when
it was first seen in a key, and its payload is extracted from that. A commitment further in
a key, which no path of the interaction reaches, has the payload of an empty log. So the
payload of a commitment never changes once a key holds it, and a player gains nothing by
asking the hash afterwards.

The route from the committed game has two targets. The first is the ideal game, state
restoration of the ideal interaction with the commitment as salt: its player runs the given
one, answers the hash by a world of its own and asks each cell at the key with the payloads.
The second is the package's own game, which no interaction is part of: a player declares
commitments while it asks the hash, and wins by an opening whose table answers a position of
a commitment otherwise than the payload extracted when the commitment was declared. A
package whose game has a bound, a hash's, has it discharged; one whose extraction holds
under an assumption leaves its game as a target.

SKELETON: real. Owed: a package with no extraction, which only binds: it is not on this
route, and its construction runs a player ahead to find a payload; an opening of more than
one message; the honest side of a package (the commitment and the opening as a prover makes
them) and a simulator of its openings, without which completeness and zero knowledge of a
compiled interaction are not stated; a relation that itself asks an idealized operation (a
claim about a hash), where the relations here are over values alone.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output Witness OutputWitness : Type}

/-- A commitment package for oracle messages, with an opening of one message. -/
structure Package {ι : Type} (hash : OracleSpec.{0, 0} ι) (Plain Label : Type)
    (Position Reply Com Payload : Label → Type) (Opening : Type) where
  /-- The opening as a value that is heard. -/
  opening : Plain → Option Opening
  /-- The table of an opening against the commitments heard. -/
  check : Handles Label Com → Opening →
    OptionT (OracleComp hash) ((label : Label) → Com label → Position label → Option (Reply label))
  /-- The payload of a commitment, from what has been asked of the hash. -/
  extract : (label : Label) → Com label → QueryLog hash → Payload label

/-- A query answered from a table; a query that the table does not answer is a rejection. -/
def answerFrom (table : (label : Label) → Com label → Position label → Option (Reply label)) :
    QueryImpl (Queries Label Com Position Reply) (OptionT (OracleComp hash)) :=
  ⟨fun asked =>
    match table asked.1 asked.2.1 asked.2.2 with
    | some reply => pure reply
    | none => failure⟩

/-- What had been asked of the hash when each commitment was first seen. -/
abbrev Seen {ι : Type} (hash : OracleSpec.{0, 0} ι) (Label : Type) (Com : Label → Type) : Type :=
  List (((label : Label) × Com label) × QueryLog hash)

section Seen

variable [DecidableEq Label] [∀ label, DecidableEq (Com label)]

/-- Commitments taken note of at a log; one that was seen before keeps its log. -/
def Seen.note (seen : Seen hash Label Com) (log : QueryLog hash) :
    Handles Label Com → Seen hash Label Com
  | [] => seen
  | entry :: rest =>
    Seen.note (if (seen.lookup entry).isSome then seen else seen ++ [(entry, log)]) log rest

/-- The log of a commitment; the empty one where it was not seen. -/
def Seen.logOf (seen : Seen hash Label Com) (entry : (label : Label) × Com label) :
    QueryLog hash :=
  (seen.lookup entry).getD []

end Seen

namespace Package

variable (package : Package hash Plain Label Position Reply Com Payload Opening)

/-- The compiled interaction of a package. -/
def compile [DecidableEq Label]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :
    AskingInteraction (Heard Plain Label Com) CoinType Coin hash Claim
      ((View × Handles Label Com) × Plain) Output where
  hearing := fun claim => ((names.over Com).hearing claim).bind fun transcript =>
    .hear fun
      | .plain last => .done (transcript, last)
      | .oracle _ _ => .reject
  decision := fun claim transcript =>
    match package.opening transcript.2 with
    | none => failure
    | some opening => do
      let table ← package.check transcript.1.2 opening
      decideWith (answerFrom table) ((names.over Com).decision claim transcript.1)

section Resolve

variable [DecidableEq Label] [∀ label, DecidableEq (Com label)]

/-- The payload of a commitment at a position among heard values: extracted from its log
among the first `messages` values, and from the empty log further on. -/
def payloadAt (messages : Nat) (seen : Seen hash Label Com) (index : Nat) (label : Label)
    (commitment : Com label) : Payload label :=
  package.extract label commitment (if index < messages then seen.logOf ⟨label, commitment⟩ else [])

/-- Heard values with each commitment beside its payload. `index` is the position of the
first of them. -/
def resolve (messages : Nat) (seen : Seen hash Label Com) :
    Nat → List (Heard Plain Label Com) → List (Heard Plain Label (Salted Com Payload))
  | _, [] => []
  | index, .plain value :: rest => .plain value :: resolve messages seen (index + 1) rest
  | index, .oracle label commitment :: rest =>
    .oracle label (commitment, package.payloadAt messages seen index label commitment) ::
      resolve messages seen (index + 1) rest

/-- A path with each commitment beside its payload. `index` counts the values heard before
it. -/
def resolvePath (messages : Nat) (seen : Seen hash Label Com) :
    Nat → Path (Heard Plain Label Com) CoinType Coin →
      Path (Heard Plain Label (Salted Com Payload)) CoinType Coin
  | _, [] => []
  | index, .coin type value :: rest => .coin type value :: resolvePath messages seen index rest
  | index, .heard (.plain value) :: rest =>
    .heard (.plain value) :: resolvePath messages seen (index + 1) rest
  | index, .heard (.oracle label commitment) :: rest =>
    .heard (.oracle label (commitment, package.payloadAt messages seen index label commitment)) ::
      resolvePath messages seen (index + 1) rest

end Resolve

/-- The state of the hash in a game of a package: the world's own, what has been asked, and
the commitments seen. -/
abbrev Trace (τ : Type) {ι : Type} (hash : OracleSpec.{0, 0} ι) (Label : Type)
    (Com : Label → Type) : Type :=
  τ × QueryLog hash × Seen hash Label Com

/-- A world of the hash that keeps what was asked, in order. -/
def logged (world : QueryImpl hash (StateT τ ProbComp)) :
    QueryImpl hash (StateT (Trace τ hash Label Com) ProbComp) :=
  ⟨fun asked => StateT.mk fun (state, log, seen) => do
    let (reply, state) ← (world asked).run state
    pure (reply, (state, log ++ [⟨asked, reply⟩], seen))⟩

section Games

variable [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- The note that the hash's state takes of a key: the commitments among its first
`messages` values, at what has been asked so far. -/
def notes (messages : Nat) (key : Claim × List (Heard Plain Label Com))
    (state : Trace τ hash Label Com) : Trace τ hash Label Com :=
  (state.1, state.2.1, state.2.2.note state.2.1 (Heard.handles (key.2.take messages)))

open Classical in
/-- The verdict of a game of the compiled interaction: the decision accepts with the output,
the output's witness is in the relation, and the extractor gives no witness of the claim
along the path at the payloads behind the commitments. `left` is the state of the hash as
the player left it. -/
noncomputable def verdict
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (messages : Nat) (world : QueryImpl hash (StateT τ ProbComp))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness)
    (left : Trace τ hash Label Com) (claim : Claim) (path : Path (Heard Plain Label Com) CoinType Coin)
    (transcript : (View × Handles Label Com) × Plain) (answer : Output × OutputWitness) :
    StateT (Trace τ hash Label Com) ProbComp Bool := do
  let decided ← simulateQ (logged world) ((package.compile names).decision claim transcript).run
  let seen := left.2.2.note left.2.1 (Heard.handles ((Path.messages path).take messages))
  pure (decide (decided = some answer.1 ∧ relationOut answer.1 answer.2 ∧
    ¬ ∃ witness,
      extract claim (package.resolvePath messages seen 0 path.dropLast) answer.1 answer.2 =
        some witness ∧ relationIn claim witness))


/-- The committed game: state restoration of the compiled interaction beside the hash, with
the verdict of the ideal game at the payloads behind the commitments. `classes` are the
counted classes of the hash. -/
noncomputable def committed
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) : Game :=
  stateRestoration drawing (package.compile names).hearing (unifSpec + hash)
    (drawsAnd (logged world)) (start, [], []) (beside classes)
    (package.verdict names messages world relationIn relationOut extract) (notes messages)

/-- The non-interactive game of a package and a line: the compiled interaction with the
coins of a block from the hash of the line, beside the package's hash. -/
noncomputable def nonInteractive {Bytes : Type} [DecidableEq Bytes]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) : Game :=
  Demonstrandum.nonInteractive line drawing (package.compile names).hearing (unifSpec + hash)
    (drawsAnd (logged world)) (start, [], []) (beside classes)
    (package.verdict names messages world relationIn relationOut extract) (notes messages)

/-- The ideal game of a package's commitments: state restoration of the ideal interaction,
with the commitment as the salt of a payload. -/
noncomputable def ideal (_package : Package hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) : Game :=
  (names.ideal Com read).stateRestoration drawing relationIn relationOut extract

/-- The declaration of a commitment in the game of a package. -/
abbrev Declares (Label : Type) (Com : Label → Type) : OracleSpec ((label : Label) × Com label) :=
  fun _ => Unit

/-- The class of the declarations of commitments. -/
def declared : Key := key% "declared"

/-- The world of the game of a package: a draw is passed on, the hash is asked of the world
and logged, and a declaration takes note of a commitment at what has been asked. -/
def extractionWorld (world : QueryImpl hash (StateT τ ProbComp)) :
    QueryImpl.Stateful unifSpec (unifSpec + (hash + Declares Label Com))
      (Trace τ hash Label Com) :=
  ⟨fun
    | .inl asked => liftM (unifSpec.query asked)
    | .inr (.inl asked) => logged world asked
    | .inr (.inr entry) => modify fun state =>
      (state.1, state.2.1, state.2.2.note state.2.1 [entry])⟩

open Classical in
/-- The game of a package. A player asks the hash and declares commitments, and gives at most
`messages` commitments and an opening as it is heard. It has won where the check gives a
table that answers a position of one of the commitments otherwise than the payload extracted
from what had been asked when the commitment was declared. A commitment that it gives and
never declared is declared by its giving: its payload is extracted from all that the player
asked. So a player that commits and opens as the package means and declares nothing has not
won, as it has not where it declares at the end; to win, a commitment is declared before
the payload that it is opened to was asked. The referee runs the check, which
asks the hash for the player, only where the commitments are at most `messages`: what it
asks is then bounded by the package alone, so the game can have a bound in the player's
budget. -/
noncomputable def extraction (messages : Nat)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) : Game :=
  Game.search (unifSpec + (hash + Declares Label Com)) (extractionWorld world)
    (start, [], []) (pure ((), ()))
    (fun _ (given : Handles Label Com × Option Plain) => do
      let left ← get
      match given.2.bind package.opening with
      | none => pure false
      | some opening =>
        if given.1.length ≤ messages then do
          let table ← simulateQ (logged world) (package.check given.1 opening).run
          let seen := left.2.2.note left.2.1 given.1
          pure (decide (∃ answers, table = some answers ∧ ∃ entry ∈ given.1, ∃ position reply,
            answers entry.1 entry.2 position = some reply ∧
              reply ≠ read entry.1 (package.extract entry.1 entry.2 (seen.logOf entry))
                position))
        else pure false)
    0
    ((declared, fun
      | .inr (.inr _) => true
      | _ => false) ::
      classes.map fun entry => (entry.1, fun
        | .inr (.inl asked) => entry.2 asked
        | _ => false))

/-! ## The two constructions -/

/-- The handler of the construction to the ideal game: the hash is answered by a world of
the constructed player's own and logged, and a cell is asked at the key with the payloads of
the commitments seen. -/
def idealHandler (messages : Nat) (world : QueryImpl hash (StateT τ ProbComp)) {Seed : Type} :
    QueryImpl ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (StateT (Trace τ hash Label Com)
        (OracleComp (unifSpec + Cells Claim (Heard Plain Label (Salted Com Payload)) Seed))) :=
  ⟨fun
    | .inl (.inl asked) =>
      liftM ((unifSpec + Cells Claim (Heard Plain Label (Salted Com Payload)) Seed).query
        (.inl asked))
    | .inl (.inr asked) => StateT.mk fun (state, log, seen) => do
      let (reply, state) ← liftComp ((world asked).run state) _
      pure (reply, (state, log ++ [⟨asked, reply⟩], seen))
    | .inr key => StateT.mk fun (state, log, seen) => do
      let seen := seen.note log (Heard.handles (key.2.take messages))
      let seed ← liftM
        ((unifSpec + Cells Claim (Heard Plain Label (Salted Com Payload)) Seed).query
          (.inr (key.1, package.resolve messages seen 0 key.2)))
      pure (seed, (state, log, seen))⟩

/-- The handler of the construction to the game of the package: the hash is passed on, the
commitments among the first values of a key are declared, and a cell is answered from a
table of the constructed player's own. -/
def extractionHandler (messages : Nat) {Seed : Type} [SampleableType Seed] :
    QueryImpl ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (StateT (Cells Claim (Heard Plain Label Com) Seed).QueryCache
        (OracleComp (unifSpec + (hash + Declares Label Com)))) :=
  ⟨fun
    | .inl (.inl asked) =>
      liftM ((unifSpec + (hash + Declares Label Com)).query (.inl asked))
    | .inl (.inr asked) =>
      liftM ((unifSpec + (hash + Declares Label Com)).query (.inr (.inl asked)))
    | .inr key => StateT.mk fun table => do
      (Heard.handles (key.2.take messages)).forM fun entry =>
        liftM ((unifSpec + (hash + Declares Label Com)).query (.inr (.inr entry)))
      liftComp (((Cells Claim (Heard Plain Label Com) Seed).randomOracle key).run table) _⟩

/-- The constructed player of the ideal game: the given player under the handler, and its
heard values without the opening, each commitment beside its payload. -/
def toIdeal (messages : Nat) (world : QueryImpl hash (StateT τ ProbComp)) (start : τ)
    {Seed Answer : Type}
    (player : Unit → OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Answer)) :
    Unit → OracleComp (unifSpec + Cells Claim (Heard Plain Label (Salted Com Payload)) Seed)
      (Claim × List (Heard Plain Label (Salted Com Payload)) × Answer) :=
  fun input => do
    let (given, trace) ←
      (simulateQ (package.idealHandler messages world) (player input)).run (start, [], [])
    let seen := trace.2.2.note trace.2.1 (Heard.handles (given.2.1.take messages))
    pure (given.1, package.resolve messages seen 0 given.2.1.dropLast, given.2.2)

/-- The constructed player of the game of the package: the given player under the handler,
which declares the commitments of each key as it is asked; it gives the commitments among
the first `messages` of its heard values with the opening, the last of those values. It
declares nothing at the end: a commitment that it gives and no key held is declared by its
giving, at all that was asked. A path of the interaction hears no more than `messages`
values, so values beyond them are no part of a path. -/
def toExtraction (messages : Nat) {Seed Answer : Type} [SampleableType Seed]
    (player : Unit → OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Answer)) :
    Unit → OracleComp (unifSpec + (hash + Declares Label Com))
      (Handles Label Com × Option Plain) :=
  fun input => do
    let (given, _) ← (simulateQ (extractionHandler messages) (player input)).run ∅
    let heard := given.2.1.take messages
    pure (Heard.handles heard.dropLast,
      match heard.getLast? with
      | some (.plain last) => some last
      | _ => none)

/-- What the constructed player of the game of the package asks: the hash as the given
player does, and the commitments among the first values of each key. -/
def extractionCounts (messages : Nat) (budget : Budget) : Budget := fun counted =>
  budget counted + if counted = declared then budget cells * messages else 0

end Games

end Package

end

end Demonstrandum
