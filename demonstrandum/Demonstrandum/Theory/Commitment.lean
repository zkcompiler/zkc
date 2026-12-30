module

public import Demonstrandum.Theory.Oracle
public import Demonstrandum.Theory.StateRestoration

/-!
# Commitments seen, and the payloads extracted from them

A commitment stands where an oracle message was. A package says how a commitment is opened and
checked, and extracts its payload from what has been asked of its oracles, a hash in the main case
(`CommitmentPackage`).

A commitment is taken note of with what had been asked of the hash when it was first seen in a key,
and its payload is extracted from that (`Seen`, `Seen.note`). A commitment further in a key than
the first `messages` values, which no path of the interaction reaches, has the payload of an empty
log (`CommitmentPackage.payloadAt`). So the payload of a commitment never changes once a key holds
it, and a player gains nothing by asking the hash afterwards.

In the world of a game of commitments a player asks the hash and declares commitments
(`CommitmentPackage.extractionWorld`): the hash is asked and logged, and a declaration takes note of
a commitment at what has been asked.

A player that asks a hash and the cells at keys with commitments gives two players. The player of
the ideal game (`CommitmentPackage.toIdeal`), state restoration of the ideal interaction with the
commitment as salt, runs the given one, answers the hash by a world of its own and asks each cell at
the key with the payloads. The player of the game of commitments (`CommitmentPackage.toExtraction`)
passes the hash on, declares the commitments of each key and answers the cells from a table of its
own. The games themselves, and the bound of a compiled interaction by the two, are of the rules of
openings (`Demonstrandum.Theory.Opening.Games`, `Demonstrandum.Theory.Opening.Transfer`).

SKELETON: real. Owed: commitments with no extraction, which only bind: a construction for them runs
a player ahead to find a payload; a relation that itself asks an idealized operation (a claim about
a hash), where the relations here are over values alone.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Opening Claim : Type}

/-- A commitment package for oracle messages, with an opening of one message. -/
structure CommitmentPackage {ι : Type} (hash : OracleSpec.{0, 0} ι) (Plain Label : Type)
    (Position Reply Com Payload : Label → Type) (Opening : Type) where
  /-- The opening as a value that is heard. -/
  opening : Plain → Option Opening
  /-- The table of an opening against the commitments heard. -/
  check : Handles Label Com → Opening →
    OptionT (OracleComp hash) ((label : Label) → Com label → Position label → Option (Reply label))
  /-- The payload of a commitment, from what has been asked of the hash. -/
  extract : (label : Label) → Com label → QueryLog hash → Payload label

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

namespace CommitmentPackage

variable (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening)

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

end Resolve

/-- The state of the hash in a game of commitments: the world's own, what has been asked, and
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

/-- The note that the hash's state takes of a key: the commitments among its first
`messages` values, at what has been asked so far. -/
def notes (messages : Nat) (key : Claim × List (Heard Plain Label Com))
    (state : Trace τ hash Label Com) : Trace τ hash Label Com :=
  (state.1, state.2.1, state.2.2.note state.2.1 (Heard.handles (key.2.take messages)))


/-- The declaration of a commitment in a game of commitments. -/
abbrev Declares (Label : Type) (Com : Label → Type) : OracleSpec ((label : Label) × Com label) :=
  fun _ => Unit

/-- The class of the declarations of commitments. -/
def declared : Key := key% "declared"

/-- The world of a game of commitments: a draw is passed on, the hash is asked of the world
and logged, and a declaration takes note of a commitment at what has been asked. -/
def extractionWorld (world : QueryImpl hash (StateT τ ProbComp)) :
    QueryImpl.Stateful unifSpec (unifSpec + (hash + Declares Label Com))
      (Trace τ hash Label Com) :=
  ⟨fun
    | .inl asked => liftM (unifSpec.query asked)
    | .inr (.inl asked) => logged world asked
    | .inr (.inr entry) => modify fun state =>
      (state.1, state.2.1, state.2.2.note state.2.1 [entry])⟩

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

/-- The handler of the construction to the game of commitments: the hash is passed on, the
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

/-- The constructed player of the game of commitments: the given player under the handler,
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

/-- What the constructed player of the game of commitments asks: the hash as the given
player does, and the commitments among the first values of each key. -/
def extractionCounts (messages : Nat) (budget : Budget) : Budget := fun counted =>
  budget counted + if counted = declared then budget cells * messages else 0

end Games

end CommitmentPackage

end

end Demonstrandum
