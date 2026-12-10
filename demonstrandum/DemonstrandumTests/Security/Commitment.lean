module

import Demonstrandum.Security.Commitment
import Demonstrandum.Security.StateRestoration

/-! Oracle messages and a commitment package, on an interaction that hears one oracle
message of two items, says a bit and asks the item at the bit: the interaction at payloads
from the one at names, the compiled interaction, the payload of a commitment by the log at
which it was first seen, the keys that the built player of the ideal game asks, and the
chain from a round-by-round record to a bound of the committed game, as one term. -/

namespace DemonstrandumTests.Security.Commitment

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## The interaction at names, and at payloads -/

/-- An oracle message of two items is heard and a bit is said; the decision asks the item at
the bit and accepts where it is the claim. -/
def names : NamedInteraction (List Nat) Nat Unit (fun _ => Bool) Fin (fun _ => Nat) Nat
    (Nat × Bool) Unit where
  hearing := fun _ => .hear fun
    | .oracle label name => if label = 2 then .coin () fun bit => .done (name, bit) else .reject
    | .plain _ => .reject
  decision := fun claim view => do
    let reply : Nat ← OptionT.lift (liftM ((Queries Nat (Name Nat) Fin fun _ => Nat).query
      ⟨2, view.1, if view.2 then 1 else 0⟩))
    if reply = claim then pure () else failure

/-- A payload is a list of items, read at a position. -/
abbrev Items : Nat → Type := fun _ => List Nat

def read : (label : Nat) → Items label → Fin label → Nat := fun _ items position =>
  items.getD position.val 0

/-- The transcript at the end of a hearing process after the values heard and the bits said,
in order; none where they are no full path of it. -/
def ended {Message Transcript : Type} :
    Hearing Message Unit (fun _ => Bool) Transcript → List (Message ⊕ Bool) → Option Transcript
  | .done transcript, [] => some transcript
  | .hear next, .inl message :: rest => ended (next message) rest
  | .coin () next, .inr bit :: rest => ended (next bit) rest
  | _, _ => none

-- At payloads, the program is given the position of the handle as its name, and the handle
-- is kept.
example : ended ((names.over (Salted (fun _ => Unit) Items)).hearing 9)
    [.inl (.oracle 2 ((), [7, 9])), .inr true] = some ((0, true), [⟨2, ((), [7, 9])⟩]) := rfl

-- An oracle message of another label is a rejection by the program.
example : ended ((names.over (Salted (fun _ => Unit) Items)).hearing 9)
    [.inl (.oracle 3 ((), [7, 9, 1])), .inr true] = none := rfl

-- The decision reads the payload: the item at the bit is the claim, or it is not.
example : (names.ideal (fun _ => Unit) read).accepts 9 ((0, true), [⟨2, ((), [7, 9])⟩]) () := rfl

example : ¬ (names.ideal (fun _ => Unit) read).accepts 9 ((0, false), [⟨2, ((), [7, 9])⟩]) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- A name that no handle has is a rejection.
example : ¬ (names.ideal (fun _ => Unit) read).accepts 9 ((1, true), [⟨2, ((), [7, 9])⟩]) () := by
  show ¬ (none : Option Unit) = some ()
  decide

/-! ## A package -/

/-- A hash of lists of items to a byte. -/
abbrev toyHash : OracleSpec.{0, 0} (List Nat) := fun _ => Fin 256

abbrev Byte : Nat → Type := fun _ => Fin 256

/-- A commitment is the hash of the items, opened by the items. The payload of a commitment
is what was asked with it as the reply. -/
def package : Package toyHash (List Nat) Nat Fin (fun _ => Nat) Byte Items (List Nat) where
  opening := some
  check := fun commitments opening =>
    match commitments with
    | [⟨_, commitment⟩] => do
      let hashed ← OptionT.lift (liftM (toyHash.query opening))
      if hashed = commitment then
        pure fun _ asked position =>
          if asked.val = commitment.val then some (opening.getD position.val 0) else none
      else failure
    | _ => failure
  extract := fun _ commitment log =>
    match log.find? fun entry => decide (entry.2 = commitment) with
    | some entry => entry.1
    | none => []

-- The compiled interaction hears a commitment where the handle was, and the opening last.
example : ended ((package.compile names).hearing 9)
    [.inl (.oracle 2 (3 : Fin 256)), .inr true, .inl (.plain [7, 9])] =
      some (((0, true), [⟨2, (3 : Fin 256)⟩]), [7, 9]) := rfl

/-- The log after the items 7 and 9 were asked, with the reply 3. -/
def asked : QueryLog toyHash := [⟨[7, 9], (3 : Fin 256)⟩]

-- A commitment keeps the log at which it was first seen: seen before the hash was asked, it
-- has the payload of the empty log whatever is asked afterwards.
example : Seen.logOf (Seen.note (Seen.note ([] : Seen toyHash Nat Byte) [] [⟨2, 3⟩]) asked [⟨2, 3⟩])
    ⟨2, 3⟩ = [] := by decide

example : Seen.logOf (Seen.note ([] : Seen toyHash Nat Byte) asked [⟨2, 3⟩]) ⟨2, 3⟩ = asked := by
  decide

-- Among the first values a commitment is beside the payload of its log; further on, beside
-- the payload of the empty log.
example : package.resolve 1 (Seen.note ([] : Seen toyHash Nat Byte) asked [⟨2, 3⟩]) 0
    [.oracle 2 3, .oracle 2 3] = [.oracle 2 (3, [7, 9]), .oracle 2 (3, [])] := by decide

/-! ## The keys that the built player of the ideal game asks -/

/-- A hash that answers 3. -/
def answersThree : QueryImpl toyHash (StateT Unit ProbComp) := ⟨fun _ => pure 3⟩

abbrev Committed := (unifSpec + toyHash) + Cells Nat (Heard (List Nat) Nat Byte) Bool

abbrev IdealKey := Nat × List (Heard (List Nat) Nat (Salted Byte Items))

/-- An ideal game for a test: it keeps the keys asked. -/
def keeps : QueryImpl (unifSpec + Cells Nat (Heard (List Nat) Nat (Salted Byte Items)) Bool)
    (StateM (List IdealKey)) :=
  ⟨fun
    | .inl (bound : Nat) => (pure (0 : Fin (bound + 1)) : StateM (List IdealKey) _)
    | .inr key => modifyGet fun keys => (true, keys ++ [key])⟩

/-- The keys that the built player asks of the ideal game for what a player asks. -/
def keysAsked (player : OracleComp Committed Unit) : List IdealKey :=
  ((simulateQ keeps
    ((simulateQ (package.idealHandler 2 answersThree) player).run ((), [], []))).run []).2

def cell (heard : List (Heard (List Nat) Nat Byte)) : OracleComp Committed Bool :=
  liftM (Committed.query (.inr (9, heard)))

def hashes (items : List Nat) : OracleComp Committed (Fin 256) :=
  liftM (Committed.query (.inl (.inr items)))

-- A cell asked before the hash has the payload of the empty log, and has it again after the
-- hash was asked: the player's later queries change no key.
example : keysAsked (do
    let _ ← cell [.oracle 2 3]
    let _ ← hashes [7, 9]
    let _ ← cell [.oracle 2 3]
    pure ()) = [(9, [.oracle 2 (3, [])]), (9, [.oracle 2 (3, [])])] := by decide

-- A cell asked after the hash has the payload that the hash was asked with, at every place
-- of the commitment.
example : keysAsked (do
    let _ ← hashes [7, 9]
    let _ ← cell [.oracle 2 3, .plain [1], .oracle 2 3]
    pure ()) = [(9, [.oracle 2 (3, [7, 9]), .plain [1], .oracle 2 (3, [])])] := by decide

/-! ## The chain, as one term -/

section Chain

variable {ι τ Plain Label CoinType : Type} {hash : OracleSpec.{0, 0} ι} {Coin : CoinType → Type}
  {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output Witness OutputWitness Candidate : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [DecidableEq CoinType]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- From the lemma of a protocol, at payloads, to a bound of the committed game, where the
game of the package has a bound: no target is left. -/
noncomputable example (package : Package hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (back : Backward (Heard Plain Label (Salted Com Payload)) CoinType Coin Claim Output Witness
      OutputWitness Candidate)
    (error : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → ENNReal)
    (sound : RoundByRound (names.ideal Com read) relationIn relationOut back error)
    (blocks : Nat) (blocksAtMost : ∀ claim, ((names.ideal Com read).hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest)
    (loss : Budget → ENNReal) (binds : (package.extraction read world start classes).bounded loss) :
    Route (package.committed names drawing messages world start classes relationIn relationOut
      back.extract) [] :=
  ((package.route names drawing messages atMost read world start classes relationIn relationOut
    back.extract).discharge
      (sound.stateRestoration drawing blocks blocksAtMost largest below)).discharge binds

/-- The same where the game of the package has no bound: it stays as the one target. -/
noncomputable example (package : Package hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (back : Backward (Heard Plain Label (Salted Com Payload)) CoinType Coin Claim Output Witness
      OutputWitness Candidate)
    (error : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → ENNReal)
    (sound : RoundByRound (names.ideal Com read) relationIn relationOut back error)
    (blocks : Nat) (blocksAtMost : ∀ claim, ((names.ideal Com read).hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    Route (package.committed names drawing messages world start classes relationIn relationOut
      back.extract) [package.extraction read world start classes] :=
  (package.route names drawing messages atMost read world start classes relationIn relationOut
    back.extract).discharge (sound.stateRestoration drawing blocks blocksAtMost largest below)

end Chain

end DemonstrandumTests.Security.Commitment
