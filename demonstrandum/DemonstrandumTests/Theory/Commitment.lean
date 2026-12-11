module

public import Demonstrandum.Theory.Commitment.Route
public import Demonstrandum.Theory.Oracle.Salt
public import Demonstrandum.Theory.StateRestoration.Bound

/-! Oracle messages and a commitment package, on an interaction that hears one oracle
message of two items, says a bit and asks the item at the bit: the interaction at payloads
from the one at names, the compiled interaction, the payload of a commitment by the log at
which it was first seen, the keys that the built player of the ideal game asks, what the
built player of the game of the package declares and gives, the route at this interaction
and package, and the chain from a round-by-round record at payloads with no salt to a bound
of the non-interactive game, as one term. -/

namespace DemonstrandumTests.Theory.Commitment

open Demonstrandum Quod.Datum OracleSpec OracleComp

@[expose] public section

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
def package : CommitmentPackage toyHash (List Nat) Nat Fin (fun _ => Nat) Byte Items (List Nat)
    where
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

/-! ## What the built player of the game of the package asks and gives -/

/-- What a player of the game of a package did, in order. -/
inductive Event where
  | hashed (items : List Nat)
  | declared (label : Nat) (commitment : Fin 256)
  deriving DecidableEq

/-- A game of the package for a test: it keeps what was asked and declared, in order. -/
def records : QueryImpl (unifSpec + (toyHash + CommitmentPackage.Declares Nat Byte)) (StateM (List
    Event)) :=
  ⟨fun
    | .inl (bound : Nat) => (pure (0 : Fin (bound + 1)) : StateM (List Event) _)
    | .inr (.inl items) => modifyGet fun events => ((3 : Fin 256), events ++ [.hashed items])
    | .inr (.inr entry) => modifyGet fun events => ((), events ++ [.declared entry.1 entry.2])⟩

/-- What the built player gives, and what it asked and declared, for a player. -/
def builtRun (player : Unit → OracleComp Committed (Nat × List (Heard (List Nat) Nat Byte) × Unit)) :
    (Handles Nat Byte × Option (List Nat)) × List Event :=
  (simulateQ records (CommitmentPackage.toExtraction 2 player ())).run []

-- A commitment of a key is declared when the key is asked, before the hash is asked
-- afterwards; the hash is passed on; the output is the commitments heard and the opening.
example : builtRun (fun _ => do
    let _ ← cell [.oracle 2 3]
    let _ ← hashes [7, 9]
    pure (9, [.oracle 2 3, .plain [7, 9]], ())) =
      (([⟨2, 3⟩], some [7, 9]), [.declared 2 3, .hashed [7, 9]]) := by decide

-- A commitment that no key held is not declared by the built player: the referee of the
-- game notes it at its giving.
example : builtRun (fun _ => do
    let _ ← hashes [7, 9]
    pure (9, [.oracle 2 3, .plain [7, 9]], ())) =
      (([⟨2, 3⟩], some [7, 9]), [.hashed [7, 9]]) := by decide

-- Heard values that do not end with a plain value have no opening.
example : (builtRun fun _ => pure (9, [.oracle 2 3], ())).1 = ([], none) := by decide

-- Heard values beyond the first two, the number that every path of the interaction hears, are
-- no part of what the built player gives: it gives no more commitments than that number,
-- whatever the player gives.
example : (builtRun fun _ =>
    pure (9, [.oracle 2 3, .oracle 2 4, .oracle 2 5, .plain [7, 9]], ())).1 = ([⟨2, 3⟩], none) := by
  decide

/-! ## Who wins the game of the package

Under a hash that is drawn as it is asked, a player that hashes its items, gives the hash as
a commitment and the items as its opening has not won, whether it declares the commitment
after the hash or never: the payload behind a commitment that is only given is extracted
from all that the player asked. A player that declares a commitment before anything was
asked and opens it wins where the hash lets it: under a hash that answers 3 to everything. -/

/-- The hash drawn as it is asked. -/
noncomputable def drawn : QueryImpl toyHash (StateT toyHash.QueryCache ProbComp) :=
  toyHash.randomOracle

abbrev Declaring : OracleSpec (ℕ ⊕ (List Nat ⊕ ((label : Nat) × Byte label))) :=
  unifSpec + (toyHash + CommitmentPackage.Declares Nat Byte)

/-- It hashes the items, gives the hash as a commitment and the items as the opening, and
declares nothing. -/
def givesOnly : Unit → OracleComp Declaring (Handles Nat Byte × Option (List Nat)) := fun _ => do
  let commitment ← liftM (Declaring.query (Sum.inr (Sum.inl [7, 9])))
  pure ([⟨2, commitment⟩], some [7, 9])

/-- The same, declaring the commitment after the hash. -/
def declaresAfter : Unit → OracleComp Declaring (Handles Nat Byte × Option (List Nat)) :=
  fun _ => do
    let commitment ← liftM (Declaring.query (Sum.inr (Sum.inl [7, 9])))
    let _ ← liftM (Declaring.query (Sum.inr (Sum.inr ⟨2, commitment⟩)))
    pure ([⟨2, commitment⟩], some [7, 9])

/-- It declares the commitment 3 before anything is asked, and opens it. -/
def declaresFirst : Unit → OracleComp Declaring (Handles Nat Byte × Option (List Nat)) :=
  fun _ => do
    let _ ← liftM (Declaring.query (Sum.inr (Sum.inr ⟨2, (3 : Fin 256)⟩)))
    pure ([⟨2, 3⟩], some [7, 9])

/-- A hash that answers 3 to everything, over the state of the drawn one. -/
def constant : QueryImpl toyHash (StateT toyHash.QueryCache ProbComp) := ⟨fun _ => pure 3⟩

example : (package.extraction 2 read drawn ∅ []).advantage givesOnly = 0 := by
  simp only [CommitmentPackage.extraction, CommitmentPackage.extractionWorld, Game.search, play,
      givesOnly, tsub_zero]
  simp [StateT.run'_eq, StateT.run_bind, drawn, CommitmentPackage.logged, package,
    Seen.logOf, Seen.note, read, simulateQ_bind, QueryCache.cacheQuery]

example : (package.extraction 2 read drawn ∅ []).advantage declaresAfter = 0 := by
  simp only [CommitmentPackage.extraction, CommitmentPackage.extractionWorld, Game.search, play, declaresAfter, tsub_zero]
  simp [StateT.run'_eq, StateT.run_bind, drawn, CommitmentPackage.logged, package,
    Seen.logOf, Seen.note, read, simulateQ_bind, QueryCache.cacheQuery]

example : (package.extraction 2 read constant ∅ []).advantage declaresFirst = 1 := by
  simp only [CommitmentPackage.extraction, CommitmentPackage.extractionWorld, Game.search, play, declaresFirst, tsub_zero]
  simp [StateT.run'_eq, StateT.run_bind, constant, CommitmentPackage.logged, package,
    Seen.logOf, Seen.note, read, simulateQ_bind]

/-! ## The route at the interaction and the package above -/

/-- A drawing whose seed gives no coin. -/
noncomputable def refuses : Drawing Unit fun _ => Bool where
  Seed := Bool
  draw := fun _ _ _ => none
  ratio := 0
  within := fun block starts event => by
    cases block with
    | coin type next =>
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun seed _ drawn => ?_)
        (by simp)
      obtain ⟨coins, after, found, _⟩ := drawn
      simp [Hearing.blockFrom] at found
    | done _ | reject | hear _ => simp [Hearing.atCoin] at starts

/-- No path of the compiled interaction hears more than two values. -/
theorem heardTwo (claim : Nat) : ((package.compile names).hearing claim).heardAtMost 2 := by
  intro message
  cases message with
  | plain value => simp [Heard.named, Hearing.positioned, Hearing.bind, Hearing.heardAtMost]
  | oracle label handle =>
    by_cases two : label = 2
    · simp [Heard.named, Hearing.positioned, Hearing.bind, Hearing.heardAtMost, two]
      constructor <;> intro opening <;> cases opening <;> simp [Hearing.heardAtMost]
    · simp [Heard.named, Hearing.positioned, Hearing.bind, Hearing.heardAtMost, two]

/-- No path of the ideal interaction has more than one block. -/
theorem oneBlock (claim : Nat) : ((names.ideal Byte read).hearing claim).blocksAtMost 1 := by
  intro message
  cases message with
  | plain value => simp [Heard.named, Hearing.positioned, Hearing.blocksAtMost]
  | oracle label handle =>
    by_cases two : label = 2 <;>
      simp [Heard.named, Hearing.positioned, Hearing.blocksAtMost, Hearing.blocksInside, two]

/-- Soundness: the witness is a unit, and no claim has one. -/
def never : Nat → Unit → Prop := fun _ _ => False

/-- A line that writes a claim and heard values as they are. -/
def asItIs : Line Nat (Heard (List Nat) Nat Byte) (Nat × List (Heard (List Nat) Nat Byte)) where
  write := id
  read := some
  read_write := fun _ => rfl
  write_read := fun _ _ read => (Option.some.inj read).symm

-- The route of the package from the non-interactive game of the interaction, with its two
-- targets.
noncomputable example :
    Route (package.nonInteractive names asItIs refuses 2 answersThree () [] never
      (fun _ (_ : Unit) => True) fun _ _ _ _ => none)
      [package.ideal names refuses read never (fun _ (_ : Unit) => True) fun _ _ _ _ => none,
        package.extraction 2 read answersThree () []] :=
  package.directRoute names asItIs refuses 2 heardTwo read answersThree () [] _ _ _

-- With a round-by-round record of the ideal interaction with no salt, which is the one
-- hypothesis left here, the ideal game is discharged and the game of the package stays.
noncomputable example
    (back : Backward (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit (fun _ => Bool) Nat
      Unit Unit Unit Unit)
    (sound : RoundByRound (names.ideal (fun _ => Unit) read) never (fun _ (_ : Unit) => True) back
      fun _ _ => 1 / 2) :
    Route (package.nonInteractive names asItIs refuses 2 answersThree () [] never
      (fun _ (_ : Unit) => True) (back.comap Heard.unsalted).extract)
      [package.extraction 2 read answersThree () []] :=
  (package.directRoute names asItIs refuses 2 heardTwo read answersThree () [] _ _ _).discharge
    ((sound.salted Byte).stateRestoration refuses 1 oneBlock (1 / 2) fun _ _ => le_rfl)

-- At a salt, the predicate of the record reads the path with the salts left out.
example
    (back : Backward (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit (fun _ => Bool) Nat
      Unit Unit Unit Unit)
    (sound : RoundByRound (names.ideal (fun _ => Unit) read) never (fun _ (_ : Unit) => True) back
      fun _ _ => 1 / 2) :
    (sound.salted Byte).holds 9 [.heard (.oracle 2 (3, [7, 9])), .coin () true] () ↔
      sound.holds 9 [.heard (.oracle 2 ((), [7, 9])), .coin () true] () :=
  Iff.rfl

/-! ## The chain, as one term -/

section Chain

variable {ι τ Plain Label CoinType Bytes : Type} {hash : OracleSpec.{0, 0} ι}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output Witness OutputWitness Candidate : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [DecidableEq CoinType]
  [DecidableEq Bytes] [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- From the lemma of a protocol, at payloads with no salt, to a bound of the non-interactive
game of a package and a line, where the game of the package has a bound: no target is
left. -/
noncomputable example (package : CommitmentPackage hash Plain Label Position Reply Com Payload
    Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (back : Backward (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin Claim
      Output Witness OutputWitness Candidate)
    (error : Claim → Path (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin →
      ENNReal)
    (sound : RoundByRound (names.ideal (fun _ => Unit) read) relationIn relationOut back error)
    (blocks : Nat) (blocksAtMost : ∀ claim, ((names.ideal Com read).hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest)
    (loss : Budget → ENNReal) (binds : (package.extraction messages read world start classes).bounded loss) :
    Route (package.nonInteractive names line drawing messages world start classes relationIn
      relationOut (back.comap Heard.unsalted).extract) [] :=
  ((package.directRoute names line drawing messages atMost read world start classes relationIn
    relationOut _).discharge
      ((sound.salted Com).stateRestoration drawing blocks blocksAtMost largest
        fun claim _ => below claim _)).discharge binds

/-- The same where no bound of the game of the package is given: it stays as the one target,
an assumption of the statement. -/
noncomputable example (package : CommitmentPackage hash Plain Label Position Reply Com Payload
    Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (back : Backward (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin Claim
      Output Witness OutputWitness Candidate)
    (error : Claim → Path (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin →
      ENNReal)
    (sound : RoundByRound (names.ideal (fun _ => Unit) read) relationIn relationOut back error)
    (blocks : Nat) (blocksAtMost : ∀ claim, ((names.ideal Com read).hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    Route (package.nonInteractive names line drawing messages world start classes relationIn
      relationOut (back.comap Heard.unsalted).extract)
      [package.extraction messages read world start classes] :=
  (package.directRoute names line drawing messages atMost read world start classes relationIn
    relationOut _).discharge
      ((sound.salted Com).stateRestoration drawing blocks blocksAtMost largest
        fun claim _ => below claim _)

end Chain

end

end DemonstrandumTests.Theory.Commitment
