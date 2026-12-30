module

public import Demonstrandum.Theory.StateRestoration

/-!
# The line of a transcript

A non-interactive argument draws the coins of a block from a hash of what was heard so far.
What is hashed is the line: the claim and the values heard so far, written as one string.
The line is read back: a string that a line writes reads as what was written, and a string
that reads as something is the line of it. So two keys have two lines, and a hash of lines
is the table of state restoration under other names for its cells.

The non-interactive game is the game over the table of strings whose cell for a claim and
heard values is at their line. A player asks the hash at any string. The route to state
restoration has one target and no loss: its built player asks the cell of what a string
reads as, and answers a string that reads as nothing from a table of its own.

SKELETON: real for a line that is one random oracle on whole lines. Owed: a line that
absorbs piece by piece (a chain of hashes, a sponge), whose bound is by the structure of the
chain and not by one table; that the line's table and the hash of a commitment package are
apart, which is by a domain of each and is stated nowhere yet.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript Bytes : Type}

/-- The line of a transcript: a claim and heard values as one string, read back. -/
structure Line (Claim Message Bytes : Type) where
  write : Claim × List Message → Bytes
  read : Bytes → Option (Claim × List Message)
  read_write : ∀ key, read (write key) = some key
  write_read : ∀ bytes key, read bytes = some key → write key = bytes

/-- The non-interactive game of a line: the game over the table of strings, with the cell of
a claim and heard values at their line. The other oracles' state takes note of what a string
reads as. -/
noncomputable def nonInteractive [∀ type, SampleableType (Coin type)] [DecidableEq Bytes]
    (line : Line Claim Message Bytes) (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ := fun _ state => state) : Game :=
  stateRestorationAt line.write drawing hearing others world initial classes won
    fun bytes state =>
      match line.read bytes with
      | some key => noted key state
      | none => state

namespace Line

variable {κ : Type} {rest : OracleSpec.{0, 0} κ} {Seed : Type}

/-- The handler of the route of a line: a string that reads as a claim and heard values is
asked as their cell, and any other string is answered from a table of the built player's
own. -/
def handler [SampleableType Seed] [DecidableEq Bytes] (line : Line Claim Message Bytes) :
    QueryImpl ((unifSpec + rest) + Table Bytes Seed)
      (StateT (Table Bytes Seed).QueryCache
        (OracleComp ((unifSpec + rest) + Cells Claim Message Seed))) :=
  ⟨fun
    | .inl asked => liftM (((unifSpec + rest) + Cells Claim Message Seed).query (.inl asked))
    | .inr bytes =>
      match line.read bytes with
      | some key => liftM (((unifSpec + rest) + Cells Claim Message Seed).query (.inr key))
      | none => StateT.mk fun table =>
        liftComp (((Table Bytes Seed).randomOracle bytes).run table) _⟩

/-- The built player of state restoration: the given player under the handler. -/
def toStateRestoration [SampleableType Seed] [DecidableEq Bytes] (line : Line Claim Message Bytes)
    {Given : Type} (player : Unit → OracleComp ((unifSpec + rest) + Table Bytes Seed) Given) :
    Unit → OracleComp ((unifSpec + rest) + Cells Claim Message Seed) Given :=
  fun input => (simulateQ line.handler (player input)).run' ∅

end Line

open Classical in
/-- The line of keys written one-to-one: a string reads as the key whose line it is, and any
other string as none. -/
noncomputable def Line.ofInjective (write : Claim × List Message → Bytes)
    (canonical : Function.Injective write) : Line Claim Message Bytes where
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

end

end Demonstrandum
