module

public import Demonstrandum.Theory.Provider.HashedKept
public import Demonstrandum.Theory.Provider.Referee
public import Demonstrandum.Theory.Provider.Blocks

/-!
# The replay of a process that draws no coin, and the log of a root noted

A property of every transcript of a hearing process is `Hearing.EndsWith`; it passes a sequence of
two processes and a change of the transcripts. The replay of a process that draws no coin is a
value: it reads no cell, and a transcript that it finds has every property of the process's
transcripts (`replay_of_blocksAtMost_zero`).

A root that a note takes has its log among the roots noted
(`Hashed.Checking.seen_logOf_note_mem`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The transcripts of a hearing process, and the replay of one that draws no coin -/

section Transcripts

variable {Message CoinType : Type} {Coin : CoinType → Type} {α β Seed : Type}

/-- Every transcript of a hearing process has a property. -/
def Hearing.EndsWith (holds : α → Prop) : Hearing Message CoinType Coin α → Prop
  | .done transcript => holds transcript
  | .reject => True
  | .hear next => ∀ value, Hearing.EndsWith holds (next value)
  | .coin _ next => ∀ value, Hearing.EndsWith holds (next value)

/-- A process followed at each of its transcripts by another: every transcript of the two in
sequence has a property that every transcript of the second has. -/
theorem Hearing.EndsWith.bind {holds : α → Prop} {later : β → Prop}
    {hearing : Hearing Message CoinType Coin α} {next : α → Hearing Message CoinType Coin β}
    (ends : hearing.EndsWith holds)
    (each : ∀ transcript, holds transcript → (next transcript).EndsWith later) :
    (hearing.bind next).EndsWith later := by
  induction hearing with
  | done transcript => exact each transcript ends
  | reject => trivial
  | coin type after step => exact fun value => step value (ends value)
  | hear after step => exact fun value => step value (ends value)

/-- A process with its transcripts changed: every transcript has a property that the change
gives. -/
theorem Hearing.EndsWith.map {holds : α → Prop} {later : β → Prop}
    {hearing : Hearing Message CoinType Coin α} {change : α → β}
    (ends : hearing.EndsWith holds)
    (each : ∀ transcript, holds transcript → later (change transcript)) :
    (hearing.map change).EndsWith later := by
  rw [Hearing.map_eq_bind]
  exact ends.bind each

/-- **The replay of a process that draws no coin is a value.** It reads no cell, and a
transcript that it finds has every property of the process's transcripts. -/
theorem replay_of_blocksAtMost_zero {m : Type → Type} [Monad m] [LawfulMonad m]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    {hearing : Hearing Message CoinType Coin α} {holds : α → Prop}
    (coinless : hearing.blocksAtMost 0) (ends : hearing.EndsWith holds)
    (before heard : List Message) :
    ∃ found, replay draw cell hearing before heard = pure found ∧
      ∀ ended, found = some ended → holds ended.2 := by
  induction heard generalizing hearing before with
  | nil =>
    cases hearing with
    | done transcript =>
      refine ⟨_, replay_done_nil draw cell transcript before, ?_⟩
      rintro _ ⟨⟩
      exact ends
    | reject => exact ⟨none, replay_reject draw cell before [], by simp⟩
    | coin => exact coinless.elim
    | hear next => exact ⟨none, replay_hear_nil draw cell next before, by simp⟩
  | cons value rest step =>
    cases hearing with
    | done transcript =>
      exact ⟨none, replay_done_cons draw cell transcript before value rest, by simp⟩
    | reject => exact ⟨none, replay_reject draw cell before (value :: rest), by simp⟩
    | coin => exact coinless.elim
    | hear next =>
      obtain ⟨found, same, ended⟩ := step (coinless value) (ends value) (before ++ [value])
      rw [replay_hear_cons, same, map_pure]
      refine ⟨_, rfl, ?_⟩
      rintro result isSome
      obtain ⟨inner, wasSome, rfl⟩ := Option.map_eq_some_iff.mp isSome
      exact ended inner wasSome

end Transcripts

namespace Hashed

namespace Checking

variable {Query Digest Label : Type} [DecidableEq Digest] [DecidableEq Label]

/-- A handle noted has its log among the roots noted. -/
theorem seen_logOf_note_mem (log : QueryLog (Query →ₒ Digest))
    (seen : Seen (Query →ₒ Digest) Label fun _ => Digest)
    (handles : Handles Label fun _ => Digest) {handle : (_ : Label) × Digest}
    (member : handle ∈ handles) :
    (handle, (seen.note log handles).logOf handle) ∈ seen.note log handles := by
  have found := Seen.lookup_note_of_mem log seen handles member
  rw [Seen.logOf, found, Option.getD_some]
  obtain ⟨earlier, later, split, _⟩ := List.lookup_eq_some_iff.mp found
  rw [split]
  exact List.mem_append_right _ List.mem_cons_self

end Checking

end Hashed

end

end Demonstrandum
