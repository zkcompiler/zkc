module

public import Demonstrandum.Theory.Transport.Stream

/-!
# The stream at seeds given at once

The reader of a proof asks one cell for a seed at the first coin of each block
(`Demonstrandum.stream`). Where the cells are a function given at once, the seed of every list of
messages is known before the reader starts, and the reader is a computation with no cell at all.

`openedAt` is the block that a coin is drawn from at such seeds: the open one, or the one that the
seed of the messages heard so far opens. At a coin the stream draws from that block and goes on
with the block's next index (`stream_coin_id`); at a message heard it reads one frame and goes on
with no block open (`stream_hear_id`).

What such a stream returns is a path of the hearing to its end (`stream_advance`). A second hearing
over the same messages and coins that ends along that path has the stream that returns the path
with the second's end (`stream_along`): so a reader of one hearing is a reader of every hearing
that its path is a path of.

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum

open OracleSpec OracleComp

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later Seed : Type}
  [DecidableEq CoinType]

/-- The block that a coin is drawn from: the open one, or the one that the seed of the messages
heard so far opens. -/
def openedAt (seeds : List Message → Seed) (before : List Message) :
    Option (Seed × Nat) → Seed × Nat
  | some opened => opened
  | none => (seeds before, 0)

omit [DecidableEq CoinType] in
/-- The stream at a coin, from seeds given at once. -/
theorem stream_coin_id (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (next : List UInt8 → Option (Message × List UInt8))
    (type : CoinType) (after : Coin type → Hearing Message CoinType Coin Transcript)
    (before : List Message) (block : Option (Seed × Nat)) (bytes : List UInt8) :
    stream (m := Id) draw seeds next (.coin type after) before block bytes =
      match draw (openedAt seeds before block).2 type (openedAt seeds before block).1 with
      | none => none
      | some value =>
        Option.map (fun read => (.coin type value :: read.1, read.2))
          (stream (m := Id) draw seeds next (after value) before
            (some ((openedAt seeds before block).1, (openedAt seeds before block).2 + 1))
            bytes) := by
  conv_lhs => unfold stream
  cases block with
  | none =>
    simp only [openedAt]
    cases drawn : draw 0 type (seeds before) with
    | none => exact (congrArg (fun d => (match d with
        | none => (none : Option (Path Message CoinType Coin × Transcript))
        | some value => Option.map (fun (read : Path Message CoinType Coin × Transcript) =>
            (Path.Step.coin type value :: read.1, read.2))
          (stream (m := Id) draw seeds next (after value) before (some (seeds before, 1)) bytes)))
        drawn)
    | some value => exact (congrArg (fun d => (match d with
        | none => (none : Option (Path Message CoinType Coin × Transcript))
        | some value => Option.map (fun (read : Path Message CoinType Coin × Transcript) =>
            (Path.Step.coin type value :: read.1, read.2))
          (stream (m := Id) draw seeds next (after value) before (some (seeds before, 1)) bytes)))
        drawn)
  | some opened =>
    simp only [openedAt]
    cases drawn : draw opened.2 type opened.1 with
    | none => exact (congrArg (fun d => (match d with
        | none => (none : Option (Path Message CoinType Coin × Transcript))
        | some value => Option.map (fun (read : Path Message CoinType Coin × Transcript) =>
            (Path.Step.coin type value :: read.1, read.2))
          (stream (m := Id) draw seeds next (after value) before
            (some (opened.1, opened.2 + 1)) bytes)))
        drawn)
    | some value => exact (congrArg (fun d => (match d with
        | none => (none : Option (Path Message CoinType Coin × Transcript))
        | some value => Option.map (fun (read : Path Message CoinType Coin × Transcript) =>
            (Path.Step.coin type value :: read.1, read.2))
          (stream (m := Id) draw seeds next (after value) before
            (some (opened.1, opened.2 + 1)) bytes)))
        drawn)

omit [DecidableEq CoinType] in
/-- The stream at a message heard, from seeds given at once. -/
theorem stream_hear_id (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (next : List UInt8 → Option (Message × List UInt8))
    (after : Message → Hearing Message CoinType Coin Transcript)
    (before : List Message) (block : Option (Seed × Nat)) (bytes : List UInt8) :
    stream (m := Id) draw seeds next (.hear after) before block bytes =
      match next bytes with
      | none => none
      | some (message, rest) =>
        Option.map (fun read => (.heard message :: read.1, read.2))
          (stream (m := Id) draw seeds next (after message) (before ++ [message]) none rest) := by
  rw [stream]
  cases next bytes <;> rfl

/-- **What a stream from seeds given at once returns is a path of the hearing to its end.** -/
theorem stream_advance (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (next : List UInt8 → Option (Message × List UInt8))
    (hearing : Hearing Message CoinType Coin Transcript) (before : List Message)
    (block : Option (Seed × Nat)) (bytes : List UInt8) (path : Path Message CoinType Coin)
    (transcript : Transcript)
    (found : stream (m := Id) draw seeds next hearing before block bytes =
      some (path, transcript)) :
    hearing.advance path = some (.done transcript) := by
  induction hearing generalizing before block bytes path with
  | done ended =>
    have read : (if bytes = [] then some ([], ended) else none) = some (path, transcript) := found
    split at read
    · cases read; rfl
    · cases read
  | reject => cases found
  | hear after ih =>
    rw [stream_hear_id] at found
    split at found
    · cases found
    · rename_i message rest _
      obtain ⟨⟨tail, ended⟩, inner, same⟩ := Option.map_eq_some_iff.mp found
      cases same
      exact ih message _ _ _ _ inner
  | coin type after ih =>
    rw [stream_coin_id] at found
    split at found
    · cases found
    · rename_i value _
      obtain ⟨⟨tail, ended⟩, inner, same⟩ := Option.map_eq_some_iff.mp found
      cases same
      rw [Hearing.advance, dite_eq_left rfl]
      exact ih value _ _ _ _ inner

/-- **A stream follows any hearing that its path is a path of**: where the stream of a hearing
from seeds given at once returns a path, and a second hearing over the same messages and coins
ends along that path, the stream of the second returns the path with the second's end. -/
theorem stream_along (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (next : List UInt8 → Option (Message × List UInt8))
    (first : Hearing Message CoinType Coin Transcript)
    (second : Hearing Message CoinType Coin Later) (before : List Message)
    (block : Option (Seed × Nat)) (bytes : List UInt8) (path : Path Message CoinType Coin)
    (transcript : Transcript) (later : Later)
    (found : stream (m := Id) draw seeds next first before block bytes = some (path, transcript))
    (reaches : second.advance path = some (.done later)) :
    stream (m := Id) draw seeds next second before block bytes = some (path, later) := by
  induction first generalizing second before block bytes path with
  | done ended =>
    have read : (if bytes = [] then some ([], ended) else none) = some (path, transcript) := found
    split at read
    · rename_i empty
      cases read
      have same : some second = some (Hearing.done later) :=
        (Hearing.advance.eq_1 second).symm.trans reaches
      cases Option.some.inj same
      subst empty
      rfl
    · cases read
  | reject => cases found
  | hear after ih =>
    rw [stream_hear_id] at found
    split at found
    · cases found
    · rename_i message rest heard
      obtain ⟨⟨tail, ended⟩, inner, same⟩ := Option.map_eq_some_iff.mp found
      cases same
      cases second with
      | hear other =>
        rw [stream_hear_id, heard]
        exact congrArg (Option.map _) (ih message (other message) _ _ _ _ inner reaches)
      | done _ => cases reaches
      | reject => cases reaches
      | coin _ _ => cases reaches
  | coin type after ih =>
    rw [stream_coin_id] at found
    split at found
    · cases found
    · rename_i value drawn
      obtain ⟨⟨tail, ended⟩, inner, same⟩ := Option.map_eq_some_iff.mp found
      cases same
      cases second with
      | coin kind other =>
        rw [Hearing.advance] at reaches
        split at reaches
        · rename_i same
          subst same
          rw [stream_coin_id, drawn]
          exact congrArg (Option.map _) (ih value (other value) _ _ _ _ inner reaches)
        · cases reaches
      | done _ => cases reaches
      | reject => cases reaches
      | hear _ => cases reaches

end Demonstrandum

end
