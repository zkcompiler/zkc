module

public import Demonstrandum.Theory.Interaction.Paths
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

In the other direction, a path gives its stream (`stream_of_path`): where a hearing ends along a
path, and every coin of the path is the draw at the seed of the values heard before it, at its
index in its block, the stream over the frames of the path's values returns the path and the
end. The block open after a path is `blockOf`.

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

/-! ## From a path to its stream -/

omit [DecidableEq CoinType] in
/-- The block open after a path, at seeds: none where no coin follows the last value heard, and
otherwise the seed of the values heard with the index of the next coin. -/
def blockOf (seeds : List Message → Seed) (done : Path Message CoinType Coin) :
    Option (Seed × Nat) :=
  if Path.coinsSince done = 0 then none
  else some (seeds (Path.messages done), Path.coinsSince done)

omit [DecidableEq CoinType] in
/-- The block that a coin after a path is drawn from: the seed of the values heard, at the count
of the coins since the last of them. -/
theorem openedAt_blockOf (seeds : List Message → Seed) (done : Path Message CoinType Coin) :
    openedAt seeds (Path.messages done) (blockOf seeds done) =
      (seeds (Path.messages done), Path.coinsSince done) := by
  unfold blockOf
  split
  · rename_i zero
    rw [zero]
    rfl
  · rfl

omit [DecidableEq CoinType] in
/-- No block is open after a value heard. -/
theorem blockOf_heard (seeds : List Message → Seed) (done : Path Message CoinType Coin)
    (message : Message) : blockOf seeds (done ++ [.heard message]) = none := by
  simp only [blockOf, Path.coinsSince_heard, ↓reduceIte]

omit [DecidableEq CoinType] in
/-- After a coin the block of the values heard is open, at one index more. -/
theorem blockOf_coin (seeds : List Message → Seed) (done : Path Message CoinType Coin)
    (type : CoinType) (value : Coin type) :
    blockOf seeds (done ++ [.coin type value]) =
      some (seeds (Path.messages done), Path.coinsSince done + 1) := by
  simp [blockOf, Path.coinsSince_coin, Path.messages_append]

/-- **The stream of a path's frames returns the path**: where a hearing ends along a path and
every coin of the path is the draw at the seed of the values heard before it, at its index in
its block, the stream of the hearing over the frames of the path's values, from seeds given at
once, returns the path and the end. -/
theorem stream_of_path_from
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (F : Frames Message)
    (path : Path Message CoinType Coin) :
    ∀ (hearing : Hearing Message CoinType Coin Transcript) (done : Path Message CoinType Coin)
      (transcript : Transcript), hearing.advance path = some (.done transcript) →
      (∀ more type value rest, path = more ++ .coin type value :: rest →
        draw (Path.coinsSince (done ++ more)) type (seeds (Path.messages (done ++ more))) =
          some value) →
      stream (m := Id) draw seeds F.next hearing (Path.messages done) (blockOf seeds done)
        (F.write (Path.messages path)) = some (path, transcript) := by
  induction path with
  | nil =>
    intro hearing done transcript reached _
    have same : some hearing = some (Hearing.done transcript) :=
      (Hearing.advance.eq_1 hearing).symm.trans reached
    cases Option.some.inj same
    rfl
  | cons step rest ih =>
    intro hearing done transcript reached hits
    cases step with
    | heard message =>
      cases hearing with
      | hear next =>
        have later := ih (next message) (done ++ [.heard message]) transcript reached
          fun more type value tail split => by
            have hit := hits (.heard message :: more) type value tail (by rw [split]; rfl)
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hit
        rw [Path.messages_append, blockOf_heard] at later
        rw [stream_hear_id]
        change (match F.next (F.frame message ++ F.write (Path.messages rest)) with
          | none => none
          | some (message, rest) => _) = _
        rw [F.readsBack]
        exact congrArg (Option.map fun read => (.heard message :: read.1, read.2)) later
      | done _ => cases reached
      | reject => cases reached
      | coin _ _ => cases reached
    | coin type value =>
      cases hearing with
      | coin kind next =>
        rw [Hearing.advance] at reached
        split at reached
        · rename_i same
          subst same
          have later := ih (next value) (done ++ [.coin type value]) transcript reached
            fun more kind coin tail split => by
              have hit := hits (.coin type value :: more) kind coin tail (by rw [split]; rfl)
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using hit
          rw [Path.messages_append, blockOf_coin] at later
          have first := hits [] type value rest rfl
          rw [List.append_nil] at first
          rw [stream_coin_id, openedAt_blockOf]
          dsimp only
          rw [first]
          simp only [Path.messages_coin, Path.messages_nil, List.append_nil] at later ⊢
          exact congrArg (Option.map fun read => (.coin type value :: read.1, read.2)) later
        · cases reached
      | done _ => cases reached
      | reject => cases reached
      | hear _ => cases reached

/-- The stream of a path's frames from the start. -/
theorem stream_of_path
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (F : Frames Message)
    (hearing : Hearing Message CoinType Coin Transcript) (path : Path Message CoinType Coin)
    (transcript : Transcript) (reached : hearing.advance path = some (.done transcript))
    (hits : ∀ more type value rest, path = more ++ .coin type value :: rest →
      draw (Path.coinsSince more) type (seeds (Path.messages more)) = some value) :
    stream (m := Id) draw seeds F.next hearing [] none (F.write (Path.messages path)) =
      some (path, transcript) :=
  stream_of_path_from draw seeds F path hearing [] transcript reached hits

end Demonstrandum

end
