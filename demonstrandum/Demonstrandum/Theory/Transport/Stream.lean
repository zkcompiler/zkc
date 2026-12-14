module

public import Demonstrandum.Theory.Transport.Frames
public import Demonstrandum.Theory.StateRestoration

/-!
# Reading a proof as it is heard

A verifier of a non-interactive proof holds the bytes of what it would have heard. Where
its hearing hears a message it reads one frame off the front; at the first coin of a block
it asks one cell, the cell of the messages read so far, for a seed, and draws each coin of
the block from that seed by the coin's index in the block; where the hearing is done, bytes
left over are a rejection. This is `stream`: a reader that goes through the bytes once and
never looks ahead.

The theory's referee does something else: it is given the list of messages and replays the
hearing on it (`replay`). The two are the same computation on bytes that are the frames of
a list (`stream_write`), in any lawful monad of the cell, so with any state behind it. On
other bytes they differ: the reader asks cells for the frames before the first bad byte,
and the referee, given no list, asks none. A reader that first reads the whole proof as
frames, and reads as it hears only where that succeeds, is the replay of the parsed list on
every input (`Frames.guarded_eq`).

The equations are of computations and not of events, so they serve a statement about what
an honest proof does and one about distributions as well as one about what a player wins.

SKELETON: real for a format of frames. Owed: a format without frames, where each message is
read at the type that the hearing expects, which is the replay only on a player's winning
runs and is stated as such where it is built.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  {m : Type → Type} [Monad m]

/-- Reads bytes as a hearing hears them. At a heard message it reads one message off the
front and closes the block; at the first coin of a block it asks the cell of the messages
read so far for a seed; each coin of the block is drawn from that seed by its index; at the
end bytes left over are a rejection. The open block is its seed and the index of its next
coin. -/
def stream (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (next : List UInt8 → Option (Message × List UInt8)) :
    Hearing Message CoinType Coin Transcript → List Message → Option (Seed × Nat) →
      List UInt8 → m (Option (Path Message CoinType Coin × Transcript))
  | .done transcript, _, _, bytes => pure (if bytes = [] then some ([], transcript) else none)
  | .reject, _, _, _ => pure none
  | .hear after, before, _, bytes =>
    match next bytes with
    | none => pure none
    | some (message, rest) =>
      Option.map (fun read => (.heard message :: read.1, read.2)) <$>
        stream draw cell next (after message) (before ++ [message]) none rest
  | .coin type after, before, block, bytes => do
    let opened ← match block with
      | some opened => pure opened
      | none => (fun seed => (seed, 0)) <$> cell before
    match draw opened.2 type opened.1 with
    | none => pure none
    | some value =>
      Option.map (fun read => (.coin type value :: read.1, read.2)) <$>
        stream draw cell next (after value) before (some (opened.1, opened.2 + 1)) bytes

/-- What the replay does once the coins of a block are drawn, with the hearing after them
and the messages still to come. -/
def replayAfter (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (before : List Message)
    (coins : Path Message CoinType Coin) :
    Hearing Message CoinType Coin Transcript → List Message →
      m (Option (Path Message CoinType Coin × Transcript))
  | .done transcript, [] => pure (some (coins, transcript))
  | .hear after, message :: rest => do
    let tail ← replay draw cell (after message) (before ++ [message]) rest
    pure (tail.map fun (path, transcript) => (coins ++ .heard message :: path, transcript))
  | _, _ => pure none

theorem replay_eq_settle (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (hearing : Hearing Message CoinType Coin Transcript)
    (before messages : List Message) :
    replay draw cell hearing before messages = settle draw cell hearing before >>= fun settled =>
      match settled with
      | none => pure none
      | some (coins, after) => replayAfter draw cell before coins after messages := by
  cases messages with
  | nil =>
    simp only [replay]
    refine bind_congr fun settled => ?_
    rcases settled with _ | ⟨coins, _ | _ | _ | _⟩ <;> rfl
  | cons message rest =>
    simp only [replay]
    refine bind_congr fun settled => ?_
    rcases settled with _ | ⟨coins, _ | _ | _ | _⟩ <;> rfl

/-- The reader at a heard message: one message off the front, and the rest after it. -/
theorem stream_hear (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (next : List UInt8 → Option (Message × List UInt8))
    (after : Message → Hearing Message CoinType Coin Transcript) (before : List Message)
    (block : Option (Seed × Nat)) (bytes : List UInt8) :
    stream draw cell next (.hear after) before block bytes =
      match next bytes with
      | none => pure none
      | some (message, rest) =>
        Option.map (fun read => (.heard message :: read.1, read.2)) <$>
          stream draw cell next (after message) (before ++ [message]) none rest := by
  rw [stream]

variable [LawfulMonad m]

/-- The reader at a coin: the block open, or the one that the cell opens, and the coin drawn
at the block's next index. -/
theorem stream_coin (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (next : List UInt8 → Option (Message × List UInt8))
    (type : CoinType) (after : Coin type → Hearing Message CoinType Coin Transcript)
    (before : List Message) (block : Option (Seed × Nat)) (bytes : List UInt8) :
    stream draw cell next (.coin type after) before block bytes =
      (match block with
        | some opened => pure opened
        | none => (fun seed => (seed, 0)) <$> cell before) >>= fun opened =>
        match draw opened.2 type opened.1 with
        | none => pure none
        | some value =>
          Option.map (fun read => (.coin type value :: read.1, read.2)) <$>
            stream draw cell next (after value) before (some (opened.1, opened.2 + 1)) bytes := by
  rw [stream.eq_def]
  cases block <;> simp only [pure_bind]

theorem replayAfter_cons (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (before : List Message)
    (step : Path.Step Message CoinType Coin) (coins : Path Message CoinType Coin)
    (after : Hearing Message CoinType Coin Transcript) (messages : List Message) :
    replayAfter draw cell before (step :: coins) after messages =
      Option.map (fun read => (step :: read.1, read.2)) <$>
        replayAfter draw cell before coins after messages := by
  rcases after with _ | _ | _ | _ <;> rcases messages with _ | ⟨_, _⟩ <;>
    simp [replayAfter, Function.comp_def]

variable (F : Frames Message)

/-- On the frames of a list, reading as the hearing hears is the replay of the list; inside
an open block it is the rest of the block's draws and then what the replay does after
them. -/
theorem stream_write (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (hearing : Hearing Message CoinType Coin Transcript) :
    (∀ before messages, stream draw cell F.next hearing before none (F.write messages) =
      replay draw cell hearing before messages) ∧
    (∀ before seed index messages,
      stream draw cell F.next hearing before (some (seed, index)) (F.write messages) =
        match Hearing.blockFrom draw index hearing seed with
        | none => pure none
        | some (coins, after) => replayAfter draw cell before coins after messages) := by
  induction hearing with
  | done transcript =>
    have key : ∀ before block messages,
        stream draw cell F.next (.done transcript) before block (F.write messages) =
          replayAfter draw cell before [] (.done transcript) messages := by
      intro before block messages
      cases messages with
      | nil => simp [stream, replayAfter, Frames.write]
      | cons message rest =>
        have written : F.write (message :: rest) ≠ [] := by
          simp [Frames.write, F.nonempty message]
        simp [stream, replayAfter, written]
    refine ⟨fun before messages => ?_, fun before seed index messages => ?_⟩
    · rw [replay_eq_settle, key]; simp [settle]
    · rw [key]; rfl
  | reject =>
    have key : ∀ before block messages,
        stream draw cell F.next (.reject : Hearing Message CoinType Coin Transcript) before block
          (F.write messages) = replayAfter draw cell before [] .reject messages := by
      intro before block messages; cases messages <;> rfl
    refine ⟨fun before messages => ?_, fun before seed index messages => ?_⟩
    · rw [replay_eq_settle, key]; simp [settle]
    · rw [key]; rfl
  | hear after ih =>
    have key : ∀ before block messages,
        stream draw cell F.next (.hear after) before block (F.write messages) =
          replayAfter draw cell before [] (.hear after) messages := by
      intro before block messages
      cases messages with
      | nil => simp [stream, replayAfter, Frames.write, F.next_nil]
      | cons message rest =>
        simp only [stream, Frames.write, F.readsBack, replayAfter, (ih message).1,
          List.nil_append, map_eq_bind_pure_comp]
        rfl
    refine ⟨fun before messages => ?_, fun before seed index messages => ?_⟩
    · rw [replay_eq_settle, key]; simp [settle]
    · rw [key]; rfl
  | coin type after ih =>
    have opened : ∀ before seed index messages,
        stream draw cell F.next (.coin type after) before (some (seed, index))
            (F.write messages) =
          match Hearing.blockFrom draw index (.coin type after) seed with
          | none => pure none
          | some (coins, rest) => replayAfter draw cell before coins rest messages := by
      intro before seed index messages
      simp only [stream, pure_bind, Hearing.blockFrom]
      cases draw index type seed with
      | none => rfl
      | some value =>
        simp only [(ih value).2]
        cases Hearing.blockFrom draw (index + 1) (after value) seed with
        | none => simp
        | some block =>
          obtain ⟨coins, rest⟩ := block
          simp [replayAfter_cons]
    refine ⟨fun before messages => ?_, opened⟩
    rw [replay_eq_settle]
    simp only [stream, settle, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
      pure_bind]
    refine bind_congr fun seed => ?_
    have block := opened before seed 0 messages
    simp only [stream, pure_bind, map_eq_bind_pure_comp] at block
    rw [block]

/-- Reads the whole proof as frames first, and reads it as the hearing hears only where
that succeeds: bytes that are not frames from end to end ask no cell. -/
def Frames.guarded (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (hearing : Hearing Message CoinType Coin Transcript)
    (bytes : List UInt8) : m (Option (Path Message CoinType Coin × Transcript)) :=
  match F.parse bytes with
  | none => pure none
  | some _ => stream draw cell F.next hearing [] none bytes

/-- On every input the guarded reader is the replay of the parsed list, and nothing where
the bytes are not frames. -/
theorem Frames.guarded_eq (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (hearing : Hearing Message CoinType Coin Transcript)
    (bytes : List UInt8) :
    F.guarded draw cell hearing bytes =
      match F.parse bytes with
      | none => pure none
      | some heard => replay draw cell hearing [] heard := by
  unfold Frames.guarded
  cases parsed : F.parse bytes with
  | none => rfl
  | some heard =>
    simp only
    rw [← F.write_of_parse parsed, (stream_write F draw cell hearing).1]

end

end Demonstrandum
