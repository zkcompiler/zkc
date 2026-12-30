module

public import Demonstrandum.Bridge.Line.Transport
public import Demonstrandum.Bridge.Program.Rejecting
public import Demonstrandum.Semantics.Checked.Effects
public import Demonstrandum.Statement.Execution
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Value
import Demonstrandum.Bridge.World.Worlds
import Demonstrandum.Theory.StateRestoration.Replay

/-!
# The reader of a line and the writer of a proof, as handlers of a program's operations

The theory of a line reads a proof as a hearing hears it (`stream`): one chunk off the front of
the bytes at each value heard, and the coins of a block from the seed of one cell, asked at the
chunks heard before the block. Here the same reader is a handler of the operations of a
program, with a state of the theory (`lineReader`): `receive` reads the next chunk at the type of
the node, `coin` opens a block with the cell and draws the coin from the seed, a chunk that is
missing or does not read and a coin that is missed are rejections, and every other operation and
every end is passed on. Its state is the chunks heard, the open block and the bytes left. It is
the theory's side of the law of the package of a line.

The reader meets the theory by fusion with the stream of the hearing (`reader_stream`): a
program that asks only `receive` and `coin`, run under the reader and with bytes left read as a
rejection, is the stream over the program's strict hearing, ended where the stream gives no
transcript by a rejection. The equation is of processes, so the cells asked are on both sides,
in order. The strict hearing reads every end of the program with no result as a rejection, and
the run of code does not: the equation is of the two processes with their ends read as
rejections (`rejecting`), which is what every observation of acceptance reads of them, and it
asks nothing of how the program ends.

The stream is generic in the monad of its cell. On frames it is the replay of the messages
parsed, and run against a world that answers each cell as some computation with a state of its
own answers it, the replay with the cell in code is the replay with that computation, with every
state carried (`run_replay`).

The writer of a proof (`lineWriter`) is the same form on the side of the prover: `send` appends
the chunk of the value to what was said, and `getCoin` opens a block with the cell at what was
said and hears the coin from the seed. The bytes of a proof are the frames of what was said.

SKELETON: real. The law of the line's package of the sender, in the form of the reader's, is
proved where the package is (`QuodLibrary.Transport.senderInstance_process`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The state of the reader of a line: the chunks heard, the open block with its seed and the
index of its next coin, and the bytes of the proof not read yet. -/
structure ReaderState (Seed : Type) where
  before : List (List UInt8)
  block : Option (Seed × Nat)
  rest : List UInt8

/-- The coin of a node's type from a seed, by a draw of the coin types; none at a type that is
no coin type. -/
def drawAt {Seed : Type}
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (index : Nat) (type : GroundTy) (seed : Seed) : Option (El I.carrier type) :=
  if coin : GroundTy.isCoin vocabulary.coinType type = true then draw index ⟨type, coin⟩ seed
  else none

/-- The block of coins open at a state, or the one that the cell opens at the chunks heard. -/
def openBlock {Seed : Type} {m : Type → Type} [Monad m] (cell : List (List UInt8) → m Seed)
    (before : List (List UInt8)) : Option (Seed × Nat) → m (Seed × Nat)
  | some opened => pure opened
  | none => (fun seed => (seed, 0)) <$> cell before

/-- The reader of a line, a handler of a program's operations in the program's monad: `receive`
reads the next chunk at the node's type and closes the block; `coin` opens a block with the
cell at the chunks heard and draws the coin of the node's type at the block's next index; a
chunk that is missing or does not read and a coin that is missed are rejections; every other
operation and every end is passed on. -/
def lineReader {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) :
    QueryImpl (signature I) (StateT (ReaderState Seed) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun state =>
      if operation.declaration.key = Core.receive.key then
        match chunkFrames.next state.rest with
        | none => exit .reject
        | some (chunk, rest) =>
          match chunkReader I profile operation.reply chunk with
          | none => exit .reject
          | some value => pure (value, ⟨state.before ++ [chunk], none, rest⟩)
      else if operation.declaration.key = Core.coin.key then do
        let opened ← openBlock cell state.before state.block
        match drawAt I draw opened.2 operation.reply opened.1 with
        | none => exit .reject
        | some value => pure (value, ⟨state.before, some (opened.1, opened.2 + 1), state.rest⟩)
      else (·, state) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- What the reader's run gives at its end: the transcript where no byte is left, and a
rejection where one is. -/
def readerEnd {Seed α : Type} (result : α × ReaderState Seed) : Process I α :=
  if result.2.rest = [] then pure result.1 else exit .reject

/-- What the stream gives, as the end of a process: the transcript, or a rejection where there
is none. -/
def streamEnd {Path α : Type} : Option (Path × α) → Process I α
  | some (_, transcript) => pure transcript
  | none => exit .reject

/-- The state of the writer of a proof: the chunks said, and the open block with its seed and
the index of its next coin. -/
structure WriterState (Seed : Type) where
  said : List (List UInt8)
  block : Option (Seed × Nat)

/-- The chunk of the value that a `send` says: the value at its type, in the format of the
profile. -/
def sentChunk (profile : Nat) (operation : Operation I) : Option (List UInt8) :=
  match encodeAll I.carrier _ operation.arguments with
  | [value] => (decode I.carrier (coinOf operation.types) value).map
      (writeValue I.formats profile (coinOf operation.types))
  | _ => none

/-- The writer of a proof, a handler of the prover's operations in the program's monad: `send`
appends the chunk of its value to what was said and closes the block; `getCoin` opens a block
with the cell at what was said and hears the coin of the node's type at the block's next index;
a missed coin is a rejection; every other operation and every end is passed on. The bytes of
the proof are the frames of what was said. -/
def lineWriter {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) :
    QueryImpl (signature I) (StateT (WriterState Seed) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun state =>
      if operation.declaration.key = Core.send.key then
        match sentChunk I profile operation, decode I.carrier operation.reply (.tuple []) with
        | some chunk, some reply => pure (reply, ⟨state.said ++ [chunk], none⟩)
        | _, _ => exit .fault
      else if operation.declaration.key = Core.getCoin.key then do
        let opened ← openBlock cell state.said state.block
        match drawAt I draw opened.2 operation.reply opened.1 with
        | none => exit .reject
        | some value => pure (value, ⟨state.said, some (opened.1, opened.2 + 1)⟩)
      else (·, state) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- The bytes of the proof that a writer's state stands for: the frames of what was said. -/
def WriterState.proof {Seed : Type} (state : WriterState Seed) : List UInt8 :=
  chunkFrames.write state.said

end

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- A node that hears a value is heard: a chunk is read at the node's type. -/
theorem hearingAtBy_receive {Message α : Type} (read : Reader I Message) (operation : Operation I)
    (after : El I.carrier operation.reply → Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α)
    (receives : operation.declaration.key = Core.receive.key) :
    hearingAtBy I read operation after = .hear fun message =>
      match read operation.reply message with
      | some value => after value
      | none => .reject := by
  unfold hearingAtBy
  split
  · rfl
  · rename_i other
    exact absurd (by rw [receives]; rfl) other

/-- A node that draws a coin is a coin of the node's own type. -/
theorem hearingAtBy_coin {Message α : Type} (read : Reader I Message) (operation : Operation I)
    (after : El I.carrier operation.reply → Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α)
    (draws : operation.declaration.key = Core.coin.key) :
    ∃ coin, hearingAtBy I read operation after = .coin ⟨operation.reply, coin⟩ after := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  have same := declaration_of_key Core.coin declaration naturals types admitted rfl
    (by simp only at draws; simp [draws])
  subst same
  refine ⟨isCoin_coinOf Core.coin naturals types rfl admitted, ?_⟩
  unfold hearingAtBy
  split
  · rename_i hears
    exact absurd (show Core.hearsValue Core.coin.key = true from hears) (by decide)
  · split
    · rfl
    · rename_i other
      exact absurd (show [Core.coin.key].contains Core.coin.key = true from rfl) other

theorem hearingOfBy_query_bind {Message α : Type} (read : Reader I Message)
    (operation : Operation I) (next : El I.carrier operation.reply → Process I α) :
    hearingOfBy I read (liftM ((signature I).query (.inl operation)) >>= next) =
      hearingAtBy I read operation fun reply => hearingOfBy I read (next reply) := rfl

theorem openBlock_eq {Seed : Type} {m : Type → Type} [Monad m] (cell : List (List UInt8) → m Seed)
    (before : List (List UInt8)) (block : Option (Seed × Nat)) :
    openBlock cell before block = match block with
      | some opened => pure opened
      | none => (fun seed => (seed, 0)) <$> cell before := by
  cases block <;> rfl

theorem simulateQ_run_query_bind {σ β : Type}
    (impl : QueryImpl (signature I) (StateT σ (Process I))) (operation : Operation I)
    (next : (signature I).Range (.inl operation) → Process I β) (state : σ) :
    (simulateQ impl (liftM ((signature I).query (.inl operation)) >>= next)).run state =
      (impl (.inl operation)).run state >>= fun answer =>
        (simulateQ impl (next answer.1)).run answer.2 := by
  rw [simulateQ_query_bind, StateT.run_bind]
  rfl

/-- A handler that passes an end on ends there, from every state. -/
theorem run_exit_passed {σ α : Type}
    (handler : QueryImpl (signature I) (StateT σ (Process I))) (which : Ending)
    (passed : handler (.inr which) =
      liftM (liftM ((signature I).query (.inr which)) : Process I (control.Range which)))
    (state : σ) :
    (simulateQ handler (exit which : Process I α)).run state = exit which := by
  rw [simulateQ_exit, StateT.run_bind, passed]
  unfold exit
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_assoc]
  exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))

/-- The reader at a `receive`: the next chunk, read at the node's type. -/
theorem lineReader_receive {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (operation : Operation I)
    (receives : operation.declaration.key = Core.receive.key) (state : ReaderState Seed) :
    (lineReader I profile draw cell (.inl operation)).run state =
      (match chunkFrames.next state.rest with
      | none => exit .reject
      | some (chunk, rest) =>
        match chunkReader I profile operation.reply chunk with
        | none => exit .reject
        | some value => pure (value, ⟨state.before ++ [chunk], none, rest⟩) :
        Process I ((signature I).Range (.inl operation) × ReaderState Seed)) := by
  simp only [lineReader, receives]
  rfl

/-- The reader at a `coin`: the block open or opened by the cell, and the coin at its next
index. -/
theorem lineReader_coin {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (operation : Operation I)
    (draws : operation.declaration.key = Core.coin.key) (state : ReaderState Seed) :
    (lineReader I profile draw cell (.inl operation)).run state =
      (openBlock cell state.before state.block >>= fun opened =>
        match drawAt I draw opened.2 operation.reply opened.1 with
        | none => exit .reject
        | some value => pure (value, ⟨state.before, some (opened.1, opened.2 + 1), state.rest⟩) :
        Process I ((signature I).Range (.inl operation) × ReaderState Seed)) := by
  have other : (Core.coin.key = Core.receive.key) = False := by
    apply propext; constructor
    · intro same; exact absurd same (by decide)
    · intro impossible; exact impossible.elim
  simp only [lineReader, draws, other]
  rfl

/-- The writer at a `send`: the chunk of the value appended to what was said, and the block
closed. -/
theorem lineWriter_send {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (operation : Operation I)
    (sends : operation.declaration.key = Core.send.key) (state : WriterState Seed) :
    (lineWriter I profile draw cell (.inl operation)).run state =
      (match sentChunk I profile operation, decode I.carrier operation.reply (.tuple []) with
      | some chunk, some reply => pure (reply, ⟨state.said ++ [chunk], none⟩)
      | _, _ => exit .fault :
        Process I ((signature I).Range (.inl operation) × WriterState Seed)) := by
  simp only [lineWriter, sends]
  rfl

/-- The writer at a `getCoin`: the block open or opened by the cell at what was said, and the
coin at its next index. -/
theorem lineWriter_getCoin {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (operation : Operation I)
    (hears : operation.declaration.key = Core.getCoin.key) (state : WriterState Seed) :
    (lineWriter I profile draw cell (.inl operation)).run state =
      (openBlock cell state.said state.block >>= fun opened =>
        match drawAt I draw opened.2 operation.reply opened.1 with
        | none => exit .reject
        | some value => pure (value, ⟨state.said, some (opened.1, opened.2 + 1)⟩) :
        Process I ((signature I).Range (.inl operation) × WriterState Seed)) := by
  have other : (Core.getCoin.key = Core.send.key) = False := eq_false (by decide)
  simp only [lineWriter, hears, other]
  rfl

/-- The end of the stream reads no path. -/
theorem streamEnd_map {Path Path' α : Type} (change : Path → Path') (outcome : Option (Path × α)) :
    streamEnd I (Option.map (fun read => (change read.1, read.2)) outcome) =
      streamEnd I outcome := by
  cases outcome <;> rfl

/-- The reader fused with the stream of the hearing: a program that asks only `receive` and
`coin`, run under the reader from a state and with bytes left read as a rejection, is the stream
over its strict hearing from the same state, ended by a rejection where the stream gives no
transcript, with the ends of both read as rejections (`rejecting`): where the program stops, the
run under the reader stops and the strict hearing rejects, and no observation of acceptance
tells the two apart. -/
theorem reader_stream {Seed α : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (process : Process I α)
    (only : Effects.Only [Core.coin.key, Core.receive.key] process)
    (before : List (List UInt8)) (block : Option (Seed × Nat)) (rest : List UInt8) :
    rejecting ((simulateQ (lineReader I profile draw cell) process).run ⟨before, block, rest⟩ >>=
        readerEnd I) =
      rejecting (stream draw cell chunkFrames.next
        (hearingOfBy I (chunkReader I profile) process) before block rest >>= streamEnd I) := by
  induction process using OracleComp.inductionOn generalizing before block rest with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, readerEnd, hearingOfBy_pure, stream]
    split <;> rfl
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      obtain ⟨member, onlyNext⟩ := only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      have hearing := hearingOfBy_query_bind (chunkReader I profile) operation next
      rw [hearing, simulateQ_run_query_bind]
      rcases member with coinKey | receiveKey
      · obtain ⟨coin, drawn⟩ := hearingAtBy_coin (chunkReader I profile) operation
          (fun reply => hearingOfBy I (chunkReader I profile) (next reply)) coinKey
        rw [drawn, lineReader_coin profile draw cell operation coinKey]
        rw [stream_coin, openBlock_eq]
        simp only [bind_assoc]
        rw [rejecting_bind, rejecting_bind]
        refine bind_congr fun opened => ?_
        have drawsAt : drawAt I draw opened.2 operation.reply opened.1 =
            draw opened.2 ⟨operation.reply, coin⟩ opened.1 := by
          simp only [drawAt, coin, dite_true]
        rw [drawsAt]
        rcases draw opened.2 ⟨operation.reply, coin⟩ opened.1 with _ | value
        · simp only [exit_bind, pure_bind]
          rfl
        · simp only [pure_bind, bind_map_left, streamEnd_map]
          exact ih value (onlyNext value) _ _ _
      · rw [hearingAtBy_receive (chunkReader I profile) operation _ receiveKey,
          lineReader_receive profile draw cell operation receiveKey, stream_hear]
        simp only [bind_assoc]
        rcases found : chunkFrames.next rest with _ | ⟨chunk, left⟩
        · simp only [exit_bind, pure_bind]
          rfl
        · simp only
          rcases chunkReader I profile operation.reply chunk with _ | value
          · simp only [exit_bind, bind_map_left]
            rfl
          · simp only [pure_bind, bind_map_left, streamEnd_map]
            exact ih value (onlyNext value) _ _ _
    | inr which =>
      have ends : (liftM ((signature I).query (.inr which)) >>= next : Process I α) =
          exit which := by
        unfold exit
        exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))
      have under : (simulateQ (lineReader I profile draw cell) (exit which : Process I α)).run
          ⟨before, block, rest⟩ >>= readerEnd I = exit which := by
        rw [simulateQ_exit, StateT.run_bind]
        simp only [lineReader, StateT.run_monadLift, bind_assoc]
        unfold exit
        exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))
      rw [ends, under, hearingOfBy_exit]
      simp only [stream, pure_bind, streamEnd, rejecting_exit]

/-- The run of a replay whose cells the world answers as another computation answers them,
from a state that the other's state projects to, is the other's replay with the state
projected. -/
theorem run_replay {keys : List OperationKey} {services : World I keys}
    {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed Other : Type}
    (project : Other → Execution.State services)
    (cell : List Message → Process I Seed) (other : List Message → StateT Other ProbComp Seed)
    (answers : ∀ before state, (Execution.run services (cell before)).run (project state) =
      (fun answer => (Except.ok answer.1, project answer.2)) <$> (other before).run state)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (state : Other) :
    (Execution.run services (replay draw cell hearing before heard)).run (project state) =
      (fun answer => (Except.ok answer.1, project answer.2)) <$>
        (replay draw other hearing before heard).run state := by
  rw [replay_eq_simulateQ draw cell, replay_eq_simulateQ draw other]
  generalize replay draw (fun before => (liftM ((Table (List Message) Seed).query before) :
    OracleComp (Table (List Message) Seed) Seed)) hearing before heard = program
  induction program using OracleComp.inductionOn generalizing state with
  | pure value =>
    simp only [simulateQ_pure, Execution.run_pure, StateT.run_pure, map_pure]
  | query_bind asked next ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, Execution.run_bind, StateT.run_bind,
      StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id, liftM, monadLift_self]
    rw [answers, bind_map_left, map_bind]
    refine bind_congr fun answer => ?_
    exact ih answer.1 answer.2

end

end Demonstrandum
