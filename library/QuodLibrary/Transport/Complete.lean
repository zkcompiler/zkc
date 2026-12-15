module

public import QuodLibrary.Transport.Line
public import QuodLibrary.Transport.Sender
public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Bridge.Speaker
public import Demonstrandum.Bridge.Completeness
import Demonstrandum.Bridge.Restrict

/-!
# The completeness of a scheme deployed over the line

A scheme deployed over the line meets its goal of completeness where its author has a record of
perfect completeness of the two programs that projection gives of its claim's stage, heard over
universal values, and a tie of its speaking group's program to the record's prover: with no
error where a slot never misses a coin of the hearing (`complete_of_line`). Where a slot can
miss, the goal's error is the chance of a missing seed for each query of the hash and each block
of the hearing (`QuodLibrary.Transport.complete_of_line_missing`, in `QuodLibrary.Transport.Missing`),
from the same two halves.

The two sides of the line at a table of answers of the hash (`sidesAt`) are the speaking group's
program under the writer and the wrapper's theory side on the proof that it writes, each asking
the table at the cell in place of the hash. At a table where every coin of the path that the
record's prover says against the line's coins is the table's draw, the two sides return a value
at a related claim (`sidesAt_returns_of_hits`, `sidesAt_returns`): the record's prover
passes (`Demonstrandum.Complete.spoken_passes`), the speaking group's program says that run's
path (the tie), the writer says the chunks of its values (`Demonstrandum.writer_of_chooser`),
the reader hears them back (`Demonstrandum.reader_of_path`), and the decision, which ends with a
verdict, does not reject the transcript. At a model, every outcome of the honest run of the
generated prover and verifier leaves a later cache, and has the verdict of the outcome of the two
sides at every table that agrees with that cache (`lineSides`): the run at the world follows the
two sides (`Follows`), since the world answers a cell by the random function at the cell's bytes.

The line adds to the error of a record the chance that the decoder of a slot misses a coin, at
each query of the hash that a player makes and at each block of the honest run. A seed is
missing where some slot may not decode it: every coin of every path along which the hearing ends
is one that every slot decodes at every seed that is not missing (the hypothesis `drawn`). An
honest run at a related claim that does not accept then leaves a cache that holds a missing seed
(`missing_of_rejected`): at the table that completes that cache by a seed that is not missing,
the two sides return a value. Where no seed is missing, the honest run of a related claim accepts
from every state of the hash, the game of completeness is won by no player
(`Demonstrandum.OracleTable.search_never`), the line adds no error, and the goal's error is any
value (`complete_of_line`). A record with a positive error does not carry over the line: a
player that asks the hash learns the coins of a claim before it chooses the witness, so no such
form is stated.

SKELETON: real.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v) {width capacity : Nat}

/-- **The two sides of the line at a table of answers of the hash**: the speaking group's program
under the writer of a proof, and the wrapper's theory side on the proof that it writes, each
asking the table at the cell of the root, the input and the chunks, in place of the hash. -/
def sidesAt (profile : Nat) (root input : List UInt8)
    (answer : ByteArray → Seed width capacity) (speaking hearing : Process I (Val I.carrier))
    (decision : Val I.carrier → Process I (Val I.carrier)) : Process I (Val I.carrier) :=
  (simulateQ (lineWriter I profile (lineDraw I width capacity)
      (fun said => pure (answer ⟨(addressCell root input said).toArray⟩))) speaking).run
      ⟨[], none⟩ >>= fun ended =>
    if isChunked ended.2.proof then
      (simulateQ (Demonstrandum.lineReader I profile (lineDraw I width capacity)
          (fun before => pure (answer ⟨(addressCell root input before).toArray⟩))) hearing).run
          ⟨[], none, ended.2.proof⟩ >>= fun result => readerEnd I result >>= decision
    else exit .reject

variable {I}

/-- An answer of the hash agrees with a cache where it gives every seed that the cache holds. -/
def Agrees (answer : ByteArray → Seed width capacity)
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) : Prop :=
  ∀ line seed, cache line = some seed → answer line = seed

/-- A process run at the world of a table follows a process at each table of answers of the
hash: every outcome of its run from the state of a cache leaves the state of a later cache, and
at every table of answers that agrees with the later cache, which then agrees with the first,
the process at the table ends with that outcome. -/
def Follows (a : OracleTable v ByteArray (Seed width capacity)) {α : Type}
    (process : Process a.model.interpretation α)
    (atTable : (ByteArray → Seed width capacity) → Process a.model.interpretation α) : Prop :=
  ∀ cache, ∀ ended ∈ support ((Execution.run a.model.services process).run (a.state cache)),
    ∃ last, ended.2 = a.state last ∧ ∀ answer, Agrees answer last →
      Agrees answer cache ∧ atTable answer = orEnd ended.1

/-- A process that asks nothing follows itself at every table. -/
theorem follows_quiet (a : OracleTable v ByteArray (Seed width capacity)) {α : Type}
    {process : Process a.model.interpretation α} (quiet : Effects.Only [] process) :
    Follows a process fun _ => process := by
  obtain ⟨outcome, rfl⟩ := Effects.orEnd_of_only quiet
  intro cache ended member
  cases outcome with
  | ok value =>
    simp only [orEnd, Execution.run_pure] at member
    erw [StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact ⟨cache, rfl, fun _ agrees => ⟨agrees, rfl⟩⟩
  | error which =>
    simp only [orEnd, Execution.run_exit] at member
    erw [StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact ⟨cache, rfl, fun _ agrees => ⟨agrees, rfl⟩⟩

/-- Following is kept by sequencing. -/
theorem Follows.bind {a : OracleTable v ByteArray (Seed width capacity)} {α β : Type}
    {first : Process a.model.interpretation α}
    {firstAt : (ByteArray → Seed width capacity) → Process a.model.interpretation α}
    {rest : α → Process a.model.interpretation β}
    {restAt : α → (ByteArray → Seed width capacity) → Process a.model.interpretation β}
    (follows : Follows a first firstAt) (next : ∀ value, Follows a (rest value) (restAt value)) :
    Follows a (first >>= rest) fun answer => firstAt answer >>= fun value => restAt value answer := by
  intro cache ended member
  rw [Execution.run_bind] at member
  erw [StateT.run_bind, mem_support_bind_iff] at member
  obtain ⟨⟨outcome, middle⟩, early, late⟩ := member
  obtain ⟨between, rfl, agreeFirst⟩ := follows cache _ early
  cases outcome with
  | ok value =>
    obtain ⟨last, same, agreeRest⟩ := next value between ended late
    refine ⟨last, same, fun answer agrees => ?_⟩
    obtain ⟨agreesBetween, restIs⟩ := agreeRest answer agrees
    obtain ⟨agreesFirst, firstIs⟩ := agreeFirst answer agreesBetween
    exact ⟨agreesFirst, by beta_reduce; rw [firstIs, orEnd, pure_bind, restIs]⟩
  | error which =>
    erw [StateT.run_pure, mem_support_pure_iff] at late
    subst late
    refine ⟨between, rfl, fun answer agrees => ?_⟩
    obtain ⟨agreesFirst, firstIs⟩ := agreeFirst answer agrees
    exact ⟨agreesFirst, by beta_reduce; rw [firstIs]; simp [orEnd]⟩

/-- The cell of the line at the world follows the table's answer at the cell's bytes. -/
theorem follows_cell {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (root input : List UInt8) (before : List (List UInt8)) :
    Follows a (lineCell a.model.interpretation table.installation.admitted root input before)
      fun answer => pure (answer ⟨(addressCell root input before).toArray⟩) := by
  intro cache ended member
  rw [table.answers, randomOracle.run_eq] at member
  cases found : cache ⟨(addressCell root input before).toArray⟩ with
  | some seed =>
    simp only [found, map_pure] at member
    erw [mem_support_pure_iff] at member
    subst member
    refine ⟨cache, rfl, fun answer agrees => ⟨agrees, ?_⟩⟩
    show (pure (answer _) : Process a.model.interpretation _) = pure seed
    rw [agrees _ _ found]
  | none =>
    simp only [found, map_bind, map_pure] at member
    erw [mem_support_bind_iff] at member
    obtain ⟨seed, -, member⟩ := member
    erw [mem_support_pure_iff] at member
    subst member
    refine ⟨_, rfl, fun answer agrees => ⟨fun line held holds => ?_, ?_⟩⟩
    · have apart : line ≠ ⟨(addressCell root input before).toArray⟩ := by
        rintro rfl
        rw [found] at holds
        cases holds
      exact agrees line held (by rw [QueryCache.cacheQuery_of_ne _ _ apart]; exact holds)
    · show (pure (answer _) : Process a.model.interpretation _) = pure seed
      rw [agrees _ seed (QueryCache.cacheQuery_self _ _ _)]

/-- Following is kept by a map. -/
theorem Follows.map {a : OracleTable v ByteArray (Seed width capacity)} {α β : Type}
    {process : Process a.model.interpretation α}
    {atTable : (ByteArray → Seed width capacity) → Process a.model.interpretation α}
    (follows : Follows a process atTable) (change : α → β) :
    Follows a (change <$> process) fun answer => change <$> atTable answer := by
  simp only [map_eq_bind_pure_comp]
  exact follows.bind fun _ => follows_quiet a .done

/-- The block that the cell of the line opens at the world follows the block that the table
opens. -/
theorem follows_openBlock {a : OracleTable v ByteArray (Seed width capacity)}
    (table : LineTable a) (root input : List UInt8) (said : List (List UInt8))
    (block : Option (Seed width capacity × Nat)) :
    Follows a (openBlock (lineCell a.model.interpretation table.installation.admitted root input)
        said block)
      fun answer => openBlock (fun said => pure (answer ⟨(addressCell root input said).toArray⟩))
        said block := by
  cases block with
  | some opened => exact follows_quiet a .done
  | none => exact (follows_cell table root input said).map _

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

/-- The writer of a proof passes an end on. -/
theorem lineWriter_exit {Seed α : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (which : Ending) (state : WriterState Seed) :
    (simulateQ (lineWriter I profile draw cell) (exit which : Process I α)).run state =
      exit which :=
  run_exit_passed _ which rfl state

/-- The reader of a line passes an end on. -/
theorem lineReader_exit {Seed α : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (which : Ending) (state : ReaderState Seed) :
    (simulateQ (Demonstrandum.lineReader I profile draw cell) (exit which : Process I α)).run
        state = exit which :=
  run_exit_passed _ which rfl state

/-- The writer of a proof over a program that says values and hears coins, run at the world with
the cell of the line, follows the writer with the table's answer at the cell. -/
theorem follows_writer {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (profile : Nat) (root input : List UInt8) {α : Type}
    (speaking : Process a.model.interpretation α)
    (speaks : Effects.Only [Core.send.key, Core.getCoin.key] speaking)
    (state : WriterState (Seed width capacity)) :
    Follows a ((simulateQ (lineWriter a.model.interpretation profile
        (lineDraw a.model.interpretation width capacity)
        (lineCell a.model.interpretation table.installation.admitted root input)) speaking).run
          state)
      fun answer => (simulateQ (lineWriter a.model.interpretation profile
        (lineDraw a.model.interpretation width capacity)
        (fun said => pure (answer ⟨(addressCell root input said).toArray⟩))) speaking).run
          state := by
  induction speaking using OracleComp.inductionOn generalizing state with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact follows_quiet a .done
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      obtain ⟨member, onlyNext⟩ := speaks
      simp only [simulateQ_run_query_bind]
      by_cases sends : operation.declaration.key = Core.send.key
      · simp only [lineWriter_send _ _ _ operation sends]
        refine Follows.bind (follows_quiet a ?_) fun answer =>
          ih answer.1 (onlyNext answer.1) answer.2
        split
        · exact .done
        · exact .exit
      · have hears : operation.declaration.key = Core.getCoin.key := by
          simpa [sends] using member
        simp only [lineWriter_getCoin _ _ _ operation hears, bind_assoc]
        refine Follows.bind (follows_openBlock table root input _ _) fun opened =>
          Follows.bind (follows_quiet a ?_) fun answer => ih answer.1 (onlyNext answer.1) answer.2
        split
        · exact .exit
        · exact .done
    | inr which =>
      have ends : (liftM ((signature a.model.interpretation).query (.inr which)) >>= next :
          Process a.model.interpretation α) = exit which := by
        unfold exit
        exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))
      simp only [ends, lineWriter_exit]
      exact follows_quiet a .exit

/-- The reader of a line over a program that hears and draws, run at the world with the cell of
the line, follows the reader with the table's answer at the cell. -/
theorem follows_reader {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (profile : Nat) (root input : List UInt8) {α : Type}
    (hearing : Process a.model.interpretation α)
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (state : ReaderState (Seed width capacity)) :
    Follows a ((simulateQ (Demonstrandum.lineReader a.model.interpretation profile
        (lineDraw a.model.interpretation width capacity)
        (lineCell a.model.interpretation table.installation.admitted root input)) hearing).run
          state)
      fun answer => (simulateQ (Demonstrandum.lineReader a.model.interpretation profile
        (lineDraw a.model.interpretation width capacity)
        (fun before => pure (answer ⟨(addressCell root input before).toArray⟩))) hearing).run
          state := by
  induction hearing using OracleComp.inductionOn generalizing state with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact follows_quiet a .done
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      obtain ⟨member, onlyNext⟩ := only
      simp only [simulateQ_run_query_bind]
      by_cases receives : operation.declaration.key = Core.receive.key
      · simp only [lineReader_receive _ _ _ operation receives]
        refine Follows.bind (follows_quiet a ?_) fun answer =>
          ih answer.1 (onlyNext answer.1) answer.2
        split
        · exact .exit
        · split
          · exact .exit
          · exact .done
      · have draws : operation.declaration.key = Core.coin.key := by
          simpa [receives] using member
        simp only [lineReader_coin _ _ _ operation draws, bind_assoc]
        refine Follows.bind (follows_openBlock table root input _ _) fun opened =>
          Follows.bind (follows_quiet a ?_) fun answer => ih answer.1 (onlyNext answer.1) answer.2
        split
        · exact .exit
        · exact .done
    | inr which =>
      have ends : (liftM ((signature a.model.interpretation).query (.inr which)) >>= next :
          Process a.model.interpretation α) = exit which := by
        unfold exit
        exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))
      simp only [ends, lineReader_exit]
      exact follows_quiet a .exit

/-- The theory's side of the honest run at the world, the writer and then the wrapper's theory
side on the proof that it writes, follows the two sides at each table. -/
theorem follows_sides {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (profile : Nat) (root input : List UInt8)
    (speaking hearing : Process a.model.interpretation (Val a.model.interpretation.carrier))
    (decision : Val a.model.interpretation.carrier →
      Process a.model.interpretation (Val a.model.interpretation.carrier))
    (speaks : Effects.Only [Core.send.key, Core.getCoin.key] speaking)
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (decides : ∀ transcript, ∃ outcome, decision transcript = orEnd outcome) :
    Follows a ((simulateQ (senderTheory a.model.interpretation profile
        table.installation.admitted root input) speaking).run ⟨[], none⟩ >>= fun ended =>
          lineProcess a.model.interpretation profile table.installation.admitted root input
            hearing decision ended.2.proof)
      fun answer => sidesAt a.model.interpretation profile root input answer speaking hearing
        decision := by
  refine Follows.bind (follows_writer table profile root input speaking speaks _) fun ended => ?_
  unfold lineProcess
  cases chunked : isChunked ended.2.proof
  · simp only [Bool.false_eq_true, ite_false]
    exact follows_quiet a .exit
  · simp only [ite_true]
    refine Follows.bind (follows_reader table profile root input hearing only _) fun result =>
      follows_quiet a ?_
    refine Effects.Only.bind ?_ fun transcript => ?_
    · unfold readerEnd
      split
      · exact .done
      · exact .exit
    · obtain ⟨outcome, decided⟩ := decides transcript
      rw [decided]
      exact .orEnd

/-- **The honest run of the sender and the wrapper of the line** at a model is the model's run of
the writer of a proof over the speaking group's program, and then the wrapper's theory side on the
proof, read as an acceptance: the sender's equation (`senderInstance_process`) and the wrapper's
(`lineInstance_world`). -/
theorem honest_eq (a : OracleTable v ByteArray (Seed width capacity)) (table : LineTable a)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (purpose : List UInt8) (profile : Nat) (hearing decision speaker : Resolved)
    (naturals : List Nat) (roles : Nat) (claimType transcriptType outputType witnessType : Ty)
    (keys : List OperationKey) (claim witness : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, witness]) :
    a.model.honest
      (lineEntry purpose profile width capacity hearing decision naturals.length
        [claimType, transcriptType, outputType] [])
      (senderInstance (lineRoot purpose profile width capacity hearing decision naturals.length
        [claimType, transcriptType, outputType] []) profile width capacity speaker
        naturals.length roles [claimType, witnessType, speaker.signature.result] keys)
      naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
        encode a.model.interpretation.carrier claim given.2.1]
      (encode a.model.interpretation.carrier witness given.2.2.1) =
    accepts <$> Execution.run a.model.services
      ((simulateQ (senderTheory a.model.interpretation profile table.installation.admitted
          (lineRoot purpose profile width capacity hearing decision naturals.length
            [claimType, transcriptType, outputType] []).data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1))
          (meaning a.model.interpretation speaker (naturals ++ List.range roles)
            [encode a.model.interpretation.carrier claim given.2.1,
              encode a.model.interpretation.carrier witness given.2.2.1])).run ⟨[], none⟩ >>=
        fun ended => lineProcess a.model.interpretation profile table.installation.admitted
          (lineRoot purpose profile width capacity hearing decision naturals.length
            [claimType, transcriptType, outputType] []).data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)
          (meaning a.model.interpretation hearing naturals
            [encode a.model.interpretation.carrier claim given.2.1])
          (fun transcript => meaning a.model.interpretation decision naturals
            [encode a.model.interpretation.carrier claim given.2.1, transcript])
          ended.2.proof) := by
  have sender := senderInstance_process table.installation
    (lineRoot purpose profile width capacity hearing decision naturals.length
      [claimType, transcriptType, outputType] []) profile speaker naturals roles claimType
    witnessType speaker.signature.result keys claim witness typed given
  unfold Model.honest Model.runsAt Model.runs
  erw [sender]
  unfold senderProcess
  rw [map_eq_bind_pure_comp, Execution.run_bind, Execution.run_bind]
  erw [map_bind]
  simp only [map_bind]
  erw [bind_assoc]
  refine bind_congr fun result => ?_
  rcases result with which | ended
  · erw [pure_bind, map_pure]
    cases which <;> rfl
  · dsimp only
    erw [Function.comp_apply, Execution.run_pure, pure_bind]
    have world := lineInstance_world a.model table.installation
      (lineRoot purpose profile width capacity hearing decision naturals.length
        [claimType, transcriptType, outputType] []) profile hearing decision naturals claimType
      transcriptType outputType [] claim typed (given.1, given.2.1, ⟨ended.2.proof.toArray⟩, ())
    unfold Model.runs at world
    exact congrArg (accepts <$> ·) world

/-- **The law of the two sides at a model**: at the table of the line, from every state of the
hash, every outcome of the honest run of the sender and the wrapper of the line leaves the state
of a later cache, and its verdict is that of the outcome of the two sides at every table of
answers that agrees with that cache. The speaking group's program says values and hears coins,
the hearing program hears and draws, and the decision ends with a value or an exit at every
transcript.

The sender's equation (`senderInstance_process`) and the wrapper's (`lineInstance_world`) make
the honest run the model's run of the writer and then the wrapper's theory side on the proof.
That run follows the two sides (`follows_sides`): the world's answer to a cell is the random
function at the cell's bytes (`follows_cell`), the writer and the reader pass every other node on
(`follows_writer`, `follows_reader`), and following is kept by sequencing (`Follows.bind`). -/
theorem lineSides (a : OracleTable v ByteArray (Seed width capacity)) (table : LineTable a)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (purpose : List UInt8) (profile : Nat) (hearing decision speaker : Resolved)
    (naturals : List Nat) (roles : Nat) (claimType transcriptType outputType witnessType : Ty)
    (keys : List OperationKey) (claim witness : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (speaks : ∀ stated known, Effects.Only [Core.send.key, Core.getCoin.key]
      (meaning a.model.interpretation speaker (naturals ++ List.range roles)
        [encode a.model.interpretation.carrier claim stated,
          encode a.model.interpretation.carrier witness known]))
    (only : ∀ stated, Effects.Only [Core.coin.key, Core.receive.key]
      (meaning a.model.interpretation hearing naturals
        [encode a.model.interpretation.carrier claim stated]))
    (decides : ∀ stated transcript,
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, witness])
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    ∀ ended ∈ support ((a.model.honest
        (lineEntry purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] [])
        (senderInstance (lineRoot purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] []) profile width capacity speaker
          naturals.length roles [claimType, witnessType, speaker.signature.result] keys)
        naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
          encode a.model.interpretation.carrier claim given.2.1]
        (encode a.model.interpretation.carrier witness given.2.2.1)).run (a.state cache)),
      ∃ last, ended.2 = a.state last ∧ ∀ answer, Agrees answer last →
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        sidesAt a.model.interpretation profile
            (lineRoot purpose profile width capacity hearing decision naturals.length
              [claimType, transcriptType, outputType] []).data.toList
            (lineInput a.model.interpretation profile naturals claim given.1 given.2.1) answer
            (meaning a.model.interpretation speaker (naturals ++ List.range roles)
              [encode a.model.interpretation.carrier claim given.2.1,
                encode a.model.interpretation.carrier witness given.2.2.1])
            (meaning a.model.interpretation hearing naturals
              [encode a.model.interpretation.carrier claim given.2.1])
            (fun transcript => meaning a.model.interpretation decision naturals
              [encode a.model.interpretation.carrier claim given.2.1, transcript]) =
          orEnd outcome ∧
        ended.1 = accepts outcome := by
  intro ended member
  rw [honest_eq a table purpose profile hearing decision speaker naturals roles claimType
    transcriptType outputType witnessType keys claim witness typed given] at member
  erw [StateT.run_map, support_map] at member
  obtain ⟨run, inside, rfl⟩ := member
  obtain ⟨last, same, agree⟩ := follows_sides table profile _ _ _ _ _ (speaks _ _) (only _)
    (decides _) cache run inside
  exact ⟨last, same, fun answer agrees => ⟨run.1, (agree answer agrees).2, rfl⟩⟩

/-- A decision that ends with a value or an exit, and with a verdict, and that does not reject,
returns a value. -/
theorem returns_of_verdict {α : Type} {decision : Process I α} {outcome : Except Ending α}
    (decided : decision = orEnd outcome) (verdict : EndsByVerdict decision)
    (kept : decision ≠ exit .reject) : ∃ value, decision = pure value := by
  subst decided
  cases outcome with
  | ok value => exact ⟨value, rfl⟩
  | error which =>
    have rejects : which = .reject := verdict
    subst rejects
    exact absurd rfl kept

/-- **At every table of answers of the hash, the two sides return a value at a related claim**:
against the line's coins at the table, the record's prover passes
(`Demonstrandum.Complete.spoken_passes`); the speaking group's program says that run's path
(the tie); the writer says the chunks of its values (`Demonstrandum.writer_of_chooser`); the
reader hears them back (`Demonstrandum.reader_of_path`); and the decision, which ends with a
verdict, does not reject the transcript. Every coin of the path that the record's prover says
against the line's coins at the table is the table's draw. -/
theorem sidesAt_returns_of_hits [∀ type, SampleableType (CoinOf I type)] (profile : Nat)
    (root input : List UInt8)
    {hearing decision : Resolved} {naturals : List Nat} {claim : GroundTy}
    {Witness OutputWitness : Type} {output : El I.carrier claim → Val I.carrier → Unit}
    {relationIn : El I.carrier claim → Witness → Prop} {relationOut : Unit → OutputWitness → Prop}
    (complete : Complete (valueInteraction I hearing decision naturals claim) output relationIn
      relationOut 0)
    {stated : El I.carrier claim} {known : Witness} (related : relationIn stated known)
    (readable : ∀ before message, complete.speak stated known before = some message →
      ReadsBack profile message)
    (speaking : Process I (Val I.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      (meaning I hearing naturals [encode I.carrier claim stated]))
    (tie : SpeaksAs I speaking ((valueInteraction I hearing decision naturals claim).hearing stated)
      (complete.speak stated known))
    (decides : ∀ transcript, ∃ outcome : Except Ending (Val I.carrier),
      meaning I decision naturals [encode I.carrier claim stated, transcript] = orEnd outcome)
    (decisive : ∀ path transcript,
      ((valueInteraction I hearing decision naturals claim).hearing stated).advance path =
        some (.done transcript) →
      EndsByVerdict (meaning I decision naturals [encode I.carrier claim stated, transcript]))
    (answer : ByteArray → Seed width capacity)
    (hits : ∀ path transcript,
      ((valueInteraction I hearing decision naturals claim).hearing stated).spokenPath
          (complete.speak stated known) (lineChoose I profile (lineDraw I width capacity)
            (fun said => answer ⟨(addressCell root input said).toArray⟩)
            fun _ _ => Classical.ofNonempty) [] = some (path, transcript) →
        LineHits I profile (lineDraw I width capacity)
          (fun said => answer ⟨(addressCell root input said).toArray⟩) path) :
    ∃ value, sidesAt I profile root input answer speaking
      (meaning I hearing naturals [encode I.carrier claim stated])
      (fun transcript => meaning I decision naturals [encode I.carrier claim stated, transcript]) =
        pure value := by
  classical
  let seeds : List (List UInt8) → Seed width capacity :=
    fun said => answer ⟨(addressCell root input said).toArray⟩
  let choose := lineChoose I profile (lineDraw I width capacity) seeds
    fun _ _ => Classical.ofNonempty
  have passes := complete.spoken_passes related choose
  rcases spoken : ((valueInteraction I hearing decision naturals claim).hearing stated).spokenPath
      (complete.speak stated known) choose [] with _ | ⟨path, transcript⟩
  · rw [spoken] at passes
    exact passes.elim
  rw [spoken] at passes
  obtain ⟨kept, -⟩ := passes
  obtain ⟨own, along, reached, heard, coins⟩ := Hearing.spokenPath_reaches _ choose _ [] path
    transcript spoken
  rw [List.nil_append] at along
  subst along
  have hits : LineHits I profile (lineDraw I width capacity) seeds path :=
    hits path transcript spoken
  obtain ⟨result, said⟩ := tie choose path transcript spoken
  obtain ⟨block, wrote⟩ := writer_of_chooser profile (lineDraw I width capacity) seeds choose
    speaking said hits
  have messages : ∀ message ∈ Path.messages path, ReadsBack profile message := by
    intro message inside
    obtain ⟨earlier, rest, split⟩ := Path.mem_messages_split inside
    exact readable earlier message (by simpa using heard earlier message rest split)
  have back := reader_of_path profile (lineDraw I width capacity) seeds _ only reached messages
    hits
  obtain ⟨outcome, decided⟩ := decides transcript
  obtain ⟨value, returned⟩ := returns_of_verdict decided (decisive path transcript reached) kept
  refine ⟨value, ?_⟩
  unfold sidesAt
  change (simulateQ (lineWriter I profile (lineDraw I width capacity)
      (fun said => pure (seeds said))) speaking).run ⟨[], none⟩ >>= _ = _
  rw [wrote, pure_bind]
  have chunked : isChunked (WriterState.proof ⟨chunksOf I profile path, block⟩) = true := by
    rw [isChunked_eq, WriterState.proof, chunkFrames.parse_write]
    rfl
  simp only [chunked, ↓reduceIte]
  rw [← bind_assoc]
  change (simulateQ (Demonstrandum.lineReader I profile (lineDraw I width capacity)
      (fun before => pure (seeds before))) _).run
      ⟨[], none, chunkFrames.write (chunksOf I profile path)⟩ >>= readerEnd I >>= _ = _
  rw [back, pure_bind, returned]

/-- **At every table of answers of the hash, the two sides return a value at a related claim**,
where every coin that the hearing draws on a path along which it ends is one that every slot
decodes, at every seed that is not missing, and the table answers no missing seed: the line's
coins are then the draws of the table (`sidesAt_returns_of_hits`). -/
theorem sidesAt_returns [∀ type, SampleableType (CoinOf I type)] (profile : Nat)
    (root input : List UInt8)
    {hearing decision : Resolved} {naturals : List Nat} {claim : GroundTy}
    {Witness OutputWitness : Type} {output : El I.carrier claim → Val I.carrier → Unit}
    {relationIn : El I.carrier claim → Witness → Prop} {relationOut : Unit → OutputWitness → Prop}
    (complete : Complete (valueInteraction I hearing decision naturals claim) output relationIn
      relationOut 0)
    {stated : El I.carrier claim} {known : Witness} (related : relationIn stated known)
    (readable : ∀ before message, complete.speak stated known before = some message →
      ReadsBack profile message)
    (speaking : Process I (Val I.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      (meaning I hearing naturals [encode I.carrier claim stated]))
    (tie : SpeaksAs I speaking ((valueInteraction I hearing decision naturals claim).hearing stated)
      (complete.speak stated known))
    (decides : ∀ transcript, ∃ outcome : Except Ending (Val I.carrier),
      meaning I decision naturals [encode I.carrier claim stated, transcript] = orEnd outcome)
    (decisive : ∀ path transcript,
      ((valueInteraction I hearing decision naturals claim).hearing stated).advance path =
        some (.done transcript) →
      EndsByVerdict (meaning I decision naturals [encode I.carrier claim stated, transcript]))
    {missing : Seed width capacity → Prop}
    (drawn : ∀ path transcript,
      ((valueInteraction I hearing decision naturals claim).hearing stated).advance path =
        some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, ¬ missing seed → (lineDraw I width capacity (Path.coinsSince before) type seed).isSome)
    (answer : ByteArray → Seed width capacity) (answered : ∀ line, ¬ missing (answer line)) :
    ∃ value, sidesAt I profile root input answer speaking
      (meaning I hearing naturals [encode I.carrier claim stated])
      (fun transcript => meaning I decision naturals [encode I.carrier claim stated, transcript]) =
        pure value := by
  classical
  refine sidesAt_returns_of_hits profile root input complete related readable speaking only tie
    decides decisive answer fun path transcript spoken => ?_
  obtain ⟨own, along, reached, -, coins⟩ := Hearing.spokenPath_reaches _ _ _ [] path transcript
    spoken
  rw [List.nil_append] at along
  subst along
  intro before type value rest split
  have chosen := coins before type value rest split
  obtain ⟨drawnValue, drew⟩ := Option.isSome_iff_exists.mp (drawn _ transcript reached before
    type value rest split (answer ⟨(addressCell root input (chunksOf I profile before)).toArray⟩)
    (answered _))
  rw [chosen, List.nil_append]
  simp only [lineChoose, drew, Option.getD_some]

/-- **An honest run at a related claim that does not accept leaves a missing seed**: at the table
of the line, from every state of the hash, every outcome of the honest run of the sender and the
wrapper of the line at a related claim whose verdict is no acceptance leaves the state of a later
cache that holds a missing seed. Every coin of every path along which the hearing ends is one that
every slot decodes at each seed that is not missing, and some seed is not missing.

Where the later cache holds no missing seed, its completion by a seed that is not missing is a
table of answers that agrees with it and answers no missing seed. There the two sides return a
value (`sidesAt_returns`), which is the verdict of the outcome (`lineSides`): an acceptance. -/
theorem missing_of_rejected (a : OracleTable v ByteArray (Seed width capacity))
    (table : LineTable a) [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (purpose : List UInt8) (profile : Nat) (hearing decision speaker : Resolved)
    (naturals : List Nat) (roles : Nat) (claimType transcriptType outputType witnessType : Ty)
    (keys : List OperationKey) (claim witness : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (speaks : ∀ stated known, Effects.Only [Core.send.key, Core.getCoin.key]
      (meaning a.model.interpretation speaker (naturals ++ List.range roles)
        [encode a.model.interpretation.carrier claim stated,
          encode a.model.interpretation.carrier witness known]))
    (only : ∀ stated, Effects.Only [Core.coin.key, Core.receive.key]
      (meaning a.model.interpretation hearing naturals
        [encode a.model.interpretation.carrier claim stated]))
    (decides : ∀ stated transcript,
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome)
    {OutputWitness : Type} {output : El a.model.interpretation.carrier claim →
      Val a.model.interpretation.carrier → Unit}
    {relationIn : El a.model.interpretation.carrier claim →
      El a.model.interpretation.carrier witness → Prop}
    {relationOut : Unit → OutputWitness → Prop}
    (complete : Complete (valueInteraction a.model.interpretation hearing decision naturals claim)
      output relationIn relationOut 0)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, witness])
    (related : relationIn given.2.1 given.2.2.1)
    (readable : ∀ before message, complete.speak given.2.1 given.2.2.1 before = some message →
      ReadsBack profile message)
    (tie : SpeaksAs a.model.interpretation
      (meaning a.model.interpretation speaker (naturals ++ List.range roles)
        [encode a.model.interpretation.carrier claim given.2.1,
          encode a.model.interpretation.carrier witness given.2.2.1])
      ((valueInteraction a.model.interpretation hearing decision naturals claim).hearing given.2.1)
      (complete.speak given.2.1 given.2.2.1))
    (decisive : ∀ path transcript,
      ((valueInteraction a.model.interpretation hearing decision naturals claim).hearing
        given.2.1).advance path = some (.done transcript) →
      EndsByVerdict (meaning a.model.interpretation decision naturals
        [encode a.model.interpretation.carrier claim given.2.1, transcript]))
    {missing : Seed width capacity → Prop}
    (drawn : ∀ path transcript,
      ((valueInteraction a.model.interpretation hearing decision naturals claim).hearing
        given.2.1).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, ¬ missing seed →
          (lineDraw a.model.interpretation width capacity (Path.coinsSince before) type
            seed).isSome)
    (fallback : Seed width capacity) (spare : ¬ missing fallback)
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    ∀ ended ∈ support ((a.model.honest
        (lineEntry purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] [])
        (senderInstance (lineRoot purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] []) profile width capacity speaker
          naturals.length roles [claimType, witnessType, speaker.signature.result] keys)
        naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
          encode a.model.interpretation.carrier claim given.2.1]
        (encode a.model.interpretation.carrier witness given.2.2.1)).run (a.state cache)),
      ended.1 = false →
        ∃ last, ended.2 = a.state last ∧ ∃ line seed, last line = some seed ∧ missing seed := by
  intro ended member rejected
  obtain ⟨last, same, agree⟩ := lineSides a table purpose profile hearing decision speaker
    naturals roles claimType transcriptType outputType witnessType keys claim witness typed speaks
    only decides given cache ended member
  refine ⟨last, same, ?_⟩
  by_contra none
  have kept : ∀ line, ¬ missing ((last line).getD fallback) := by
    intro line
    cases held : last line with
    | none => exact spare
    | some seed => exact fun bad => none ⟨line, seed, held, bad⟩
  obtain ⟨outcome, sides, reads⟩ := agree (fun line => (last line).getD fallback)
    fun line seed held => by simp [held]
  obtain ⟨value, returned⟩ := sidesAt_returns profile _ _ complete related readable _
    (only given.2.1) tie (decides given.2.1) decisive drawn _ kept
  rw [returned] at sides
  cases outcome with
  | ok same =>
    rw [rejected] at reads
    simp [accepts, verdict] at reads
  | error which => exact exit_ne_pure which value sides.symm

/-- **The goal of completeness of a scheme deployed over the line**, with no error, from a record
of perfect completeness of the two programs that projection gives of its claim's stage, heard
over universal values, at the scheme's relation, and the tie of its speaking group's program to
the record's prover.

The speaking group's program says values and hears coins, and takes the claim and one witness;
the hearing program hears and draws; the decision asks nothing and ends with a verdict at every
transcript that the hearing reaches; the formats of the profile read back what they write; and
every coin of every path along which the hearing ends is one that every slot decodes, at its
index in its block, so that the line adds no error. The goal's error has a value at every
budget, and the advantage of every player is zero. -/
theorem complete_of_line (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier width capacity ∈ a.library.units)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.completeness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    (purpose : List UInt8) (profile : Nat)
    (deployed : scheme.deployment = lineDeployment purpose profile width capacity)
    (read : a.assembly.deployments.reader? scheme.deployment = some (lineReader width capacity))
    (bare : scheme.setupStage = none)
    {stage : ResolvedDescription} (last : scheme.claimStage = some stage)
    (counted : stage.source.signature.naturals = scheme.naturals.length)
    {hearing decision speaker : Resolved} (heard : scheme.hearer v = some hearing)
    (decided : scheme.decision v = some decision) (spoke : scheme.speaker v = some speaker)
    {claimSlot witnessType : Ty}
    (shaped : speaker.signature.parameters = [claimSlot, witnessType])
    {claim witness : GroundTy}
    (convention : scheme.proverInputs v a.assembly.deployments = some ⟨claim, .bytes, witness⟩)
    (typed : claim = stage.source.signature.claim.eval scheme.naturals [] [])
    (only : ∀ stated, Effects.Only [Core.coin.key, Core.receive.key]
      (meaning a.model.interpretation hearing scheme.naturals
        [encode a.model.interpretation.carrier claim stated]))
    (quiet : decision.signature.interface.keys = [])
    (speaks : ∀ stated known, Effects.Only [Core.send.key, Core.getCoin.key]
      (meaning a.model.interpretation speaker
        (scheme.naturals ++ List.range stage.source.signature.roles.length)
        [encode a.model.interpretation.carrier claim stated,
          encode a.model.interpretation.carrier witness known]))
    (complete : Complete
      (valueInteraction a.model.interpretation hearing decision scheme.naturals claim)
      (fun _ _ => ())
      (fun stated (known : El a.model.interpretation.carrier witness) =>
        relates a.model.interpretation scheme.relation scheme.naturals
          [encode a.model.interpretation.carrier claim stated,
            encode a.model.interpretation.carrier witness known])
      (fun _ (_ : Unit) => True) 0)
    (readable : ∀ stated known before message, complete.speak stated known before = some message →
      ReadsBack profile message)
    (tie : ∀ stated known, relates a.model.interpretation scheme.relation scheme.naturals
        [encode a.model.interpretation.carrier claim stated,
          encode a.model.interpretation.carrier witness known] →
      SpeaksAs a.model.interpretation
        (meaning a.model.interpretation speaker
          (scheme.naturals ++ List.range stage.source.signature.roles.length)
          [encode a.model.interpretation.carrier claim stated,
            encode a.model.interpretation.carrier witness known])
        ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
          stated)
        (complete.speak stated known))
    (decisive : ∀ stated path transcript,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
        stated).advance path = some (.done transcript) →
      EndsByVerdict (meaning a.model.interpretation decision scheme.naturals
        [encode a.model.interpretation.carrier claim stated, transcript]))
    (drawn : ∀ stated path transcript,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
        stated).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, (lineDraw a.model.interpretation width capacity (Path.coinsSince before) type
          seed).isSome)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound) :
    GoalStatement a.assembly.deployments a.model scheme position := by
  classical
  have table := lineTable_installs a found line installed supplied
  have generated : scheme.verifier v a.assembly.deployments =
      some (lineEntry purpose profile width capacity hearing decision scheme.naturals.length
      [stage.source.signature.claim, stage.source.signature.transcript,
        stage.source.signature.output] []) := by
    unfold CheckedScheme.verifier Deployments.verifier
    rw [read]
    simp [last, heard, decided, deployed, CheckedScheme.context, bare, lineReader, lineDeployment,
      counted]
  have proving : scheme.prover v a.assembly.deployments =
      some (senderInstance (lineRoot purpose profile width capacity hearing decision
        scheme.naturals.length [stage.source.signature.claim, stage.source.signature.transcript,
          stage.source.signature.output] []) profile width capacity speaker
        scheme.naturals.length stage.source.signature.roles.length
        [stage.source.signature.claim, witnessType, speaker.signature.result]
        (speaker.signature.interface.keys.filter (!Core.isInteraction ·))) := by
    unfold CheckedScheme.prover Deployments.prover
    rw [read]
    simp [last, heard, decided, spoke, deployed, CheckedScheme.context, bare, lineReader,
      lineDeployment, counted, lineProver, shaped]
  obtain ⟨projected, projects, restricted⟩ :
      ∃ projected, stage.program? v .decide = some projected ∧ decision = projected.restrict :=
    ResolvedDescription.roleProgram_spec.mp (by simpa [CheckedScheme.decision, last] using decided)
  have checked := (ResolvedDescription.program_spec.mp projects).2
  have decides : ∀ stated transcript, ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
      meaning a.model.interpretation decision scheme.naturals
        [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome := by
    intro stated transcript
    rw [restricted, meaning_restrict a.model.interpretation checked]
    exact Effects.orEnd_of_only (by
      have bound := Effects.of_checked a.model.interpretation false projected checked
        scheme.naturals [encode a.model.interpretation.carrier claim stated, transcript]
      rwa [← Resolved.signature_restrict projected, ← restricted, quiet] at bound)
  have offline : scheme.deployment.coins ≠ .channel := by
    rw [deployed]
    simp [lineDeployment]
  refine ⟨completeness, by rw [property]; simp [Demonstrandum.property], fun budget =>
    ⟨_, by
      rw [unconstructed]
      exact completeness_of_generated a.model scheme generated proving bare offline convention
        budget,
      by rw [unconstructed]; simp, fun player _ => ⟨[], by rw [alone]; rfl,
        by rw [alone]; exact .nil, ?_⟩⟩⟩
  obtain ⟨bound, valued⟩ := stated budget
  refine ⟨bound, valued, ?_⟩
  show (a.model.search _).advantage player ≤ bound
  rw [a.search_never installed _ ?_ player]
  · exact zero_le
  intro given cache won member
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at member
  obtain ⟨⟨accepted, after⟩, inside, rfl⟩ := member
  by_cases related : relates a.model.interpretation scheme.relation scheme.naturals
    [encode a.model.interpretation.carrier claim given.2.1,
      encode a.model.interpretation.carrier witness given.2.2.1]
  · cases accepted with
    | true => simp
    | false =>
      obtain ⟨_, -, _, _, -, impossible⟩ := missing_of_rejected a table purpose profile hearing
        decision speaker scheme.naturals stage.source.signature.roles.length
        stage.source.signature.claim stage.source.signature.transcript
        stage.source.signature.output witnessType _ claim witness typed speaks only decides
        complete given related (readable given.2.1 given.2.2.1) (tie _ _ related)
        (decisive given.2.1) (missing := fun _ => False)
        (fun path transcript reached before type value rest split seed _ =>
          drawn given.2.1 path transcript reached before type value rest split seed)
        default id cache _ inside rfl
      exact impossible.elim
  · simp [inRelation, related]

end

end QuodLibrary.Transport
