module

public import QuodLibrary.Transport.Line
public import QuodLibrary.Transport.Sender
public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Bridge.Line.Sampled
public import Demonstrandum.Bridge.Line.Speaker
public import Demonstrandum.Bridge.World.Sampled
public import Demonstrandum.Theory.Compose.Heard
public import Demonstrandum.Bridge.Table.Completeness

/-!
# The completeness of a scheme deployed over the line

A scheme deployed over the line meets its goal of completeness where its author has a bound on the
program that projection gives of its speaking group: read at the wire (`Demonstrandum.classify`),
the program fails the hearing of the claim and the decision with no chance at a related claim and
witness (`Demonstrandum.FailsAtMost`), no own operation answered. A program that draws values of
its own is read with its samples taken from a tape (`Demonstrandum.resolved`), and the bound is
asked at every tape, so nothing is asked of what the model draws. The other half is a fact of the
hearing alone: every value that it hears on the way to an end reads back from its chunk
(`Demonstrandum.Hearing.HearsOnly`). The line adds no error: a slot gives a coin of every type that
it supports at every seed, so the goal has no error where the line's slots permit the hearing
(`complete_of_line`). What the statement layer computes of the scheme and its prover is one
structure of facts of data (`LineProved`, over `LineDeployed`), which gives the generated prover
(`LineProved.prover`), its calling convention (`LineProved.convention`) and that the speaking
group's program only says values, hears coins and samples (`LineProved.speaks`).

The two sides of the line at a table of answers of the hash (`sidesAt`) are the speaking group's
program under the writer and the wrapper's theory side on the proof that it writes, each asking
the table at the cell in place of the hash. At a table where every coin of the path that the
program says against the line's coins is the table's draw, the two sides return a value
(`sidesAt_returns_of_hits`, `sidesAt_returns`): against the line's coins the program returns
with a path that ends the hearing at a transcript at which the decision returns a value, and
every coin of that path is the line's choice (`Demonstrandum.chooser_returns`); the writer says
the chunks of its values (`Demonstrandum.writer_of_chooser`); and the reader hears them back
(`Demonstrandum.reader_of_path`). At a model, every
outcome of the honest run of the generated prover and verifier leaves a later cache, and at some
tape has the verdict of the outcome of the two sides at every table that agrees with that cache
(`lineSides`). Every outcome of the run is one of the run with the samples read from some tape
(`Demonstrandum.Model.run_resolved`); reading samples from a tape passes through the writer
(`Demonstrandum.lineWriter_resolved`) and leaves the wrapper's side as it is
(`lineProcess_untaken`); and the run at the world follows the two sides (`Follows`), since the
world answers a cell by the random function at the cell's bytes.

The line's slots permit a hearing where no block of it has more coins than the capacity, each
of a type that a slot of the width reduces to (`Demonstrandum.Hearing.permits`,
`Demonstrandum.slotSupports`). Every coin of a path that such a hearing follows is drawn at every
seed (`Demonstrandum.Hearing.slotDraw_isSome`), so at every table the two sides return a value,
the honest run of a related claim accepts from every state of the hash
(`accepted_of_related`), the game of completeness is won by no player
(`Demonstrandum.OracleTable.search_never`), and the goal's error is any value. A bound with a
positive error does not carry over the line: a player that asks the hash learns the coins of a
claim before it chooses the witness, so no such form is stated.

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

/-- The cell of the line asks only the hash. -/
theorem lineCell_only {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (root input : List UInt8) (before : List (List UInt8)) :
    Effects.Only [(hash width capacity).key]
      (lineCell a.model.interpretation table.installation.admitted root input before) :=
  (only_perform _).map _

/-- The hash of the line is no sample. -/
theorem sample_apart : Core.sample.key ∉ [(hash width capacity).key] := by
  intro member
  cases List.mem_singleton.mp member

/-- **The wrapper's theory side asks no sample**: the reader of the line over a program that
hears and draws, and a decision that ends with a value or an exit, are left as they are by the
reading of samples. -/
theorem lineProcess_untaken {a : OracleTable v ByteArray (Seed width capacity)}
    (table : LineTable a) (profile : Nat) (root input : List UInt8)
    (hearing : Process a.model.interpretation (Val a.model.interpretation.carrier))
    (decision : Val a.model.interpretation.carrier →
      Process a.model.interpretation (Val a.model.interpretation.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (decides : ∀ transcript, ∃ outcome, decision transcript = orEnd outcome)
    (proof : List UInt8) :
    Untaken (lineProcess a.model.interpretation profile table.installation.admitted root input
      hearing decision proof) := by
  unfold lineProcess
  split
  · refine (lineReader_untaken profile _ _ sample_apart (lineCell_only table root input)
      hearing only _).bind fun result => ?_
    refine Untaken.of_only (keys := []) List.not_mem_nil
      (Effects.Only.bind ?_ fun transcript => ?_)
    · unfold readerEnd
      split
      · exact .done
      · exact .exit
    · obtain ⟨outcome, decided⟩ := decides transcript
      rw [decided]
      exact .orEnd
  · exact Untaken.of_only (keys := []) List.not_mem_nil .exit

/-- **The theory's side of the honest run, read at a tape**, is the writer over the speaking
program at the tape, and then the wrapper's theory side on the proof that it writes. -/
theorem resolved_sides {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (profile : Nat) (root input : List UInt8)
    (speaking hearing : Process a.model.interpretation (Val a.model.interpretation.carrier))
    (decision : Val a.model.interpretation.carrier →
      Process a.model.interpretation (Val a.model.interpretation.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (decides : ∀ transcript, ∃ outcome, decision transcript = orEnd outcome)
    (tape : Tape a.model.interpretation) :
    resolved a.model.interpretation tape
        ((simulateQ (senderTheory a.model.interpretation profile
          table.installation.admitted root input) speaking).run ⟨[], none⟩ >>= fun ended =>
            lineProcess a.model.interpretation profile table.installation.admitted root input
              hearing decision ended.2.proof) =
      (simulateQ (senderTheory a.model.interpretation profile
        table.installation.admitted root input)
          (resolved a.model.interpretation tape speaking)).run ⟨[], none⟩ >>= fun ended =>
            lineProcess a.model.interpretation profile table.installation.admitted root input
              hearing decision ended.2.proof := by
  refine (resolved_then _
    (rest := fun ended : Val a.model.interpretation.carrier × WriterState (Seed width capacity) =>
      lineProcess a.model.interpretation profile table.installation.admitted root input hearing
        decision ended.2.proof)
    (fun ended => lineProcess_untaken table profile root input hearing decision only decides
      ended.2.proof) tape).trans ?_
  exact congrArg (· >>= _) (lineWriter_resolved profile _ _ sample_apart
    (lineCell_only table root input) speaking ⟨[], none⟩ tape)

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
      (senderInstance (lineRoot purpose) profile width capacity speaker
        naturals.length roles [claimType, witnessType, speaker.signature.result] keys)
      naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
        encode a.model.interpretation.carrier claim given.2.1]
      (encode a.model.interpretation.carrier witness given.2.2.1) =
    accepts <$> Execution.run a.model.services
      ((simulateQ (senderTheory a.model.interpretation profile table.installation.admitted
          (lineRoot purpose).data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1))
          (meaning a.model.interpretation speaker (naturals ++ List.range roles)
            [encode a.model.interpretation.carrier claim given.2.1,
              encode a.model.interpretation.carrier witness given.2.2.1])).run ⟨[], none⟩ >>=
        fun ended => lineProcess a.model.interpretation profile table.installation.admitted
          (lineRoot purpose).data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)
          (meaning a.model.interpretation hearing naturals
            [encode a.model.interpretation.carrier claim given.2.1])
          (fun transcript => meaning a.model.interpretation decision naturals
            [encode a.model.interpretation.carrier claim given.2.1, transcript])
          ended.2.proof) := by
  have sender := senderInstance_process table.installation
    (lineRoot purpose) profile speaker naturals roles claimType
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
      (lineRoot purpose) profile hearing decision naturals claimType
      transcriptType outputType [] claim typed (given.1, given.2.1, ⟨ended.2.proof.toArray⟩, ())
    unfold Model.runs at world
    exact congrArg (accepts <$> ·) world

/-- **The law of the two sides at a model**: at the table of the line, from every state of the
hash, every outcome of the honest run of the sender and the wrapper of the line leaves the state
of a later cache, and at some tape its verdict is that of the outcome of the two sides, the
speaking group's program read at the tape, at every table of answers that agrees with that cache.
The speaking group's program says values, hears coins and samples, the hearing program hears and
draws, and the decision ends with a value or an exit at every transcript.

The sender's equation (`senderInstance_process`) and the wrapper's (`lineInstance_world`) make
the honest run the model's run of the writer and then the wrapper's theory side on the proof.
Every outcome of that run is one of the run at some tape (`Demonstrandum.Model.run_resolved`),
which is the writer over the program at the tape and then the wrapper's side
(`Demonstrandum.lineWriter_resolved`, `lineProcess_untaken`). That run follows the two sides
(`follows_sides`): the world's answer to a cell is the random function at the cell's bytes
(`follows_cell`), the writer and the reader pass every other node on (`follows_writer`,
`follows_reader`), and following is kept by sequencing (`Follows.bind`). -/
theorem lineSides (a : OracleTable v ByteArray (Seed width capacity)) (table : LineTable a)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (purpose : List UInt8) (profile : Nat) (hearing decision speaker : Resolved)
    (naturals : List Nat) (roles : Nat) (claimType transcriptType outputType witnessType : Ty)
    (keys : List OperationKey) (claim witness : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (speaks : ∀ stated known,
      Effects.Only [Core.send.key, Core.getCoin.key, Core.sample.key]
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
        (senderInstance (lineRoot purpose) profile width capacity speaker
          naturals.length roles [claimType, witnessType, speaker.signature.result] keys)
        naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
          encode a.model.interpretation.carrier claim given.2.1]
        (encode a.model.interpretation.carrier witness given.2.2.1)).run (a.state cache)),
      ∃ last, ended.2 = a.state last ∧ ∃ tape, ∀ answer, Agrees answer last →
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        sidesAt a.model.interpretation profile
            (lineRoot purpose).data.toList
            (lineInput a.model.interpretation profile naturals claim given.1 given.2.1) answer
            (resolved a.model.interpretation tape
              (meaning a.model.interpretation speaker (naturals ++ List.range roles)
                [encode a.model.interpretation.carrier claim given.2.1,
                  encode a.model.interpretation.carrier witness given.2.2.1]))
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
  obtain ⟨tape, inside⟩ := a.model.run_resolved (fun _ _ => Classical.ofNonempty) _ _ run inside
  erw [resolved_sides table profile _ _ _ _ _ (only _) (decides _) tape] at inside
  obtain ⟨last, same, agree⟩ := follows_sides table profile _ _ _ _ _
    (resolved_only (speaks _ _) (by simp) tape) (only _) (decides _) cache run inside
  exact ⟨last, same, tape, fun answer agrees => ⟨run.1, (agree answer agrees).2, rfl⟩⟩

/-- **At every table of answers of the hash, the two sides return a value where the speaking
program passes**: the program, read at the wire, fails the hearing of the claim and the decision
with no chance, so against the line's coins at the table it returns with a path that ends the
hearing at a transcript at which the decision returns a value
(`Demonstrandum.chooser_returns`); the writer says the chunks of its values
(`Demonstrandum.writer_of_chooser`); and the reader hears them back
(`Demonstrandum.reader_of_path`), since every value that the hearing hears on the way to an
end reads back from its chunk. Every coin of the path that the program says against the line's
coins at the table is the table's draw. -/
theorem sidesAt_returns_of_hits [∀ type, SampleableType (CoinOf I type)] (profile : Nat)
    (root input : List UInt8)
    {hearing decision : Resolved} {naturals : List Nat} {claim : GroundTy}
    {stated : El I.carrier claim} (speaking : Process I (Val I.carrier))
    (passes : FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      ((valueInteraction I hearing decision naturals claim).hearing stated)
      (simulateQ (classify I) speaking)
      (fun transcript _ =>
        (valueInteraction I hearing decision naturals claim).accepts stated transcript ()) 0)
    (readable : ((valueInteraction I hearing decision naturals claim).hearing stated).HearsOnly
      (ReadsBack (I := I) profile))
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      (meaning I hearing naturals [encode I.carrier claim stated]))
    (answer : ByteArray → Seed width capacity)
    (hits : ∀ result path,
      (simulateQ (chooserSpeaker I (lineChoose I profile (lineDraw I width capacity)
          (fun said => answer ⟨(addressCell root input said).toArray⟩)
          fun _ _ => Classical.ofNonempty)) speaking).run [] = pure (result, path) →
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
  obtain ⟨result, path, transcript, said, reached, kept, -⟩ := chooser_returns passes choose
  have hits : LineHits I profile (lineDraw I width capacity) seeds path := hits result path said
  obtain ⟨block, wrote⟩ := writer_of_chooser profile (lineDraw I width capacity) seeds choose
    speaking said hits
  have back := reader_of_path profile (lineDraw I width capacity) seeds _ only reached
    (readable path transcript reached) hits
  obtain ⟨value, returned⟩ := kept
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

/-- **At every table of answers of the hash, the two sides return a value where the speaking
program passes**, where the line's slots permit the hearing: every coin of the program's path is
one that its slot reduces to at every seed (`Demonstrandum.Hearing.slotDraw_isSome`), and it is
the line's choice at the path before it
(`Demonstrandum.chooser_returns`), so the line's coins are the draws of the table
(`sidesAt_returns_of_hits`). -/
theorem sidesAt_returns [∀ type, SampleableType (CoinOf I type)] (profile : Nat)
    (root input : List UInt8)
    {hearing decision : Resolved} {naturals : List Nat} {claim : GroundTy}
    {stated : El I.carrier claim} (speaking : Process I (Val I.carrier))
    (passes : FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      ((valueInteraction I hearing decision naturals claim).hearing stated)
      (simulateQ (classify I) speaking)
      (fun transcript _ =>
        (valueInteraction I hearing decision naturals claim).accepts stated transcript ()) 0)
    (readable : ((valueInteraction I hearing decision naturals claim).hearing stated).HearsOnly
      (ReadsBack (I := I) profile))
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      (meaning I hearing naturals [encode I.carrier claim stated]))
    (permits : ((valueInteraction I hearing decision naturals claim).hearing stated).permits
      (fun type => slotSupports I width type = true) capacity)
    (answer : ByteArray → Seed width capacity) :
    ∃ value, sidesAt I profile root input answer speaking
      (meaning I hearing naturals [encode I.carrier claim stated])
      (fun transcript => meaning I decision naturals [encode I.carrier claim stated, transcript]) =
        pure value := by
  classical
  refine sidesAt_returns_of_hits profile root input speaking passes readable only
    answer fun result path said => ?_
  obtain ⟨other, along, transcript, same, reached, -, coins⟩ := chooser_returns passes
    (lineChoose I profile (lineDraw I width capacity)
      (fun said => answer ⟨(addressCell root input said).toArray⟩)
      fun _ _ => Classical.ofNonempty)
  have unified := said.symm.trans same
  rw [OracleComp.pure_inj] at unified
  obtain ⟨-, rfl⟩ := Prod.mk.inj unified
  intro before type value rest split
  have chosen := coins before type value rest split
  subst split
  obtain ⟨drawnValue, drew⟩ := Option.isSome_iff_exists.mp (Hearing.slotDraw_isSome I permits
    reached (answer ⟨(addressCell root input (chunksOf I profile before)).toArray⟩))
  rw [chosen]
  simp only [lineChoose, drew, Option.getD_some]

/-- **An honest run at a related claim accepts**: at the table of the line, from every state of
the hash, every outcome of the honest run of the sender and the wrapper of the line at a related
claim is an acceptance, where the line's slots permit the hearing and the speaking group's
program, its samples read from a tape, fails the hearing with no chance at every tape.

A table of answers that agrees with the later cache has the two sides return a value at the tape
of the outcome (`sidesAt_returns`), which is the verdict of the outcome (`lineSides`): an
acceptance. -/
theorem accepted_of_related (a : OracleTable v ByteArray (Seed width capacity))
    (table : LineTable a) [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (purpose : List UInt8) (profile : Nat) (hearing decision speaker : Resolved)
    (naturals : List Nat) (roles : Nat) (claimType transcriptType outputType witnessType : Ty)
    (keys : List OperationKey) (claim witness : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (speaks : ∀ stated known,
      Effects.Only [Core.send.key, Core.getCoin.key, Core.sample.key]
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
    (passes : ∀ tape, FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      ((valueInteraction a.model.interpretation hearing decision naturals claim).hearing given.2.1)
      (simulateQ (classify a.model.interpretation)
        (resolved a.model.interpretation tape
          (meaning a.model.interpretation speaker (naturals ++ List.range roles)
            [encode a.model.interpretation.carrier claim given.2.1,
              encode a.model.interpretation.carrier witness given.2.2.1])))
      (fun transcript _ =>
        (valueInteraction a.model.interpretation hearing decision naturals claim).accepts
          given.2.1 transcript ()) 0)
    (readable :
      ((valueInteraction a.model.interpretation hearing decision naturals claim).hearing
        given.2.1).HearsOnly (ReadsBack (I := a.model.interpretation) profile))
    (permits :
      ((valueInteraction a.model.interpretation hearing decision naturals claim).hearing
        given.2.1).permits
          (fun type => slotSupports a.model.interpretation width type = true) capacity)
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    ∀ ended ∈ support ((a.model.honest
        (lineEntry purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] [])
        (senderInstance (lineRoot purpose) profile width capacity speaker
          naturals.length roles [claimType, witnessType, speaker.signature.result] keys)
        naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
          encode a.model.interpretation.carrier claim given.2.1]
        (encode a.model.interpretation.carrier witness given.2.2.1)).run (a.state cache)),
      ended.1 = true := by
  intro ended member
  obtain ⟨last, same, tape, agree⟩ := lineSides a table purpose profile hearing decision speaker
    naturals roles claimType transcriptType outputType witnessType keys claim witness typed speaks
    only decides given cache ended member
  obtain ⟨outcome, sides, reads⟩ := agree (fun line => (last line).getD default)
    fun line seed held => by simp [held]
  obtain ⟨value, returned⟩ := sidesAt_returns profile _ _ _ (passes tape) readable
    (only given.2.1) permits _
  rw [returned] at sides
  cases outcome with
  | ok accepted =>
    cases rejected : ended.1 with
    | true => rfl
    | false =>
      rw [rejected] at reads
      simp [accepts, verdict] at reads
  | error which => exact (exit_ne_pure which value sides.symm).elim

/-- **A scheme deployed over the line at a table, with its prover**: a scheme deployed over the
line (`LineDeployed`) whose claim's stage has a speaking group. Projection gives the group's
program, of the claim and one witness, which at the scheme's naturals has the type of the relation's
and a value; and the program's interface has the saying of a value, the hearing of a coin and the
sample, and nothing else. Each field is a fact of data. -/
structure LineProved (a : OracleTable v ByteArray (Seed width capacity)) (scheme : CheckedScheme)
    (purpose : List UInt8) (profile : Nat) (stage : ResolvedDescription)
    (hearing decision speaker : Resolved) (claimSlot witnessSlot : Ty)
    (claim witness : GroundTy) : Prop
    extends LineDeployed a scheme purpose profile stage hearing decision claim witness where
  /-- The program that projection gives of the stage's speaking group. -/
  spoke : scheme.speaker v = some speaker
  /-- The program takes the claim and one witness. -/
  shaped : speaker.signature.parameters = [claimSlot, witnessSlot]
  /-- The type of the witness is the program's at the scheme's naturals. -/
  known : witness = witnessSlot.eval scheme.naturals [] []
  /-- The type of the witness has a value. -/
  valued : witness.hasValue = true
  /-- The program's interface has the saying of a value, the hearing of a coin and the sample,
  and nothing else. -/
  sends : speaker.signature.interface.keys ⊆ [Core.send.key, Core.getCoin.key, Core.sample.key]

namespace LineProved

variable {a : OracleTable v ByteArray (Seed width capacity)} {scheme : CheckedScheme}
  {purpose : List UInt8} {profile : Nat} {stage : ResolvedDescription}
  {hearing decision speaker : Resolved} {claimSlot witnessSlot : Ty} {claim witness : GroundTy}

/-- The prover that the table's registry generates of a scheme deployed over the line is the
sender of the line around the speaking group's program, at the root of the scheme's verifier. -/
theorem proving (line : LineProved a scheme purpose profile stage hearing decision speaker
    claimSlot witnessSlot claim witness) :
    scheme.prover v a.assembly.deployments =
      some (senderInstance (lineRoot purpose) profile width capacity speaker
        scheme.naturals.length stage.source.signature.roles.length
        [stage.source.signature.claim, witnessSlot, speaker.signature.result]
        (speaker.signature.interface.keys.filter (!Core.isInteraction ·))) := by
  unfold CheckedScheme.prover Deployments.prover
  rw [line.read]
  simp [line.last, line.decided, line.spoke, line.deployed, CheckedScheme.context,
    line.bare, lineReader, lineDeployment, line.counted, lineProver, line.shaped]

/-- **The generated verifier and prover of a scheme deployed over the line**, as the game of
completeness reads them: the line draws its coins from the transcript, so the run is offline. -/
theorem prover (line : LineProved a scheme purpose profile stage hearing decision speaker
    claimSlot witnessSlot claim witness) :
    scheme.GeneratedProver v a.assembly.deployments
      (lineEntry purpose profile width capacity hearing decision scheme.naturals.length
        [stage.source.signature.claim, stage.source.signature.transcript,
          stage.source.signature.output] [])
      (senderInstance (lineRoot purpose) profile width capacity speaker
        scheme.naturals.length stage.source.signature.roles.length
        [stage.source.signature.claim, witnessSlot, speaker.signature.result]
        (speaker.signature.interface.keys.filter (!Core.isInteraction ·)))
      ⟨claim, .bytes, witness⟩ :=
  have types := senderInstance_types (lineRoot purpose) profile width capacity speaker
    scheme.naturals stage.source.signature.roles.length stage.source.signature.claim witnessSlot
    speaker.signature.result (speaker.signature.interface.keys.filter (!Core.isInteraction ·))
  line.verifier.prover line.proving (by rw [line.deployed]; simp [lineDeployment])
    (line.typed ▸ line.known ▸ types.1) types.2 line.valued

/-- **The calling convention of the prover** of a scheme deployed over the line: the types of the
games. -/
theorem convention (line : LineProved a scheme purpose profile stage hearing decision speaker
    claimSlot witnessSlot claim witness) :
    scheme.proverInputs v a.assembly.deployments = some ⟨claim, .bytes, witness⟩ :=
  line.prover.convention

/-- The speaking group's program of a scheme deployed over the line only says values, hears
coins and samples, at every interpretation, naturals and arguments. -/
theorem speaks (line : LineProved a scheme purpose profile stage hearing decision speaker
    claimSlot witnessSlot claim witness) (I : Interpretation v) (naturals : List Nat)
    (arguments : List (Val I.carrier)) :
    Effects.Only [Core.send.key, Core.getCoin.key, Core.sample.key]
      (meaning I speaker naturals arguments) :=
  (CheckedScheme.speaker_only I line.spoke naturals arguments).mono line.sends

/-- The speaking group's program of a scheme deployed over the line is itself at every tape,
where its interface has no sample. -/
theorem unsampled (line : LineProved a scheme purpose profile stage hearing decision speaker
    claimSlot witnessSlot claim witness)
    (quiet : Core.sample.key ∉ speaker.signature.interface.keys) (I : Interpretation v)
    (naturals : List Nat) (arguments : List (Val I.carrier)) (tape : Tape I) :
    resolved I tape (meaning I speaker naturals arguments) =
      meaning I speaker naturals arguments :=
  resolved_of_only quiet (CheckedScheme.speaker_only I line.spoke naturals arguments) tape

end LineProved

/-- **The goal of completeness of a scheme deployed over the line**, with no error, from a bound
on the program that projection gives of its speaking group: with its samples read from a tape and
read at the wire, it fails the hearing of the claim and the decision with no chance at every
tape and at every claim and witness that the scheme's relation relates, no own operation
answered. A program that asks no sample is itself at every tape
(`Demonstrandum.resolved_of_only`).

The scheme is deployed over the line with its prover (`LineProved`, the facts of data of the scheme
at the table): the speaking group's program says values, hears coins and samples, and takes the
claim and one witness; the hearing program hears and draws; the decision asks nothing. Beside it,
every value that the hearing program hears on the way to an end reads back from its chunk; and the
line's slots permit the hearing: no block has more coins than the capacity, each of a type that a
slot of the width reduces to, so that every coin is drawn at every seed and the line adds no error.
The goal's error has a value at every budget, and the advantage of every player is zero. -/
theorem complete_of_line (a : OracleTable v ByteArray (Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.completeness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {purpose : List UInt8} {profile : Nat} {stage : ResolvedDescription}
    {hearing decision speaker : Resolved} {claimSlot witnessSlot : Ty} {claim witness : GroundTy}
    (line : LineProved a scheme purpose profile stage hearing decision speaker claimSlot
      witnessSlot claim witness)
    (passes : ∀ stated known, relates a.model.interpretation scheme.relation scheme.naturals
        [encode a.model.interpretation.carrier claim stated,
          encode a.model.interpretation.carrier witness known] →
      ∀ tape, FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
          stated)
        (simulateQ (classify a.model.interpretation)
          (resolved a.model.interpretation tape
            (meaning a.model.interpretation speaker
              (scheme.naturals ++ List.range stage.source.signature.roles.length)
              [encode a.model.interpretation.carrier claim stated,
                encode a.model.interpretation.carrier witness known])))
        (fun transcript _ =>
          (valueInteraction a.model.interpretation hearing decision scheme.naturals claim).accepts
            stated transcript ()) 0)
    (readable : ∀ stated,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
        stated).HearsOnly (ReadsBack (I := a.model.interpretation) profile))
    (permits : ∀ stated,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
        stated).permits
          (fun type => slotSupports a.model.interpretation width type = true) capacity)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound) :
    GoalStatement a.assembly.deployments a.model scheme position := by
  classical
  have programs := line.prover
  refine ⟨completeness, by rw [property]; simp [Demonstrandum.property], fun budget =>
    ⟨_, by
      rw [unconstructed]
      exact completeness_of_generated a.model scheme programs.generated programs.proving
        programs.bare programs.offline programs.convention budget,
      by rw [unconstructed]; simp, fun player _ => ⟨[], by rw [alone]; rfl,
        by rw [alone]; exact .nil, ?_⟩⟩⟩
  obtain ⟨bound, valued⟩ := stated budget
  refine ⟨bound, valued, ?_⟩
  show (a.model.search _).advantage player ≤ bound
  rw [a.search_never line.table.valid _ ?_ player]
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
      have accepts := accepted_of_related a line.table purpose profile hearing
        decision speaker scheme.naturals stage.source.signature.roles.length
        stage.source.signature.claim stage.source.signature.transcript
        stage.source.signature.output witnessSlot _ claim witness line.typed
        (fun _ _ => line.speaks _ _ _) (fun _ => line.only _ _ _)
        (fun _ _ => line.decides _ _ _)
        given (passes _ _ related) (readable given.2.1)
        (permits given.2.1) cache _ inside
      cases accepts
  · simp [inRelation, related]

end

end QuodLibrary.Transport
