module

public import QuodLibrary.Transport.Complete
import Demonstrandum.Bridge.Program.Restrict

/-!
# The cells that an honest run over the line adds

An honest run of the sender and the wrapper of the line asks the hash at cells, and each new
cell of the cache that it leaves has an address: the cell of the line at the world answers a
seed and leaves a cache that holds it there and no other new cell (`cell_run`,
`openBlock_run`), and every new cell that the writer leaves is the cell of the chunks before a
coin that starts a block of the path that the speaking group's program says against the line's
coins (`writer_cells`); where the writer returns, every coin of that path is the table's draw.
Along a path where a hearing ends, the blocks that start are at most as many as the hearing
allows (`blockStarts_atMost`).

No goal reads these statements. They say where a run draws each seed, which is what a simulator
that programs the hash and a player that is run again from one cell are stated with.

SKELETON: real.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {width capacity : Nat}

/-! ## The cells that the honest run adds -/

/-- An outcome of a sequence at the world is an end of the first part, or an outcome of the rest
after a value of the first part. -/
theorem mem_run_bind {a : OracleTable v ByteArray (Seed width capacity)} {α β : Type}
    {first : Process a.model.interpretation α} {rest : α → Process a.model.interpretation β}
    {state : a.model.world.State} {ended : Except Ending β × a.model.world.State}
    (member : ended ∈ support ((Execution.run a.model.services (first >>= rest)).run state)) :
    ∃ middle ∈ support ((Execution.run a.model.services first).run state),
      (∃ which, middle.1 = .error which ∧ ended = (.error which, middle.2)) ∨
      (∃ value, middle.1 = .ok value ∧
        ended ∈ support ((Execution.run a.model.services (rest value)).run middle.2)) := by
  rw [Execution.run_bind] at member
  erw [StateT.run_bind, mem_support_bind_iff] at member
  obtain ⟨⟨outcome, middle⟩, early, late⟩ := member
  refine ⟨(outcome, middle), early, ?_⟩
  cases outcome with
  | ok value => exact .inr ⟨value, rfl, late⟩
  | error which =>
    erw [StateT.run_pure, mem_support_pure_iff] at late
    exact .inl ⟨which, rfl, late⟩

/-- The cell of the line at the world answers a seed and leaves a cache that holds it there, holds
what the first held, and holds no other new cell. -/
theorem cell_run {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (root input : List UInt8) (before : List (List UInt8))
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    ∀ ended ∈ support ((Execution.run a.model.services
        (lineCell a.model.interpretation table.installation.admitted root input before)).run
          (a.state cache)),
      ∃ seed last, ended = (.ok seed, a.state last) ∧
        last ⟨(addressCell root input before).toArray⟩ = some seed ∧
        (∀ line held, cache line = some held → last line = some held) ∧
        ∀ line, last line ≠ none → cache line = none →
          line = ⟨(addressCell root input before).toArray⟩ := by
  intro ended member
  rw [table.answers, randomOracle.run_eq] at member
  cases found : cache ⟨(addressCell root input before).toArray⟩ with
  | some seed =>
    simp only [found, map_pure] at member
    erw [mem_support_pure_iff] at member
    subst member
    exact ⟨seed, cache, rfl, found, fun _ _ held => held, fun line held fresh => absurd fresh held⟩
  | none =>
    simp only [found, map_bind, map_pure] at member
    erw [mem_support_bind_iff] at member
    obtain ⟨seed, -, member⟩ := member
    erw [mem_support_pure_iff] at member
    subst member
    refine ⟨seed, _, rfl, QueryCache.cacheQuery_self _ _ _, fun line held holds => ?_,
      fun line held fresh => ?_⟩
    · have apart : line ≠ ⟨(addressCell root input before).toArray⟩ := by
        rintro rfl
        rw [found] at holds
        cases holds
      rw [QueryCache.cacheQuery_of_ne _ _ apart]
      exact holds
    · by_contra apart
      rw [QueryCache.cacheQuery_of_ne _ _ apart] at held
      exact held fresh

/-- The block that the cell of the line opens at the world: the block open, with the cache as it
was, or the seed of the cell at what was said, at index zero, with a cache that holds it there,
holds what the first held, and holds no other new cell. -/
theorem openBlock_run {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (root input : List UInt8) (said : List (List UInt8))
    (block : Option (Seed width capacity × Nat))
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    ∀ middle ∈ support ((Execution.run a.model.services
        (openBlock (lineCell a.model.interpretation table.installation.admitted root input) said
          block)).run (a.state cache)),
      ∃ opened later, middle = (.ok opened, a.state later) ∧
        (∀ line held, cache line = some held → later line = some held) ∧
        (block = some opened ∧ later = cache ∨
          block = none ∧ opened.2 = 0 ∧
            later ⟨(addressCell root input said).toArray⟩ = some opened.1 ∧
            ∀ line, later line ≠ none → cache line = none →
              line = ⟨(addressCell root input said).toArray⟩) := by
  intro middle member
  cases block with
  | some opened =>
    simp only [openBlock, Execution.run_pure] at member
    erw [StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact ⟨opened, cache, rfl, fun _ _ held => held, .inl ⟨rfl, rfl⟩⟩
  | none =>
    simp only [openBlock] at member
    rw [map_eq_bind_pure_comp] at member
    obtain ⟨first, firstIn, ended⟩ := mem_run_bind member
    obtain ⟨seed, later, rfl, holds, kept, fresh⟩ := cell_run table root input said cache first
      firstIn
    rcases ended with ⟨which, impossible, -⟩ | ⟨value, same, rest⟩
    · cases impossible
    · cases same
      simp only [Function.comp_apply, Execution.run_pure] at rest
      erw [StateT.run_pure, mem_support_pure_iff] at rest
      subst rest
      exact ⟨(seed, 0), later, rfl, kept, .inr ⟨rfl, rfl, holds, fresh⟩⟩

/-- A speaker run against a chooser of coins from a path ends at a path that extends it. -/
theorem chooser_extends {α : Type}
    (choose : ValuePath I → (type : CoinTypeOf v) → CoinOf I type)
    (speaking : Process I α) (start : ValuePath I) {result : α} {path : ValuePath I}
    (spoken : (simulateQ (chooserSpeaker I choose) speaking).run start = pure (result, path)) :
    ∃ after, path = start ++ after := by
  induction speaking using OracleComp.inductionOn generalizing start with
  | pure value =>
    rw [simulateQ_pure, StateT.run_pure, OracleComp.pure_inj] at spoken
    cases spoken
    exact ⟨[], (List.append_nil _).symm⟩
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      rw [simulateQ_run_query_bind] at spoken
      obtain ⟨answer, step, rest⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
      obtain ⟨after, extended⟩ := ih answer.1 answer.2 rest
      by_cases sends : operation.declaration.key = Core.send.key
      · rw [chooserSpeaker_send choose operation sends] at step
        rcases found : sentValue I operation with _ | value
        · simp only [found] at step
          exact absurd step (exit_ne_pure _ _)
        rcases foundReply : decode I.carrier operation.reply (.tuple []) with _ | reply
        · simp only [found, foundReply] at step
          exact absurd step (exit_ne_pure _ _)
        simp only [found, foundReply, OracleComp.pure_inj] at step
        subst step
        exact ⟨.heard value :: after, by rw [extended]; simp⟩
      by_cases hears : operation.declaration.key = Core.getCoin.key
      · rw [chooserSpeaker_getCoin choose operation hears] at step
        by_cases coin : GroundTy.isCoin v.coinType operation.reply = true
        · simp only [coin, dite_true, OracleComp.pure_inj] at step
          subst step
          exact ⟨.coin ⟨operation.reply, coin⟩ (choose start ⟨operation.reply, coin⟩) :: after,
            by rw [extended]; simp⟩
        · simp only [coin] at step
          exact absurd step (exit_ne_pure _ _)
      · rw [chooserSpeaker_other choose operation sends hears] at step
        exact absurd step (map_perform_ne_pure _ _ _)
    | inr which =>
      rw [simulateQ_query_bind, StateT.run_bind] at spoken
      obtain ⟨answer, _, _⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
      exact nomatch (answer.1 : Empty)

/-- **The writer at the world adds only the cells of the blocks of the speaker's path**: from a
path and a cache with which the writer's state agrees, every outcome of the writer at the world
leaves a cache whose new cells are each the cell of the chunks before a coin that starts a block
of the path that the speaker says against the line's coins at a table of answers that agrees with
the later cache; where the writer returns, every coin of that path after the first is the line's
draw at the table. The world's draws are the table's, so the writer at the world draws the coins
of that path: it asks a cell only where it opens a block, and it returns only where every draw
hits. -/
theorem writer_cells {a : OracleTable v ByteArray (Seed width capacity)} (table : LineTable a)
    (profile : Nat) (root input : List UInt8) {α : Type}
    (otherwise : ValuePath a.model.interpretation → (type : CoinTypeOf v) →
      CoinOf a.model.interpretation type)
    (speaking : Process a.model.interpretation α)
    (speaks : Effects.Only [Core.send.key, Core.getCoin.key] speaking)
    (start : ValuePath a.model.interpretation) (state : WriterState (Seed width capacity))
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache)
    (consistent : ∀ answer, Agrees answer cache →
      state = ⟨chunksOf a.model.interpretation profile start,
        blockAt profile (fun said => answer ⟨(addressCell root input said).toArray⟩) start⟩) :
    ∀ ended ∈ support ((Execution.run a.model.services
        ((simulateQ (lineWriter a.model.interpretation profile
          (lineDraw a.model.interpretation width capacity)
          (lineCell a.model.interpretation table.installation.admitted root input)) speaking).run
            state)).run (a.state cache)),
      ∀ last, ended.2 = a.state last → ∀ answer, Agrees answer last → Agrees answer cache ∧
      ∀ result path, (simulateQ (chooserSpeaker a.model.interpretation
          (lineChoose a.model.interpretation profile (lineDraw a.model.interpretation width capacity)
            (fun said => answer ⟨(addressCell root input said).toArray⟩) otherwise))
          speaking).run start = pure (result, path) →
        (∀ line, last line ≠ none → cache line = none → ∃ before type value rest,
          path = before ++ .coin type value :: rest ∧ Path.coinsSince before = 0 ∧
            line = ⟨(addressCell root input
              (chunksOf a.model.interpretation profile before)).toArray⟩) ∧
        ((∃ value, ended.1 = .ok value) → ∀ more type value rest,
          path = start ++ more ++ .coin type value :: rest →
          lineDraw a.model.interpretation width capacity (Path.coinsSince (start ++ more)) type
            (answer ⟨(addressCell root input
              (chunksOf a.model.interpretation profile (start ++ more))).toArray⟩) =
            some value) := by
  induction speaking using OracleComp.inductionOn generalizing start state cache with
  | pure value =>
    intro ended member last same answer agrees
    simp only [simulateQ_pure, StateT.run_pure, Execution.run_pure] at member
    erw [StateT.run_pure, mem_support_pure_iff] at member
    subst member
    have unchanged : cache = last := a.state_injective same
    subst unchanged
    refine ⟨agrees, fun result path spoken => ?_⟩
    rw [simulateQ_pure, StateT.run_pure, OracleComp.pure_inj] at spoken
    cases spoken
    refine ⟨fun line held fresh => absurd fresh held, fun _ more type coin rest split => ?_⟩
    have lengths := congrArg List.length split
    simp only [List.length_append, List.length_cons] at lengths
    omega
  | query_bind asked next ih =>
    intro ended member last same answer agrees
    cases asked with
    | inl operation =>
      obtain ⟨allowed, onlyNext⟩ := speaks
      simp only [simulateQ_run_query_bind] at member
      by_cases sends : operation.declaration.key = Core.send.key
      · rw [lineWriter_send _ _ _ operation sends, sentChunk_send profile operation sends] at member
        rcases found : sentValue a.model.interpretation operation with _ | value
        · simp only [found, Option.map_none] at member
          obtain ⟨middle, middleIn, after⟩ := mem_run_bind member
          simp only [Execution.run_exit] at middleIn
          erw [StateT.run_pure, mem_support_pure_iff] at middleIn
          subst middleIn
          rcases after with ⟨which, -, rfl⟩ | ⟨value, impossible, -⟩
          swap
          · cases impossible
          have unchanged : cache = last := a.state_injective same
          subst unchanged
          refine ⟨agrees, fun result path spoken => ?_⟩
          rw [simulateQ_run_query_bind] at spoken
          obtain ⟨step, stepped, -⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
          rw [chooserSpeaker_send _ operation sends] at stepped
          simp only [found] at stepped
          exact absurd stepped (exit_ne_pure _ _)
        rcases foundReply : decode a.model.interpretation.carrier operation.reply (.tuple [])
          with _ | reply
        · simp only [found, foundReply, Option.map_some] at member
          obtain ⟨middle, middleIn, after⟩ := mem_run_bind member
          simp only [Execution.run_exit] at middleIn
          erw [StateT.run_pure, mem_support_pure_iff] at middleIn
          subst middleIn
          rcases after with ⟨which, -, rfl⟩ | ⟨value, impossible, -⟩
          swap
          · cases impossible
          have unchanged : cache = last := a.state_injective same
          subst unchanged
          refine ⟨agrees, fun result path spoken => ?_⟩
          rw [simulateQ_run_query_bind] at spoken
          obtain ⟨step, stepped, -⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
          rw [chooserSpeaker_send _ operation sends] at stepped
          simp only [found, foundReply] at stepped
          exact absurd stepped (exit_ne_pure _ _)
        simp only [found, foundReply, Option.map_some, pure_bind] at member
        have later := ih reply (onlyNext reply) (start ++ [.heard value])
          ⟨state.said ++ [writeUniversal a.model.interpretation.formats profile value], none⟩
          cache (fun answer agrees => by
            rw [consistent answer agrees]
            simp only [chunksOf_heard, blockAt, Path.coinsSince_heard, ↓reduceIte])
          ended member last same answer agrees
        refine ⟨later.1, fun result path spoken => ?_⟩
        rw [simulateQ_run_query_bind] at spoken
        obtain ⟨step, stepped, rest⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
        rw [chooserSpeaker_send _ operation sends] at stepped
        simp only [found, foundReply, OracleComp.pure_inj] at stepped
        subst stepped
        obtain ⟨cells, hits⟩ := later.2 result path rest
        obtain ⟨after, extended⟩ := chooser_extends _ _ _ rest
        refine ⟨cells, fun returned more type coin tail split => ?_⟩
        cases more with
        | nil =>
          rw [extended] at split
          simp at split
        | cons first more =>
          rw [extended] at split
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq] at split
          obtain ⟨rfl, split⟩ := split
          rw [List.nil_append] at split
          have := hits returned more type coin tail
            (by simp only [extended, split, List.append_assoc])
          simpa using this
      · have hears : operation.declaration.key = Core.getCoin.key := by
          simpa [sends] using allowed
        rw [lineWriter_getCoin _ _ _ operation hears, bind_assoc] at member
        obtain ⟨middle, middleIn, after⟩ := mem_run_bind member
        obtain ⟨opened, later, rfl, kept, how⟩ := openBlock_run table root input state.said
          state.block cache middle middleIn
        rcases after with ⟨which, impossible, -⟩ | ⟨opened', same', member⟩
        · cases impossible
        cases same'
        have atAnswer : ∀ answer, Agrees answer later → Agrees answer cache ∧
            state.said = chunksOf a.model.interpretation profile start ∧
            opened = (answer ⟨(addressCell root input
              (chunksOf a.model.interpretation profile start)).toArray⟩, Path.coinsSince start) := by
          intro answer agreesLater
          have agreesFirst : Agrees answer cache := fun line seed held =>
            agreesLater line seed (kept line seed held)
          have form := consistent answer agreesFirst
          refine ⟨agreesFirst, by rw [form], ?_⟩
          rcases how with ⟨isSome, -⟩ | ⟨isNone, zero, holds, -⟩
          · rw [form] at isSome
            unfold blockAt at isSome
            split at isSome
            · cases isSome
            · exact (Option.some.inj isSome).symm
          · rw [form] at isNone holds
            unfold blockAt at isNone
            split at isNone
            · rename_i fresh
              refine Prod.ext (agreesLater _ _ holds).symm ?_
              rw [zero, fresh]
            · cases isNone
        have startsBlock : ∀ answer, Agrees answer cache → state.block = none →
            Path.coinsSince start = 0 := by
          intro answer agreesFirst isNone
          rw [consistent answer agreesFirst] at isNone
          unfold blockAt at isNone
          split at isNone
          · assumption
          · cases isNone
        cases drawn : drawAt a.model.interpretation (lineDraw a.model.interpretation width capacity)
            opened.2 operation.reply opened.1 with
        | none =>
          simp only [drawn] at member
          obtain ⟨middle, middleIn, after⟩ := mem_run_bind member
          simp only [Execution.run_exit] at middleIn
          erw [StateT.run_pure, mem_support_pure_iff] at middleIn
          subst middleIn
          rcases after with ⟨which, -, rfl⟩ | ⟨value, impossible, -⟩
          swap
          · cases impossible
          have unchanged : later = last := a.state_injective same
          subst unchanged
          obtain ⟨agreesFirst, said, -⟩ := atAnswer answer agrees
          refine ⟨agreesFirst, fun result path spoken =>
            ⟨fun line held fresh => ?_, fun ⟨_, returned⟩ => by cases returned⟩⟩
          rcases how with ⟨-, unchanged⟩ | ⟨isNone, -, -, only⟩
          · subst unchanged
            exact absurd fresh held
          · have cell := only line held fresh
            rw [simulateQ_run_query_bind] at spoken
            obtain ⟨step, stepped, rest⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
            rw [chooserSpeaker_getCoin _ operation hears] at stepped
            by_cases coin : GroundTy.isCoin v.coinType operation.reply = true
            · simp only [coin, dite_true, OracleComp.pure_inj] at stepped
              subst stepped
              obtain ⟨after, extended⟩ := chooser_extends _ _ _ rest
              exact ⟨start, ⟨operation.reply, coin⟩, lineChoose a.model.interpretation profile
                (lineDraw a.model.interpretation width capacity)
                (fun said => answer ⟨(addressCell root input said).toArray⟩) otherwise start
                ⟨operation.reply, coin⟩, after, by rw [extended]; simp,
                startsBlock answer agreesFirst isNone, by rw [cell, said]⟩
            · simp only [coin] at stepped
              exact absurd stepped (exit_ne_pure _ _)
        | some value =>
          simp only [drawn, pure_bind] at member
          have coin : GroundTy.isCoin v.coinType operation.reply = true := by
            by_contra notCoin
            simp [drawAt, notCoin] at drawn
          have hit : lineDraw a.model.interpretation width capacity opened.2
              ⟨operation.reply, coin⟩ opened.1 = some value := by
            simpa [drawAt, coin] using drawn
          have afterwards := ih value (onlyNext value)
            (start ++ [.coin ⟨operation.reply, coin⟩ value])
            ⟨state.said, some (opened.1, opened.2 + 1)⟩ later (fun answer agreesLater => by
              obtain ⟨-, said, isOpened⟩ := atAnswer answer agreesLater
              rw [said, isOpened]
              simp only [chunksOf_coin, blockAt, Path.coinsSince_coin, Nat.add_one_ne_zero,
                ↓reduceIte])
            ended member last same answer agrees
          obtain ⟨agreesFirst, said, isOpened⟩ := atAnswer answer afterwards.1
          rw [isOpened] at hit
          refine ⟨agreesFirst, fun result path spoken => ?_⟩
          rw [simulateQ_run_query_bind] at spoken
          obtain ⟨step, stepped, rest⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
          rw [chooserSpeaker_getCoin _ operation hears] at stepped
          simp only [coin, dite_true, OracleComp.pure_inj] at stepped
          subst stepped
          have chosen : lineChoose a.model.interpretation profile
              (lineDraw a.model.interpretation width capacity)
              (fun said => answer ⟨(addressCell root input said).toArray⟩) otherwise start
              ⟨operation.reply, coin⟩ = value := by
            simp only [lineChoose, hit, Option.getD_some]
          simp only [chosen] at rest
          obtain ⟨cells, hits⟩ := afterwards.2 result path rest
          obtain ⟨after, extended⟩ := chooser_extends _ _ _ rest
          refine ⟨fun line held fresh => ?_, fun returned more type coin' tail split => ?_⟩
          · by_cases laterFresh : later line = none
            · exact cells line held laterFresh
            · rcases how with ⟨-, unchanged⟩ | ⟨isNone, -, -, only⟩
              · subst unchanged
                exact absurd fresh laterFresh
              · have cell := only line laterFresh fresh
                exact ⟨start, ⟨operation.reply, coin⟩, value, after, by rw [extended]; simp,
                  startsBlock answer agreesFirst isNone, by rw [cell, said]⟩
          · cases more with
            | nil =>
              rw [extended] at split
              simp only [List.append_assoc, List.cons_append, List.nil_append,
                List.append_cancel_left_eq, List.cons.injEq, Path.Step.coin.injEq] at split
              obtain ⟨⟨rfl, same⟩, -⟩ := split
              cases same
              simpa using hit
            | cons first more =>
              rw [extended] at split
              simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
                List.cons.injEq] at split
              obtain ⟨rfl, split⟩ := split
              rw [List.nil_append] at split
              have := hits returned more type coin' tail
                (by simp only [extended, split, List.append_assoc])
              simpa using this
    | inr which =>
      have ends : (liftM ((signature a.model.interpretation).query (.inr which)) >>= next :
          Process a.model.interpretation α) = exit which := by
        unfold exit
        exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))
      simp only [ends, lineWriter_exit, Execution.run_exit] at member
      erw [StateT.run_pure, mem_support_pure_iff] at member
      subst member
      have unchanged : cache = last := a.state_injective same
      subst unchanged
      refine ⟨agrees, fun result path spoken => ?_⟩
      rw [simulateQ_query_bind, StateT.run_bind] at spoken
      obtain ⟨step, _, _⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
      exact nomatch (step.1 : Empty)

/-- The paths at which a block starts along a path where a hearing process ends, after a path
`earlier` before it, are at most as many as the blocks that the process allows: a block starts at
a coin with no coin just before it, and the process allows a further block only there. -/
theorem blockStarts_atMost {Message CoinType Transcript : Type} {Coin : CoinType → Type}
    [DecidableEq CoinType] :
    (path : Path Message CoinType Coin) → (hearing : Hearing Message CoinType Coin Transcript) →
    (earlier : Path Message CoinType Coin) → (blocks : Nat) → (transcript : Transcript) →
    hearing.advance path = some (.done transcript) →
    (if Path.coinsSince earlier = 0 then hearing.blocksAtMost blocks
      else hearing.blocksInside blocks) →
    ∃ starts : List (Path Message CoinType Coin), starts.length ≤ blocks ∧
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        Path.coinsSince (earlier ++ before) = 0 → earlier ++ before ∈ starts
  | [], _, _, _, _, _, _ => ⟨[], Nat.zero_le _, fun before _ _ _ split => by simp at split⟩
  | .heard message :: rest, hearing, earlier, blocks, transcript, reached, bounded => by
    cases hearing with
    | done => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | coin => simp [Hearing.advance] at reached
    | hear next =>
      simp only [Hearing.advance] at reached
      have later : (next message).blocksAtMost blocks := by
        split at bounded
        · exact bounded message
        · exact bounded message
      obtain ⟨starts, counted, holds⟩ := blockStarts_atMost rest (next message)
        (earlier ++ [.heard message]) blocks transcript reached
        (by simpa [Path.coinsSince_heard] using later)
      refine ⟨starts, counted, fun before type value tail split atStart => ?_⟩
      cases before with
      | nil => simp at split
      | cons first after =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, split⟩ := split
        have := holds after type value tail split (by simpa using atStart)
        simpa using this
  | .coin said value :: rest, hearing, earlier, blocks, transcript, reached, bounded => by
    cases hearing with
    | done => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | hear => simp [Hearing.advance] at reached
    | coin type next =>
      simp only [Hearing.advance] at reached
      split at reached
      · rename_i same
        subst same
        by_cases fresh : Path.coinsSince earlier = 0
        · rw [ite_eq_left fresh] at bounded
          cases blocks with
          | zero => exact bounded.elim
          | succ blocks =>
            obtain ⟨starts, counted, holds⟩ := blockStarts_atMost rest (next value)
              (earlier ++ [.coin said value]) blocks transcript reached
              (by simpa [Path.coinsSince_coin] using bounded value)
            refine ⟨earlier :: starts, by simpa using counted,
              fun before type coin tail split atStart => ?_⟩
            cases before with
            | nil => simp
            | cons first after =>
              simp only [List.cons_append, List.cons.injEq] at split
              obtain ⟨rfl, split⟩ := split
              have := holds after type coin tail split (by simpa using atStart)
              exact List.mem_cons_of_mem _ (by simpa using this)
        · rw [ite_eq_right fresh] at bounded
          obtain ⟨starts, counted, holds⟩ := blockStarts_atMost rest (next value)
            (earlier ++ [.coin said value]) blocks transcript reached
            (by simpa [Path.coinsSince_coin] using bounded value)
          refine ⟨starts, counted, fun before type coin tail split atStart => ?_⟩
          cases before with
          | nil => simp at atStart; exact absurd atStart fresh
          | cons first after =>
            simp only [List.cons_append, List.cons.injEq] at split
            obtain ⟨rfl, split⟩ := split
            have := holds after type coin tail split (by simpa using atStart)
            simpa using this
      · simp at reached

end

end QuodLibrary.Transport
