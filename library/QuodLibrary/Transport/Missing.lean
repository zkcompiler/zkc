module

public import QuodLibrary.Transport.Complete
import Demonstrandum.Bridge.Restrict

/-!
# The completeness of a scheme deployed over the line where a slot can miss a coin

Where a slot can miss a coin of the hearing, an honest run at a related claim that does not
accept leaves a cache that holds a missing seed (`QuodLibrary.Transport.missing_of_rejected`).
Where the hearing allows at most `blocks` blocks, such a run is ended by the writer, since the
writer returns only where every coin of the path that the record's prover says against the
line's coins is the table's draw (`writer_cells`), and then the two sides return a value
(`QuodLibrary.Transport.sidesAt_returns_of_hits`). Its new cells are the cells of the starts of
the blocks of that path (`writer_cells`), at most `blocks` (`blockStarts_atMost`,
`rejected_leaves`). So a player within a budget wins with at most the chance of a missing seed
for each query of the hash that the budget allows and each block
(`Demonstrandum.OracleTable.search_missing`), and the goal's error is any value at least that
(`complete_of_line_missing`); where every seed is missing, either the hearing draws no coin or
the bound is at least one. Where no seed is missing, the same bound is zero, and the form with no
error is `QuodLibrary.Transport.complete_of_line`.

SKELETON: real, but `complete_of_line_missing` rests on the bound of a search game whose referee
wins only where the run leaves a missing seed (`Demonstrandum.OracleTable.search_missing`), which
is owed.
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

/-- The wrapper's theory side on a proof, run at the world, follows a process at each table. -/
theorem follows_lineProcess {a : OracleTable v ByteArray (Seed width capacity)}
    (table : LineTable a) (profile : Nat) (root input : List UInt8)
    (hearing : Process a.model.interpretation (Val a.model.interpretation.carrier))
    (decision : Val a.model.interpretation.carrier →
      Process a.model.interpretation (Val a.model.interpretation.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (decides : ∀ transcript, ∃ outcome, decision transcript = orEnd outcome)
    (proof : List UInt8) :
    ∃ atTable, Follows a (lineProcess a.model.interpretation profile
      table.installation.admitted root input hearing decision proof) atTable := by
  unfold lineProcess
  cases chunked : isChunked proof
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨_, follows_quiet a .exit⟩
  · simp only [ite_true]
    refine ⟨_, Follows.bind (follows_reader table profile root input hearing only _) fun result =>
      follows_quiet a ?_⟩
    refine Effects.Only.bind ?_ fun transcript => ?_
    · unfold readerEnd
      split
      · exact .done
      · exact .exit
    · obtain ⟨outcome, decided⟩ := decides transcript
      rw [decided]
      exact .orEnd

/-- **An honest run at a related claim that does not accept leaves a missing seed and at most
`blocks` new cells**, where the hearing of the claim allows at most `blocks` blocks: besides the
missing seed (`missing_of_rejected`), at a table of answers that completes the later cache, the
writer returns only where every coin of the path that the record's prover says is the table's
draw (`writer_cells`), and then the two sides return a value (`sidesAt_returns_of_hits`), an
acceptance; so the writer ends the run, and its new cells are cells of the starts of the blocks of
that path (`writer_cells`), at most `blocks` of them (`blockStarts_atMost`). -/
theorem rejected_leaves (a : OracleTable v ByteArray (Seed width capacity))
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
    (fallback : Seed width capacity) (spare : ¬ missing fallback) (blocks : Nat)
    (atMost : ((valueInteraction a.model.interpretation hearing decision naturals claim).hearing
      given.2.1).blocksAtMost blocks)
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
        ∃ last, ended.2 = a.state last ∧ (∃ line seed, last line = some seed ∧ missing seed) ∧
          ∃ cells : List ByteArray, cells.length ≤ blocks ∧
            ∀ line, last line ≠ none → cache line = none → line ∈ cells := by
  classical
  intro ended member rejected
  obtain ⟨last, same, held⟩ := missing_of_rejected a table purpose profile hearing decision
    speaker naturals roles claimType transcriptType outputType witnessType keys claim witness typed
    speaks only decides complete given related readable tie decisive drawn fallback spare cache
    ended member rejected
  refine ⟨last, same, held, ?_⟩
  obtain ⟨lastSides, sameSides, agreeSides⟩ := lineSides a table purpose profile hearing decision
    speaker naturals roles claimType transcriptType outputType witnessType keys claim witness typed
    speaks only decides given cache ended member
  have unified : lastSides = last := a.state_injective (sameSides.symm.trans same)
  subst unified
  rw [honest_eq a table purpose profile hearing decision speaker naturals roles claimType
    transcriptType outputType witnessType keys claim witness typed given] at member
  erw [StateT.run_map, support_map] at member
  obtain ⟨run, inside, rfl⟩ := member
  let answer : ByteArray → Seed width capacity := fun line => (lastSides line).getD fallback
  have agrees : Agrees answer lastSides := fun line seed holds => by simp [answer, holds]
  let choose := lineChoose a.model.interpretation profile
    (lineDraw a.model.interpretation width capacity)
    (fun said => answer ⟨(addressCell (lineRoot purpose profile width capacity hearing decision
      naturals.length [claimType, transcriptType, outputType] []).data.toList
      (lineInput a.model.interpretation profile naturals claim given.1 given.2.1) said).toArray⟩)
    fun _ _ => Classical.ofNonempty
  have passes := complete.spoken_passes related choose
  rcases spoken : ((valueInteraction a.model.interpretation hearing decision naturals
      claim).hearing given.2.1).spokenPath (complete.speak given.2.1 given.2.2.1) choose [] with
    _ | ⟨path, transcript⟩
  · rw [spoken] at passes
    exact passes.elim
  obtain ⟨own, along, reached, -, -⟩ := Hearing.spokenPath_reaches _ choose _ [] path transcript
    spoken
  rw [List.nil_append] at along
  subst along
  obtain ⟨result, said⟩ := tie choose path transcript spoken
  obtain ⟨starts, counted, covers⟩ := blockStarts_atMost path _ [] blocks transcript reached
    (by simp only [Path.coinsSince, List.foldl_nil, ↓reduceIte]; exact atMost)
  obtain ⟨middle, middleIn, after⟩ := mem_run_bind inside
  have writer := writer_cells table profile _ _ (fun _ _ => Classical.ofNonempty) _
    (speaks given.2.1 given.2.2.1) [] ⟨[], none⟩ cache (fun _ _ => rfl) middle middleIn
  rcases after with ⟨which, isError, rfl⟩ | ⟨value, isOk, rest⟩
  · obtain ⟨-, chooserPart⟩ := writer lastSides same answer agrees
    obtain ⟨cellsPart, -⟩ := chooserPart result path said
    refine ⟨starts.map fun before => ⟨(addressCell (lineRoot purpose profile width capacity
      hearing decision naturals.length [claimType, transcriptType, outputType] []).data.toList
      (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)
      (chunksOf a.model.interpretation profile before)).toArray⟩, by simpa using counted,
      fun line holds fresh => ?_⟩
    obtain ⟨before, type, coin, tail, split, atStart, rfl⟩ := cellsPart line holds fresh
    have inside := covers before type coin tail split (by simpa using atStart)
    exact List.mem_map.mpr ⟨before, by simpa using inside, rfl⟩
  · exfalso
    obtain ⟨lastWriter, sameWriter, -⟩ := follows_writer table profile _ _ _
      (speaks given.2.1 given.2.2.1) _ cache middle middleIn
    obtain ⟨atRest, followsRest⟩ := follows_lineProcess table profile _ _ _ _ (only given.2.1)
      (decides given.2.1) value.2.proof
    rw [sameWriter] at rest
    obtain ⟨lastRest, sameRest, agreeRest⟩ := followsRest lastWriter run rest
    have unified : lastRest = lastSides := a.state_injective (sameRest.symm.trans same)
    subst unified
    obtain ⟨agreesWriter, -⟩ := agreeRest answer agrees
    obtain ⟨-, chooserPart⟩ := writer lastWriter sameWriter answer agreesWriter
    obtain ⟨-, hitsPart⟩ := chooserPart result path said
    obtain ⟨valueReturned, returned⟩ := sidesAt_returns_of_hits profile _ _ complete related readable _
      (only given.2.1) tie (decides given.2.1) decisive answer fun path' transcript' spoken' => by
        rw [spoken] at spoken'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj spoken')
        intro before type coin tail split
        simpa using hitsPart ⟨_, isOk⟩ before type coin tail (by simpa using split)
    obtain ⟨outcome, sides, reads⟩ := agreeSides answer agrees
    rw [returned] at sides
    cases outcome with
    | ok same =>
      rw [rejected] at reads
      simp [accepts, verdict] at reads
    | error which => exact exit_ne_pure which _ sides.symm

/-- Along a path where a hearing process that allows no block ends, no coin is drawn. -/
theorem no_coin_of_blocksAtMost_zero {Message CoinType Transcript : Type}
    {Coin : CoinType → Type} [DecidableEq CoinType] :
    (path : Path Message CoinType Coin) → (hearing : Hearing Message CoinType Coin Transcript) →
    hearing.blocksAtMost 0 → (transcript : Transcript) →
    hearing.advance path = some (.done transcript) →
    ∀ before type value rest, path = before ++ .coin type value :: rest → False
  | [], _, _, _, _ => by
    intro before _ _ _ split
    simp at split
  | .heard message :: rest, hearing, bounded, transcript, reached => by
    intro before type value tail split
    cases hearing with
    | hear next =>
      simp only [Hearing.advance] at reached
      cases before with
      | nil => simp at split
      | cons first after =>
        simp only [List.cons_append, List.cons.injEq] at split
        exact no_coin_of_blocksAtMost_zero rest (next message) (bounded message) transcript
          reached after type value tail split.2
    | done => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | coin => simp [Hearing.advance] at reached
  | .coin said value :: rest, hearing, bounded, transcript, reached => by
    intro before type coin tail split
    cases hearing with
    | coin => simp [Hearing.blocksAtMost] at bounded
    | done => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | hear => simp [Hearing.advance] at reached

/-- **The goal of completeness of a scheme deployed over the line**, where a slot can miss a
coin, from a record of perfect completeness of the two programs that projection gives of its
claim's stage, heard over universal values, at the scheme's relation, and the tie of its speaking
group's program to the record's prover.

The hypotheses up to `decisive` are those of `complete_of_line`. The hearing of every claim
allows at most `blocks` blocks; a seed is missing with at most the chance `miss`; and every coin
of every path along which the hearing ends is one that every slot decodes at every seed that is
not missing. The goal's error is at least the number of queries of the hash that the budget
allows and `blocks`, times `miss`.

A player wins only where the honest run at a related claim does not accept, and then the run
leaves a cache that holds a missing seed and at most `blocks` cells that the player did not ask
(`rejected_leaves`); a player within the budget asks at most its number of cells, so it wins with
at most the bound (`Demonstrandum.OracleTable.search_missing`). Where every seed is missing,
either the hearing allows no block and draws no coin, and the line adds no error, or `miss` is at
least one and the bound is at least one. -/
theorem complete_of_line_missing (a : OracleTable v ByteArray (Seed width capacity))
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
    (blocks : Nat)
    (atMost : ∀ stated,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
        stated).blocksAtMost blocks)
    (missing : Seed width capacity → Prop) (miss : ENNReal)
    (rare : Pr{let seed ← $ᵗ (Seed width capacity)}[missing seed] ≤ miss)
    (drawn : ∀ stated path transcript,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
        stated).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, ¬ missing seed →
          (lineDraw a.model.interpretation width capacity (Path.coinsSince before) type
            seed).isSome)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound ∧
        ((budget a.charge + blocks : Nat) : ENNReal) * miss ≤ bound) :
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
  have choice : (∃ (missing' : Seed width capacity → Prop) (miss' : ENNReal),
      Pr{let seed ← $ᵗ (Seed width capacity)}[missing' seed] ≤ miss' ∧ miss' ≤ miss ∧
      (∀ stated path transcript,
        ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
          stated).advance path = some (.done transcript) →
        ∀ before type value rest, path = before ++ .coin type value :: rest →
          ∀ seed, ¬ missing' seed →
            (lineDraw a.model.interpretation width capacity (Path.coinsSince before) type
              seed).isSome) ∧
      ∃ fallback, ¬ missing' fallback) ∨ (1 ≤ miss ∧ 0 < blocks) := by
    by_cases spare : ∃ fallback, ¬ missing fallback
    · exact .inl ⟨missing, miss, rare, le_rfl, drawn, spare⟩
    · have everything : ∀ seed, missing seed := fun seed =>
        by_contra fun kept => spare ⟨seed, kept⟩
      rcases Nat.eq_zero_or_pos blocks with none | some
      · refine .inl ⟨fun _ => False, 0, by simp, by simp,
          fun stated path transcript reached before type value rest split => ?_, default, id⟩
        exact (no_coin_of_blocksAtMost_zero path _ (none ▸ atMost stated) transcript reached
          before type value rest split).elim
      · refine .inr ⟨?_, some⟩
        calc (1 : ENNReal) = Pr{let seed ← $ᵗ (Seed width capacity)}[missing seed] := by
              simp only [everything, SampleableType.prEvent_uniformSample]
              rw [Finset.filter_true_of_mem fun _ _ => trivial, Finset.card_univ,
                ENNReal.div_self (by simp) (ENNReal.natCast_ne_top _)]
          _ ≤ miss := rare
  refine ⟨completeness, by rw [property]; simp [Demonstrandum.property], fun budget =>
    ⟨_, by
      rw [unconstructed]
      exact completeness_of_generated a.model scheme generated proving bare offline convention
        budget,
      by rw [unconstructed]; simp, fun player within => ⟨[], by rw [alone]; rfl,
        by rw [alone]; exact .nil, ?_⟩⟩⟩
  obtain ⟨bound, valued, enough⟩ := stated budget
  refine ⟨bound, valued, ?_⟩
  show (a.model.search _).advantage player ≤ bound
  rcases choice with ⟨missing', miss', rare', below, drawn', fallback, spare⟩ | ⟨large, some⟩
  · refine le_trans (a.search_missing installed _
      (fun given => (simulateQ (senderTheory a.model.interpretation profile
          table.installation.admitted
          (lineRoot purpose profile width capacity hearing decision scheme.naturals.length
            [stage.source.signature.claim, stage.source.signature.transcript,
              stage.source.signature.output] []).data.toList
          (lineInput a.model.interpretation profile scheme.naturals claim given.1 given.2.1))
          (meaning a.model.interpretation speaker
            (scheme.naturals ++ List.range stage.source.signature.roles.length)
            [encode a.model.interpretation.carrier claim given.2.1,
              encode a.model.interpretation.carrier witness given.2.2.1])).run ⟨[], none⟩ >>=
        fun ended => lineProcess a.model.interpretation profile table.installation.admitted
          (lineRoot purpose profile width capacity hearing decision scheme.naturals.length
            [stage.source.signature.claim, stage.source.signature.transcript,
              stage.source.signature.output] []).data.toList
          (lineInput a.model.interpretation profile scheme.naturals claim given.1 given.2.1)
          (meaning a.model.interpretation hearing scheme.naturals
            [encode a.model.interpretation.carrier claim given.2.1])
          (fun transcript => meaning a.model.interpretation decision scheme.naturals
            [encode a.model.interpretation.carrier claim given.2.1, transcript])
          ended.2.proof)
      (fun given outcome => decide (relates a.model.interpretation scheme.relation scheme.naturals
        [encode a.model.interpretation.carrier claim given.2.1,
          encode a.model.interpretation.carrier witness given.2.2.1]) && !accepts outcome)
      (fun given => ?_) missing' miss' rare' blocks ?_ budget player within)
      (le_trans (by gcongr) enough)
    · dsimp only
      erw [honest_eq a table purpose profile hearing decision speaker scheme.naturals
        stage.source.signature.roles.length stage.source.signature.claim
        stage.source.signature.transcript stage.source.signature.output witnessType _ claim witness
        typed given, bind_map_left, bind_pure_comp]
      rfl
    · intro given cache ended member won
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at won
      obtain ⟨related, rejected⟩ := won
      have inHonest : (accepts ended.1, ended.2) ∈ support ((a.model.honest
          (lineEntry purpose profile width capacity hearing decision scheme.naturals.length
            [stage.source.signature.claim, stage.source.signature.transcript,
              stage.source.signature.output] [])
          (senderInstance (lineRoot purpose profile width capacity hearing decision
            scheme.naturals.length [stage.source.signature.claim,
              stage.source.signature.transcript, stage.source.signature.output] []) profile width
            capacity speaker scheme.naturals.length stage.source.signature.roles.length
            [stage.source.signature.claim, witnessType, speaker.signature.result]
            (speaker.signature.interface.keys.filter (!Core.isInteraction ·)))
          scheme.naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
            encode a.model.interpretation.carrier claim given.2.1]
          (encode a.model.interpretation.carrier witness given.2.2.1)).run (a.state cache)) := by
        rw [honest_eq a table purpose profile hearing decision speaker scheme.naturals
          stage.source.signature.roles.length stage.source.signature.claim
          stage.source.signature.transcript stage.source.signature.output witnessType _ claim
          witness typed given]
        erw [StateT.run_map, support_map]
        exact ⟨ended, member, rfl⟩
      exact rejected_leaves a table purpose profile hearing decision speaker scheme.naturals
        stage.source.signature.roles.length stage.source.signature.claim
        stage.source.signature.transcript stage.source.signature.output witnessType _ claim witness
        typed speaks only decides complete given related (readable given.2.1 given.2.2.1)
        (tie _ _ related) (decisive given.2.1) (drawn' given.2.1) fallback spare blocks
        (atMost given.2.1) cache _ inHonest rejected
  · calc (a.model.search _).advantage player ≤ 1 := tsub_le_self.trans (prEvent_le_one _)
      _ ≤ ((budget a.charge + blocks : Nat) : ENNReal) * miss := by
        calc (1 : ENNReal) = 1 * 1 := (one_mul 1).symm
          _ ≤ _ := mul_le_mul' (by exact_mod_cast (by omega : 1 ≤ budget a.charge + blocks)) large
      _ ≤ bound := enough

end

end QuodLibrary.Transport
