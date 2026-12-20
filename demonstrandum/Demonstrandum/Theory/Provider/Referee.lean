module

public import Demonstrandum.Theory.Provider.Package
public import Demonstrandum.Theory.Provider.Split
import Demonstrandum.Theory.Commitment.Notes

/-!
# The referee of a provider's committed game

The committed game of a provider is read after one play of the given player in the world of a
package's committed game, which logs the primitive and takes note of the commitments of each
cell asked (`Provider.committed_advantage_noted`). Where the opening phase hears before it
draws a coin, the replay of the compiled interaction, with its path forgotten, walks the
interaction along the heard values to its end and then replays the opening phase on the values
after it (`Provider.replayOpened`, `Provider.replay_compile_eq_replayOpened`); the walk keeps
the handles of the values up to the end (`splitAtEnd_positioned_filter`).

At the transcript and what the opening phase opened, the verdict at the state of the
primitive says yes no more often than two verdicts together, where every label extracts and the
tables of the check answer within the handles (`Provider.verdict_le_of_extracts`): the ideal
decision at the commitments, each beside the payload extracted from the log at which it was
seen, accepts a claim that is not valid; or the table that the check gives breaks the provider
at the names of the commitments (`Provider.brokenVerdict`), which is the verdict of the
provider's game at one opening (`Provider.game_verdict_one`). A table that answers a name
holding no commitment of the label asked would let the compiled decision accept where the ideal
one refuses, at no commitment that the provider's game reads: so the tables answer within the
handles (`Provider.AnswersWithin`).
The advantage of the provider's game at one opening is so the chance that, after one play of
its player at a claim of one opening, the replay of the opening phase at the claim's
commitments reaches an opening at which the table of the check breaks the provider
(`Provider.game_advantage_one`).
Where the table answers every position of every commitment as the payload extracted for it is read, the compiled decision
is the ideal one; where it does not, the provider is broken. At one noted play, the committed
referee is bounded so by the two referees after the walk and the replay of the opening phase
(`Provider.referee_le_of_extracts`), since the transcript of the interaction has at most as many
commitments as there are heard values.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

section Mapped

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

public section

/-- A process and the process with its transcript through a function hear alike, through no
map of heard values. -/
theorem Hearing.along_map (through : Transcript → Later) :
    ∀ hearing : Hearing Message CoinType Coin Transcript,
      Hearing.Along id through hearing (hearing.map through)
  | .done transcript => .done transcript
  | .reject => .reject
  | .hear next => .hear fun message => Hearing.along_map through (next message)
  | .coin type next => .coin type fun value => Hearing.along_map through (next value)

/-- The replay of a process with its transcript through a function is the replay of the
process, its transcript through the function. -/
theorem replay_map {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    (through : Transcript → Later) (hearing : Hearing Message CoinType Coin Transcript)
    (before rest : List Message) :
    replay draw cell (hearing.map through) before rest =
      Option.map (fun found => (found.1, through found.2)) <$>
        replay draw cell hearing before rest := by
  have along := replay_along draw cell rest (Hearing.along_map through hearing) before
  simp only [List.map_id_fun, id_eq] at along
  rw [along]
  congr 1
  funext found
  rcases found with _ | ⟨path, transcript⟩
  · rfl
  · simp only [Option.map_some]
    rw [Path.map_eq_self id path fun _ _ => rfl]

end

end Mapped

section Seen

variable {ι : Type} {hash : OracleSpec.{0, 0} ι} {Label : Type} {Com : Label → Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]

public section

/-- A commitment among those taken note of has, afterwards, the log it was seen with, or the
log of the note where it was not seen. -/
theorem Seen.lookup_note_of_mem (log : QueryLog hash) {entry : (label : Label) × Com label} :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com), entry ∈ more →
      (seen.note log more).lookup entry = some ((seen.lookup entry).getD log)
  | _, [], member => absurd member List.not_mem_nil
  | seen, other :: rest, member => by
    simp only [Seen.note]
    by_cases same : entry = other
    · subst same
      rw [Seen.lookup_note_of_isSome log _ rest (by split <;> simp_all [List.lookup_append])]
      split
      · next found =>
        obtain ⟨value, lookup⟩ := Option.isSome_iff_exists.mp found
        simp [lookup]
      · next missing =>
        rw [Option.not_isSome_iff_eq_none] at missing
        simp [List.lookup_append, missing]
    · have inside : entry ∈ rest := by
        rcases List.mem_cons.mp member with equal | inside
        · exact absurd equal same
        · exact inside
      rw [Seen.lookup_note_of_mem log _ rest inside]
      split
      · rfl
      · rw [List.lookup_append]
        have apart : (entry == other) = false := beq_eq_false_iff_ne.mpr same
        cases found : seen.lookup entry <;> simp [List.lookup, apart]

/-- Two notes at one log of commitments that hold one commitment give it one log. -/
theorem Seen.logOf_note_of_mem (log : QueryLog hash) (seen : Seen hash Label Com)
    {first second : Handles Label Com} {entry : (label : Label) × Com label}
    (inFirst : entry ∈ first) (inSecond : entry ∈ second) :
    (seen.note log first).logOf entry = (seen.note log second).logOf entry := by
  simp only [Seen.logOf, Seen.lookup_note_of_mem log seen first inFirst,
    Seen.lookup_note_of_mem log seen second inSecond]

end

end Seen

section Verdicts

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]

open Classical in
/-- The verdict of the provider's game at one opening of commitments, at a trace of the
primitive: where there are at most `messages` commitments, the table that the check gives
breaks the provider at them, seen at the logs at which they were taken note of. -/
@[expose] public noncomputable def Provider.brokenVerdict
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (messages : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (trace : CommitmentPackage.Trace τ prim Label Com)
    (handles : Handles Label Com) (opened : P.Opened) : ProbComp Bool :=
  if handles.length ≤ messages then
    (fun checked => decide (P.Broken handles (trace.2.2.note trace.2.1 handles)
        checked.toList)) <$>
      (simulateQ (CommitmentPackage.logged world) (P.check handles opened).run).run' trace
  else pure false

public section

/-- The verdict of the provider's game (`Provider.gameVerdict`) at one opening, at the state
at which the player left the primitive, is `Provider.brokenVerdict` there, at the commitments
of the claim. -/
theorem Provider.game_verdict_one
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) {Context : Type}
    (messages : Nat) (world : QueryImpl prim (StateT τ ProbComp))
    (left : CommitmentPackage.Trace τ prim Label Com) (claim : Context × Handles Label Com × Nat)
    (once : claim.2.2 ≤ 1) (path : Path Plain CoinType Coin) (opened : P.Opened) :
    (P.gameVerdict messages 1 world left claim path [opened] ()).run' left =
      P.brokenVerdict messages world left claim.2.1 opened := by
  by_cases fewer : claim.2.1.length ≤ messages
  · simp only [Provider.gameVerdict, fewer, once, and_self, ↓reduceIte, Provider.brokenVerdict]
    simp only [List.mapM_cons, List.mapM_nil, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      map_bind, bind_assoc, pure_bind, map_pure, Functor.map_map]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun found => ?_
    rcases found with ⟨_ | table, state⟩ <;> rfl
  · simp [Provider.gameVerdict, fewer, Provider.brokenVerdict]

omit [∀ label, DecidableEq (Com label)] in
/-- The compiled decision under a world of the primitive: the check against the commitments
heard, and then, at the table that it gives, the old decision at names answered from the
table. -/
theorem Provider.run_simulateQ_decision
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    {σ : Type} (world : QueryImpl prim (StateT σ ProbComp)) (claim : Claim) (view : View)
    (handles : Handles Label Com) (opened : P.Opened) (state : σ) :
    (simulateQ world ((P.compile most names).decision claim ((view, handles), opened)).run).run
        state =
      (fun found : Option _ × σ => (found.1.bind fun table =>
          (simulateQ (tableAnswers table) (names.decision claim view).run).join, found.2)) <$>
        (simulateQ world (P.check handles opened).run).run state := by
  simp only [Provider.compile, OptionT.run_bind, Option.elimM, simulateQ_bind, StateT.run_bind,
    map_eq_bind_pure_comp]
  refine bind_congr fun found => ?_
  rcases found with ⟨_ | table, state'⟩
  · rfl
  · simp only [Option.elim_some, decideWith, OptionT.run_mk, simulateQ_answerFrom]
    simp

omit [∀ label, DecidableEq (Com label)] in
/-- **A table that answers each name as the payload of the commitment held there decides as the
ideal decision.** Where a table answers a position of a name only where the name holds a
commitment of the label asked, and then as the payload beside that commitment reads, a process
that asks names gives with the table only what it gives with the payloads read. -/
theorem simulateQ_tableAnswers_held
    (read : (label : Label) → Payload label → Position label → Reply label)
    (table : AnswerTable Label (Name Label) Position Reply)
    (pay : (label : Label) → Com label → Payload label) (handles : Handles Label Com)
    (held : ∀ label name position reply, table label name position = some reply →
      ∃ commitment, handles[name]? = some ⟨label, commitment⟩ ∧
        reply = read label (pay label commitment) position)
    {Result : Type} (result : Result) :
    (computation : OracleComp (Queries Label (Name Label) Position Reply) (Option Result)) →
    (simulateQ (tableAnswers table) computation).join = some result →
      (simulateQ (reads read)
        (Option.join <$> (simulateQ (byPosition (handles.map fun entry =>
          (⟨entry.1, (entry.2, pay entry.1 entry.2)⟩ : (label : Label) × Salted Com Payload label)))
          computation).run)).run = some result := by
  intro computation
  induction computation using OracleComp.inductionOn with
  | pure value =>
    simp
  | query_bind asked continuation same =>
    obtain ⟨label, name, position⟩ := asked
    simp only [simulateQ_bind, simulateQ_spec_query]
    have answer : (tableAnswers table) ⟨label, (name, position)⟩ = table label name position := rfl
    rw [answer]
    rcases given : table label name position with _ | reply
    · intro wrong
      simp at wrong
    · obtain ⟨commitment, found, rfl⟩ := held label name position _ given
      have asksIdeal : (byPosition (Reply := Reply) (handles.map fun entry =>
          (⟨entry.1, (entry.2, pay entry.1 entry.2)⟩ :
            (label : Label) × Salted Com Payload label))) ⟨label, (name, position)⟩ =
          OptionT.lift (liftM ((Queries Label (Salted Com Payload) Position Reply).query
            ⟨label, ((commitment, pay label commitment), position)⟩)) := by
        simp [byPosition, List.getElem?_map, found]
      simp only [OptionT.run_bind, Option.elimM, simulateQ_bind, asksIdeal, OptionT.run_lift,
        map_bind, simulateQ_spec_query]
      have readIdeal : (reads read) ⟨label, ((commitment, pay label commitment), position)⟩ =
          read label (pay label commitment) position := rfl
      rw [readIdeal]
      intro holds
      exact same _ (by simpa using holds)

open Classical in
/-- **The case split of an accepted run.** At a transcript of the interaction with at most
`messages` commitments and what the opening phase opened, the verdict of the committed game at
the state of the primitive says yes no more often than the ideal decision, at the commitments
each beside the payload extracted from its log, accepts a claim that is not valid, and the
verdict of the provider's game at the commitments together. Every label extracts, the tables of
the check answer within the handles, and the logs of the commitments agree with those that the
provider's game takes note of. -/
theorem Provider.verdict_le_of_extracts
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (inHandles : P.AnswersWithin) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (messages : Nat) (world : QueryImpl prim (StateT τ ProbComp)) (valid : Claim → Prop)
    (trace : CommitmentPackage.Trace τ prim Label Com) (claim : Claim)
    (path : Path (Heard Plain Label Com) CoinType Coin) (view : View)
    (handles : Handles Label Com) (opened : P.Opened) (fewer : handles.length ≤ messages)
    (seen : Seen prim Label Com)
    (agrees : ∀ entry ∈ handles,
      seen.logOf entry = (trace.2.2.note trace.2.1 handles).logOf entry) :
    Pr{let outcome ← (P.verdict most names world valid trace.1 claim path ((view, handles), opened)
        ()).run' trace.1}[outcome = true] ≤
      Pr{let outcome ← (pure (decide ((names.acceptance.ideal Com P.read).accepts claim
          (view, handles.map fun entry =>
            (⟨entry.1, (entry.2, extract entry.1 entry.2 (seen.logOf entry))⟩ :
              (label : Label) × Salted Com Payload label)) () ∧ ¬ valid claim)) :
          ProbComp Bool)}[outcome = true] +
        Pr{let outcome ← P.brokenVerdict messages world trace handles opened}[outcome = true] := by
  simp only [Provider.verdict, Provider.brokenVerdict, fewer, ↓reduceIte, StateT.run'_eq,
    StateT.run_bind, Provider.run_simulateQ_decision, StateT.run_pure, map_bind, map_pure]
  rw [← inHandles handles opened]
  simp only [OptionT.run_map, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [← CommitmentPackage.logged_run_forget world _ trace]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  simp only [bind_pure_comp]
  refine prEvent_map_le_pure_add_map _ _ _ _ fun found _ holds => ?_
  simp only [decide_eq_true_eq, Prod.map_fst, id] at holds ⊢
  obtain ⟨decided, invalid⟩ := holds
  rcases tableFound : found.1 with _ | raw
  · simp [tableFound] at decided
  · simp only [tableFound, Option.map_some, Option.bind_some] at decided ⊢
    obtain ⟨output, decidedSome⟩ := Option.isSome_iff_exists.mp decided
    by_cases faithful : ∀ name entry, handles[name]? = some entry → ∀ position reply,
        AnswerTable.within handles raw entry.1 name position = some reply →
          reply = P.read entry.1 (extract entry.1 entry.2 (seen.logOf entry)) position
    · refine Or.inl ⟨?_, invalid⟩
      have ideal := simulateQ_tableAnswers_held P.read (AnswerTable.within handles raw)
        (fun label commitment => extract label commitment (seen.logOf ⟨label, commitment⟩))
        handles (fun label name position reply answered => by
          simp only [AnswerTable.within] at answered
          rcases found : handles[name]? with _ | ⟨other, commitment⟩
          · simp [found] at answered
          · rw [found] at answered
            by_cases same : other = label
            · subst same
              refine ⟨commitment, rfl, faithful name _ found position reply ?_⟩
              simpa [AnswerTable.within, found] using answered
            · simp [same] at answered)
        output (names.decision claim view).run decidedSome
      simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
        NamedInteraction.acceptance, decideWith_map, OptionT.run_map, simulateQ_map]
      simp only [decideWith, OptionT.run_mk]
      rw [Id.run_map, ideal]
      rfl
    · push Not at faithful
      obtain ⟨name, entry, found, position, reply, answered, differs⟩ := faithful
      refine Or.inr ((Provider.broken_iff_of_extracts P extract extracts handles _ _).mpr
        ⟨AnswerTable.within handles raw, by simp, name, entry, found, position, reply, answered,
          ?_⟩)
      rwa [← agrees entry (List.mem_of_getElem? found)]

end

end Verdicts

section Committed

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]

/-- The opening phase after the interaction, at its transcript: the opening phase at the
commitments of the transcript, reading plain values, with the transcript beside what it
opened. -/
@[expose] public def Provider.afterInteraction
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (most : Label → Nat)
    (transcript : View × Handles Label Com) :
    Hearing (Heard Plain Label Com) CoinType Coin ((View × Handles Label Com) × P.Opened) :=
  ((P.opening transcript.2 most).reading plainOnly).map fun opened => (transcript, opened)

/-- What the replay of the compiled interaction gives, with its path forgotten: the walk of the
interaction along the heard values to its end, and then the replay of the opening phase on the
values after it. -/
@[expose] public noncomputable def Provider.replayOpened [DecidableEq Plain] [DecidableEq Claim]
    [∀ type, SampleableType (Coin type)]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (claim : Claim) (heard : List (Heard Plain Label Com)) :
    StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ProbComp
      (Option ((View × Handles Label Com) × P.Opened)) :=
  splitAtEnd drawing.draw
      (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (claim, before))
      ((names.over Com).hearing claim) [] heard >>=
    replayAfterSplit drawing.draw
      (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (claim, before))
      (P.afterInteraction most)

public section

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] in
/-- Where the opening phase hears before it draws a coin, the opening phase after the
interaction does not stand at a coin. -/
theorem Provider.afterInteraction_atCoin
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (most : Label → Nat)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (transcript : View × Handles Label Com) :
    (P.afterInteraction most transcript).atCoin = false := by
  have first := hearsFirst transcript.2
  unfold Provider.afterInteraction
  cases found : P.opening transcript.2 most with
  | coin type next =>
    rw [found] at first
    exact first.elim
  | _ => simp [Hearing.reading, Hearing.map, Hearing.atCoin]

variable [DecidableEq Plain] [DecidableEq Claim] [∀ type, SampleableType (Coin type)]

/-- **The committed game after one noted play.** The committed game's advantage is read after
one play of the given player in the world of a package's committed game, which logs the
primitive and takes note of the commitments among the first `messages` values of each cell
asked: the heard values are replayed over the table that the play left, and the verdict is
read at the state of the primitive. -/
theorem Provider.committed_advantage_noted
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (P.committed most names drawing world start classes valid).advantage player =
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
        fun played =>
          (replay drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (played.1.1, before))
            ((P.compile most names).hearing played.1.1) [] played.1.2.1).run' played.2.2 >>=
          fun replayed => replayed.elim (pure false) fun found =>
            (P.verdict most names world valid played.2.1.1 played.1.1 found.1 found.2 ()).run'
              played.2.1.1}[outcome = true] := by
  simp only [Provider.committed]
  rw [stateRestoration_advantage, ← map_run_simulateQ_eq_of_query_map_eq _ _ _
    (CommitmentPackage.committedWorld_forget world messages) (player ()) ((start, [], []), ∅),
    bind_map_left]
  rfl

/-- The replay of the compiled interaction, with its path forgotten, is the walk of the
interaction to its end and the replay of the opening phase after it, where the opening phase
hears before it draws a coin. -/
theorem Provider.replay_compile_eq_replayOpened
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (most : Label → Nat)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (claim : Claim) (heard : List (Heard Plain Label Com)) :
    Option.map Prod.snd <$> replay drawing.draw
        (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
          (claim, before))
        ((P.compile most names).hearing claim) [] heard =
      P.replayOpened most names drawing claim heard :=
  replay_bind_split (m := StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache
    ProbComp) drawing.draw _ (P.afterInteraction most) (P.afterInteraction_atCoin most hearsFirst)
    _ [] heard

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] [DecidableEq Plain] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)] in
/-- One opening heard: the opening phase, with what it opened as the one opening. -/
theorem Provider.openings_one
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (handles : Handles Label Com) (most : Label → Nat) :
    P.openings handles most 1 = (P.opening handles most).map fun opened => [opened] := by
  rw [Hearing.map_eq_bind]
  rfl

omit [DecidableEq Claim] in
open Classical in
/-- **The provider's game at one opening.** Its advantage is read after the player's play in
the world of the game: where the claim asks one opening, the opening phase is replayed on the
values that the player gave over the table that the play left, and the player has won where
the table of the check breaks the provider at the commitments of the claim, seen at the logs of
their declarations (`Provider.brokenVerdict`), at the state of the primitive as the play left
it. A claim of any other number of openings does not win. -/
theorem Provider.game_advantage_one [∀ label, DecidableEq (Payload label)]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (Context : Type)
    [DecidableEq Context] (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (player : Unit → OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells (Context × Handles Label Com × Nat) Plain drawing.Seed)
      ((Context × Handles Label Com × Nat) × List Plain × Unit)) :
    (P.game Context most messages 1 drawing world start classes).advantage player =
      Pr{let outcome ← (simulateQ (tableWorld (CommitmentPackage.extractionWorld world)
          fun _ state => state) (player ())).run ((start, [], []), ∅) >>= fun played =>
        if played.1.1.2.2 = 1 then
          (replay drawing.draw (fun before =>
              (Cells (Context × Handles Label Com × Nat) Plain drawing.Seed).randomOracle
                (played.1.1, before))
            (P.opening played.1.1.2.1 most) [] played.1.2.1).run' played.2.2 >>= fun replayed =>
          replayed.elim (pure false) fun found =>
            P.brokenVerdict messages world played.2.1 played.1.1.2.1 found.2
        else pure false}[outcome = true] := by
  simp only [Provider.game]
  rw [stateRestoration_advantage]
  refine EvalDistEq.prEvent_eq (EvalDistEq.bind_right _ fun played => ?_) _
  obtain ⟨⟨⟨context, handles, count⟩, plains, ⟨⟩⟩, trace, table⟩ := played
  dsimp only
  rcases count with _ | _ | count
  · simp only [zero_ne_one, ↓reduceIte, Provider.openings]
    cases plains with
    | nil =>
      simp [replay_done_nil, Provider.gameVerdict, Provider.not_broken_nil]
    | cons first rest =>
      simp [replay_done_cons]
  · simp only [zero_add, ↓reduceIte, Provider.openings_one, replay_map, StateT.run'_eq,
      StateT.run_map, Functor.map_map, bind_map_left]
    refine evalDistEq_of_eq (bind_congr fun replayed => ?_)
    rcases replayed with ⟨_ | ⟨path, opened⟩, after⟩
    · rfl
    · exact P.game_verdict_one messages world trace (context, handles, 1) le_rfl path opened
  · have many : ¬ count + 1 + 1 ≤ 1 := by omega
    simp only [show count + 1 + 1 ≠ 1 by omega, ↓reduceIte]
    refine (EvalDistEq.bind_right _ fun replayed => ?_).trans (OracleComp.EvalDistEq.bind_const _ _)
    rcases replayed with _ | found
    · exact EvalDistEq.rfl
    · simp [Provider.gameVerdict, many]

open Classical in
/-- **The committed referee at one noted play, where every label extracts.** The committed
referee says yes no more often than the ideal decision, at the commitments of the transcript
each beside the payload extracted from the log at which the play saw it, accepts a claim that
is not valid, and the verdict of the provider's game at the commitments of the transcript and
what the opening phase opened, together. The tables of the check answer within the handles, the
compiled interaction hears at most `messages` values and its opening phase hears before it draws
a coin. -/
theorem Provider.referee_le_of_extracts
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (inHandles : P.AnswersWithin) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp))
    (valid : Claim → Prop) (claim : Claim) (heard : List (Heard Plain Label Com))
    (trace : CommitmentPackage.Trace τ prim Label Com)
    (cache : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) :
    Pr{let outcome ← (replay drawing.draw (fun before =>
          (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
        ((P.compile most names).hearing claim) [] heard).run' cache >>= fun replayed =>
        replayed.elim (pure false) fun found =>
          (P.verdict most names world valid trace.1 claim found.1 found.2 ()).run'
            trace.1}[outcome = true] ≤
      Pr{let outcome ← (P.replayOpened most names drawing claim heard).run' cache >>=
          fun opened => opened.elim (pure false) fun found =>
            pure (decide ((names.acceptance.ideal Com P.read).accepts claim
              (found.1.1, found.1.2.map fun entry =>
                (⟨entry.1, (entry.2, extract entry.1 entry.2
                  ((trace.2.2.note trace.2.1 (Heard.handles (heard.take messages))).logOf
                    entry))⟩ : (label : Label) × Salted Com Payload label)) () ∧
              ¬ valid claim))}[outcome = true] +
        Pr{let outcome ← (P.replayOpened most names drawing claim heard).run' cache >>=
          fun opened => opened.elim (pure false) fun found =>
            P.brokenVerdict messages world trace found.1.2 found.2}[outcome = true] := by
  rcases Nat.lt_or_ge messages heard.length with long | short
  · rw [replay_eq_none_of_heardAtMost drawing.draw _ heard _ [] messages (atMost claim) long]
    refine le_trans (le_of_eq ?_) zero_le
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map, bind_map_left, Option.elim_none,
      map_bind, OracleComp.prEvent_bind_const, prEvent_pure]
    simp
  have opened : Option.map Prod.snd <$> (replay drawing.draw (fun before =>
      (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
      ((P.compile most names).hearing claim) [] heard).run' cache =
        (P.replayOpened most names drawing claim heard).run' cache := by
    rw [← Provider.replay_compile_eq_replayOpened P most hearsFirst]
    simp [StateT.run'_eq, StateT.run_map]
  have forget : ((replay drawing.draw (fun before =>
      (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
      ((P.compile most names).hearing claim) [] heard).run' cache >>= fun replayed =>
        replayed.elim (pure false) fun found =>
          (P.verdict most names world valid trace.1 claim found.1 found.2 ()).run' trace.1) =
      (P.replayOpened most names drawing claim heard).run' cache >>= fun opened =>
        opened.elim (pure false) fun found =>
          (P.verdict most names world valid trace.1 claim [] found ()).run' trace.1 := by
    rw [← opened, bind_map_left]
    refine bind_congr fun replayed => ?_
    rcases replayed with _ | ⟨path, found⟩ <;> rfl
  rw [forget]
  have unfolded : ∀ (continuation : Option ((View × Handles Label Com) × P.Opened) → ProbComp Bool),
      (P.replayOpened most names drawing claim heard).run' cache >>= continuation =
        (splitAtEnd drawing.draw (fun before =>
            (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
          ((names.hearing claim).positioned []) [] heard).run cache >>= fun split =>
          (replayAfterSplit drawing.draw (fun before =>
            (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
            (P.afterInteraction most) split.1).run' split.2 >>= continuation := by
    intro continuation
    simp only [Provider.replayOpened, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
    rfl
  rw [unfolded, unfolded, unfolded]
  refine prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun split member => ?_
  rw [splitAtEnd_positioned_filter] at member
  simp only [StateT.run_map, support_map, Set.mem_image] at member
  obtain ⟨⟨found, after⟩, _, rfl⟩ := member
  rcases found with _ | ⟨transcript, before, rest⟩
  · simp [replayAfterSplit]
  by_cases holds : SplitPositioned [] [] heard (transcript, before, rest)
  swap
  · simp [Option.filter, holds, replayAfterSplit]
  simp only [SplitPositioned, List.length_nil, List.drop_zero, List.nil_append] at holds
  obtain ⟨-, heardSplit, handlesBefore⟩ := holds
  have step : ∀ (continuation : Option ((View × Handles Label Com) × P.Opened) → ProbComp Bool),
      (replayAfterSplit drawing.draw (fun before =>
          (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
        (P.afterInteraction most)
        (Option.filter (fun found => decide (SplitPositioned [] [] heard found))
          (some (transcript, before, rest)))).run' after >>= continuation =
        (replay drawing.draw (fun before =>
            (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
          ((P.opening transcript.2 most).reading plainOnly) before rest).run' after >>=
          fun replayed => continuation (replayed.map fun found => (transcript, found.2)) := by
    intro continuation
    have kept : SplitPositioned [] [] heard (transcript, before, rest) := by
      simp [SplitPositioned, heardSplit, handlesBefore]
    simp only [Option.filter_some, decide_eq_true kept, ↓reduceIte, replayAfterSplit,
      Provider.afterInteraction, replay_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
      bind_map_left]
    refine bind_congr fun replayed => ?_
    rcases replayed with ⟨_ | ⟨path, opened⟩, state⟩ <;> rfl
  rw [step, step, step]
  refine prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun replayed _ => ?_
  rcases replayed with _ | ⟨path, opened⟩
  · simp
  simp only [Option.map_some, Option.elim_some]
  have fewer : transcript.2.length ≤ messages := by
    rw [handlesBefore]
    refine (Heard.length_handles before).trans ?_
    have : before.length + rest.length = heard.length := by rw [← heardSplit, List.length_append]
    omega
  refine P.verdict_le_of_extracts extract extracts inHandles most names messages world valid trace
    claim []
    transcript.1 transcript.2 opened fewer _ fun entry member => ?_
  refine Seen.logOf_note_of_mem _ _ ?_ member
  rw [List.take_of_length_le short, ← heardSplit, Heard.handles_append, ← handlesBefore]
  exact List.mem_append_left _ member

end

end Committed

end Demonstrandum
