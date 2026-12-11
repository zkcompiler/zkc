module

public import Demonstrandum.Theory.Commitment.Players
import Demonstrandum.Theory.Interaction.Paths
public import Demonstrandum.Theory.Commitment.Replay

/-!
# The referees of the commitment route

The advantage in each of the three games is read after one play of the given player in the
committed game's world: in the committed game, the heard values are replayed over the table
that the play left and the verdict is read at the trace; in the ideal game, the values
without the last, each commitment beside its payload, are replayed over the ideal table; in
the game of the package, the commitments among the first `messages` values are checked
against the opening.

At one play, the committed referee says yes no more often than the two others together.
Heard values that the interaction cannot hear give the committed referee nothing. Otherwise
the two replays give one path in distribution, the committed one with the opening after it;
at that path, where the table of the check answers every position of every commitment heard
as the payload noted for it is read, the compiled decision is the ideal one, and where it
does not, the player of the game of the package has won.

The game of a package is also read on its own: its advantage is the verdict after the play
in its world, where a draw is passed on, the hash is asked and logged, and a declaration takes
note of a commitment. A step adds at most one entry to the log, for a query of the hash, and
at most one commitment to those noted, for a declaration, so a player within a budget leaves
no more of either than the budget says. The hash drawn as it is asked answers an input asked
before from its cache, and a new one by a uniform draw, and either is logged.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

section Plays

/-- A computation over a table, run beside another state that it keeps. -/
def besideState {σ C α : Type} (computation : StateT C ProbComp α) : StateT (σ × C) ProbComp α :=
  StateT.mk fun state => (fun result => (result.1, (state.1, result.2))) <$> computation.run state.2

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Claim : Type}
  [DecidableEq Claim] [DecidableEq Message] {Seed : Type} [SampleableType Seed]

/-- The replay of a game with a table, whose world keeps another state beside the table, is
the replay over the table alone, and keeps the other state. -/
theorem replay_tableWorld {κ σ : Type} {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp))
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (state : σ) (cache : (Cells Claim Message Seed).QueryCache) :
    (replay draw (fun before => tableWorld world (fun _ (state : σ) => state)
        (.inr (claim, before))) hearing before heard).run (state, cache) =
      (fun result => (result.1, (state, result.2))) <$>
        (replay draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
          hearing before heard).run cache := by
  have cells : (fun before => tableWorld world (fun _ (state : σ) => state)
      (.inr (claim, before))) = fun before =>
        besideState ((Cells Claim Message Seed).randomOracle (claim, before)) := by
    funext before
    refine StateT.ext fun state => ?_
    simp [tableWorld, besideState]
  rw [cells, replay_of_monad_map (m := StateT (Cells Claim Message Seed).QueryCache ProbComp)
    (n := StateT (σ × (Cells Claim Message Seed).QueryCache) ProbComp)
    (fun computation => besideState computation) ?_ ?_ draw
    (fun before => (Cells Claim Message Seed).randomOracle (claim, before))]
  · simp [besideState]
  · intro α value
    refine StateT.ext fun state => ?_
    simp [besideState]
  · intro α β first rest
    refine StateT.ext fun state => ?_
    simp [besideState]

omit [DecidableEq Claim] [DecidableEq Message] [SampleableType Seed] in
/-- The advantage in a game of state restoration: after the player's play, the heard values
are replayed over the table that the play left, and the verdict is read at the state of the
other oracles as the play left it. -/
theorem stateRestoration_advantage [DecidableEq Claim] [DecidableEq Message]
    [∀ type, SampleableType (Coin type)]
    (drawing : Drawing CoinType Coin) (hearing : Claim → Hearing Message CoinType Coin Transcript)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ)
    (player : Unit → OracleComp (others + Cells Claim Message drawing.Seed)
      (Claim × List Message × Answer)) :
    (stateRestoration drawing hearing others world initial classes won noted).advantage player =
      Pr{let outcome ← (simulateQ (tableWorld world noted) (player ())).run (initial, ∅) >>=
        fun played =>
          (replay drawing.draw
            (fun before => (Cells Claim Message drawing.Seed).randomOracle (played.1.1, before))
            (hearing played.1.1) [] played.1.2.1).run' played.2.2 >>= fun replayed =>
          replayed.elim (pure false) fun found =>
            (won played.2.1 played.1.1 found.1 found.2 played.1.2.2).run'
              played.2.1}[outcome = true] := by
  simp only [stateRestoration, stateRestorationAt]
  rw [Game.search_advantage]
  congr 2
  refine bind_congr fun played => ?_
  obtain ⟨given, state, cache⟩ := played
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, id, map_bind]
  rw [replay_tableWorld world drawing.draw given.1 (hearing given.1) [] given.2.1 state cache]
  simp only [bind_map_left]
  refine bind_congr fun result => ?_
  rcases result with ⟨_ | ⟨path, transcript⟩, cache⟩
  · simp
  · simp

end Plays

section Extraction

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Opening Claim : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)]
  (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening) (messages : Nat)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (world : QueryImpl hash (StateT τ ProbComp))

open Classical in
/-- The verdict of the game of the package on what a player gives, at the state of the hash
as the player left it. -/
@[expose] noncomputable def CommitmentPackage.extractionVerdict (offered : Handles Label Com ×
    Option Plain)
    (trace : CommitmentPackage.Trace τ hash Label Com) : ProbComp Bool :=
  (offered.2.bind package.opening).elim (pure false) fun opening =>
    if offered.1.length ≤ messages then
      (fun table => decide (∃ answers, table = some answers ∧ ∃ entry ∈ offered.1,
        ∃ position reply, answers entry.1 entry.2 position = some reply ∧
          reply ≠ read entry.1 (package.extract entry.1 entry.2
            ((trace.2.2.note trace.2.1 offered.1).logOf entry)) position)) <$>
        (simulateQ (CommitmentPackage.logged world) (package.check offered.1 opening).run).run'
            trace
    else pure false

/-- The advantage of the built player in the game of the package: after the given player's
play in the committed game's world, the verdict of the game of the package on the commitments
among the first `messages` values and the opening. -/
theorem CommitmentPackage.extraction_advantage_toExtraction (start : τ) (classes : List (Key × (ι →
    Bool)))
    {Seed Answer : Type} [SampleableType Seed]
    (player : Unit → OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Answer)) :
    (package.extraction messages read world start classes).advantage
        (CommitmentPackage.toExtraction messages player) =
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []),
              ∅) >>= fun played =>
        package.extractionVerdict messages read world
          (Heard.handles (played.1.2.1.take messages).dropLast,
            openingOf (played.1.2.1.take messages)) played.2.1}[outcome = true] := by
  simp only [CommitmentPackage.extraction]
  rw [Game.search_advantage]
  simp only [CommitmentPackage.toExtraction, simulateQ_bind, StateT.run_bind]
  rw [run_simulateQ_extractionHandler world _ messages ?draws ?hashes ?declares]
  case draws => intro asked trace; rfl
  case hashes => intro asked trace; rfl
  case declares => intro entry trace; rfl
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  congr 2
  refine bind_congr fun played => ?_
  simp only [CommitmentPackage.extractionVerdict, StateT.run'_eq, StateT.run_bind, StateT.run_get,
      pure_bind]
  split
  · next found =>
    have nothing : (openingOf (List.take messages played.1.2.1)).bind package.opening = none :=
      found
    rw [nothing]
    simp
  · next opening found =>
    have something : (openingOf (List.take messages played.1.2.1)).bind package.opening =
        some opening := found
    rw [something]
    split <;> simp

end Extraction

section Ideal

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output Witness OutputWitness : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
  (drawing : Drawing CoinType Coin) (messages : Nat)

omit [DecidableEq Plain] [DecidableEq Claim] in
/-- The empty table holds no key. -/
theorem cellsSeen_empty {Seed : Type} (trace : CommitmentPackage.Trace τ hash Label Com) :
    cellsSeen messages (trace, (∅ : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)) :=
  fun key present => by simp at present

open Classical in
/-- The advantage of the built player in the ideal game: after the given player's play in the
committed game's world, the replay of its heard values without the last, each commitment beside
its payload, over the ideal table of the table that the play left. -/
theorem CommitmentPackage.ideal_advantage_toIdeal
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness)
    (player : Unit → OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × (Output × OutputWitness))) :
    (package.ideal names drawing read relationIn relationOut extract).advantage
        (package.toIdeal messages world start player) =
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []),
              ∅) >>= fun played =>
        (replay drawing.draw (fun before =>
            (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
              (played.1.1, before))
          ((names.ideal Com read).hearing played.1.1) []
          (package.resolve messages (played.2.1.2.2.note played.2.1.2.1
            (Heard.handles (played.1.2.1.take messages))) 0 played.1.2.1.dropLast)).run'
          (package.idealCells messages played.2.1.2.2 played.2.2) >>= fun replayed =>
        replayed.elim (pure false) fun found =>
          pure (decide ((names.ideal Com read).accepts played.1.1 found.2 played.1.2.2.1 ∧
            relationOut played.1.2.2.1 played.1.2.2.2 ∧
            ¬ ∃ witness, extract played.1.1 found.1 played.1.2.2.1 played.1.2.2.2 = some witness ∧
              relationIn played.1.1 witness))}[outcome = true] := by
  simp only [CommitmentPackage.ideal, Interaction.stateRestoration]
  rw [stateRestoration_advantage]
  simp only [CommitmentPackage.toIdeal, simulateQ_bind, StateT.run_bind]
  rw [show ((), (∅ : (Cells Claim (Heard Plain Label (Salted Com Payload))
      drawing.Seed).QueryCache)) =
    ((), package.idealCells messages ([] : Seen hash Label Com) ∅) by
      rw [CommitmentPackage.idealCells_empty]]
  rw [run_simulateQ_idealHandler package messages world (player ()) (start, [], []) ∅
    (cellsSeen_empty messages _)]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind,
    StateT.run'_eq, map_pure]

end Ideal

section Bounds

/-- A bound on the event after each value of a draw, by an event after the value and an event
of a computation that reads no value, bounds the event after the draw. -/
theorem prEvent_bind_le_add_const {α : Type} (computation : ProbComp α)
    (first second : α → ProbComp Bool) (third : ProbComp Bool)
    (pointwise : ∀ value ∈ support computation,
      Pr{let outcome ← first value}[outcome = true] ≤
        Pr{let outcome ← second value}[outcome = true] + Pr{let outcome ← third}[outcome = true]) :
    Pr{let outcome ← computation >>= first}[outcome = true] ≤
      Pr{let outcome ← computation >>= second}[outcome = true] +
        Pr{let outcome ← third}[outcome = true] := by
  have bound := prEvent_bind_le_add_of_forall_le_of_support computation first second
    (fun _ => third) (· = true) (· = true) (· = true) pointwise
  rwa [map_bind (f := (· = true)) (x := computation) (g := fun _ => third),
    OracleComp.prEvent_bind_const]
    at bound

/-- Three returned booleans: where the first holds, the second or the third does. -/
theorem prEvent_pure_le_add {first second third : Bool}
    (implied : first = true → second = true ∨ third = true) :
    Pr{let outcome ← (pure first : ProbComp Bool)}[outcome = true] ≤
      Pr{let outcome ← (pure second : ProbComp Bool)}[outcome = true] +
        Pr{let outcome ← (pure third : ProbComp Bool)}[outcome = true] := by
  rw [prEvent_pure, prEvent_pure, prEvent_pure]
  cases first <;> cases second <;> cases third <;> simp_all

/-- A returned `false` says yes with no probability. -/
theorem prEvent_pure_false_le (bound : ENNReal) :
    Pr{let outcome ← (pure false : ProbComp Bool)}[outcome = true] ≤ bound := by
  rw [prEvent_pure]
  simp

/-- A draw, and two booleans read from it with a third returned: where the first holds, the
returned one or the third does. -/
theorem prEvent_map_le_pure_add_map {α : Type} (computation : ProbComp α)
    (first third : α → Bool) (second : Bool)
    (implied : ∀ value ∈ support computation,
      first value = true → second = true ∨ third value = true) :
    Pr{let value ← computation}[first value = true] ≤
      Pr{let outcome ← (pure second : ProbComp Bool)}[outcome = true] +
        Pr{let value ← computation}[third value = true] := by
  rw [add_comm]
  have bound := prEvent_bind_le_add_const computation (fun value => pure (first value))
    (fun value => pure (third value)) (pure second) fun value member =>
      prEvent_pure_le_add fun holds => (implied value member holds).symm
  simp only [bind_pure_comp, Functor.map_map] at bound
  exact bound

/-- A draw of an optional value whose summary is, in distribution, a map of another draw: an
event after the first draw is the event after the other, at the summary undone. -/
theorem prEvent_bind_le_of_coupled {α β γ : Type} (left : ProbComp (Option α))
    (right : ProbComp β) (summary : α → γ) (unsummary : γ → α)
    (inverse : ∀ value, unsummary (summary value) = value) (opened : β → Option γ)
    (coupled : Option.map summary <$> left =ᵈ opened <$> right)
    (continuation : Option α → ProbComp Bool) (bound : ENNReal)
    (after : Pr{let outcome ← right >>= fun value =>
      continuation ((opened value).map unsummary)}[outcome = true] ≤ bound) :
    Pr{let outcome ← left >>= continuation}[outcome = true] ≤ bound := by
  have rewritten : left >>= continuation =
      (Option.map summary <$> left) >>= fun found => continuation (found.map unsummary) := by
    rw [bind_map_left]
    refine bind_congr fun found => ?_
    cases found <;> simp [inverse]
  rw [rewritten, EvalDistEq.prEvent_eq (coupled.bind_left _) (· = true), bind_map_left]
  exact after

end Bounds

section Paths

variable {Message Other Third CoinType : Type} {Coin : CoinType → Type}

/-- The values heard along a path through a function are the values through the function. -/
theorem Path.messages_map (change : Message → Other) :
    ∀ path : Path Message CoinType Coin,
      Path.messages (path.map (Path.Step.map change)) = (Path.messages path).map change
  | [] => rfl
  | .heard message :: rest => by
    simp only [List.map_cons, Path.Step.map, Path.messages, Path.messages_map change rest]
  | .coin _ _ :: rest => by
    simp only [List.map_cons, Path.Step.map, Path.messages, Path.messages_map change rest]

/-- A path through two functions is the path through the one after the other. -/
theorem Path.map_map_step (first : Message → Other) (second : Other → Third)
    (path : Path Message CoinType Coin) :
    (path.map (Path.Step.map first)).map (Path.Step.map second) = path.map (Path.Step.map (second ∘
        first)) := by
  rw [List.map_map]
  refine List.map_congr_left fun step _ => ?_
  cases step <;> rfl

/-- A path through a function that keeps each value heard along it is the path. -/
theorem Path.map_eq_self (change : Message → Message) :
    ∀ path : Path Message CoinType Coin,
      (∀ message ∈ Path.messages path, change message = message) →
      path.map (Path.Step.map change) = path
  | [], _ => rfl
  | .heard message :: rest, kept => by
    simp only [Path.messages, List.mem_cons, forall_eq_or_imp] at kept
    simp only [List.map_cons, Path.Step.map, kept.1, Path.map_eq_self change rest kept.2]
  | .coin _ _ :: rest, kept => by
    simp only [Path.messages] at kept
    simp only [List.map_cons, Path.Step.map, Path.map_eq_self change rest kept]

/-- The handles among values heard one after the other. -/
theorem Heard.handles_append {Plain Label : Type} {Handle : Label → Type} :
    ∀ first second : List (Heard Plain Label Handle),
      Heard.handles (first ++ second) = Heard.handles first ++ Heard.handles second
  | [], _ => rfl
  | .plain _ :: rest, second => by
    simp only [List.cons_append, Heard.handles, Heard.handles_append rest second]
  | .oracle _ _ :: rest, second => by
    simp only [List.cons_append, Heard.handles, Heard.handles_append rest second, List.cons_append]

end Paths

section Verdict

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output Witness OutputWitness : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
  (messages : Nat) (world : QueryImpl hash (StateT τ ProbComp))
  (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
  (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
    OutputWitness → Option Witness)

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
open Classical in
/-- The verdict of the committed game at the state of the hash that it reads: nothing where
the opening is none, and otherwise the check against the handles heard, with the old decision
answered from the table that it gives. -/
theorem CommitmentPackage.run'_verdict (trace : CommitmentPackage.Trace τ hash Label Com) (claim :
    Claim)
    (path : Path (Heard Plain Label Com) CoinType Coin) (view : View)
    (handles : Handles Label Com) (last : Plain) (answer : Output × OutputWitness) :
    (package.verdict names messages world relationIn relationOut extract trace claim path
        ((view, handles), last) answer).run' trace =
      (package.opening last).elim (pure false) fun opening =>
        (fun found : Option _ × CommitmentPackage.Trace τ hash Label Com => decide
          ((found.1.bind fun table => (simulateQ (tableAnswers table)
              (decideWith (byPosition handles) (names.decision claim view)).run).join) =
              some answer.1 ∧ relationOut answer.1 answer.2 ∧
            ¬ ∃ witness, extract claim (package.resolvePath messages
              (trace.2.2.note trace.2.1 (Heard.handles ((Path.messages path).take messages))) 0
              path.dropLast) answer.1 answer.2 = some witness ∧ relationIn claim witness)) <$>
          (simulateQ (CommitmentPackage.logged world) (package.check handles opening).run).run
              trace := by
  simp only [CommitmentPackage.verdict, StateT.run'_eq, StateT.run_bind,
    CommitmentPackage.run_simulateQ_decision package names]
  cases package.opening last with
  | none => simp
  | some opening => simp

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
open Classical in
/-- At a path of the ideal interaction and the opening heard after it, the committed verdict
says yes no more often than the ideal verdict and the verdict of the game of the package
together: where the table of the check answers every position of every commitment heard as the
payload noted for it is read, the compiled decision is the ideal one; where it does not, the
player of the game of the package has won. -/
theorem CommitmentPackage.opened_le (read : (label : Label) → Payload label → Position label →
    Reply label)
    (claim : Claim) (before : List (Heard Plain Label Com)) (last : Plain)
    (short : before.length + 1 ≤ messages) (trace : CommitmentPackage.Trace τ hash Label Com)
    (path : Path (Heard Plain Label (Salted Com Payload)) CoinType Coin) (view : View)
    (heardAlong : Path.messages path =
      before.map (package.attach (trace.2.2.note trace.2.1 (Heard.handles before))))
    (answer : Output × OutputWitness) :
    Pr{let outcome ← (package.verdict names messages world relationIn relationOut extract trace
        claim ((path ++ [Path.Step.heard (Heard.plain last)]).map (Path.Step.map
            Heard.withoutPayload))
        ((view, Heard.handles before), last) answer).run' trace}[outcome = true] ≤
      Pr{let outcome ← (pure (decide ((names.ideal Com read).accepts claim
          (view, Heard.handles (before.map (package.attach
            (trace.2.2.note trace.2.1 (Heard.handles before))))) answer.1 ∧
          relationOut answer.1 answer.2 ∧
          ¬ ∃ witness, extract claim path answer.1 answer.2 = some witness ∧
            relationIn claim witness)) : ProbComp Bool)}[outcome = true] +
      Pr{let outcome ← package.extractionVerdict messages read world
          (Heard.handles before, some last) trace}[outcome = true] := by
  set seen := trace.2.2.note trace.2.1 (Heard.handles before) with seenDef
  rw [CommitmentPackage.run'_verdict]
  have heardCommitted : Path.messages ((path ++ [Path.Step.heard (Heard.plain last)]).map
      (Path.Step.map Heard.withoutPayload)) = before ++ [Heard.plain last] := by
    rw [Path.messages_map, Path.messages_append, heardAlong, List.map_append, List.map_map]
    simp only [Function.comp_def, CommitmentPackage.withoutPayload_attach, List.map_id']
    rfl
  have dropped :
      ((path ++ [Path.Step.heard (Heard.plain last)]).map (Path.Step.map
          Heard.withoutPayload)).dropLast =
      path.map (Path.Step.map Heard.withoutPayload) := by
    rw [List.map_append, List.map_singleton, List.dropLast_concat]
  have seenCommitted : trace.2.2.note trace.2.1
      (Heard.handles ((before ++ [Heard.plain last]).take messages)) = seen := by
    rw [List.take_of_length_le (by simp; omega), Heard.handles_append]
    simp [Heard.handles, seenDef]
  have resolved : package.resolvePath messages seen 0
      (path.map (Path.Step.map Heard.withoutPayload)) = path := by
    rw [CommitmentPackage.resolvePath_eq_map _ _ _ 0 _
        (by rw [Path.messages_map, heardAlong]; simp; omega),
      Path.map_map_step]
    refine Path.map_eq_self _ path fun message member => ?_
    rw [heardAlong] at member
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
    simp [CommitmentPackage.withoutPayload_attach]
  rw [heardCommitted, dropped, seenCommitted, resolved]
  simp only [CommitmentPackage.extractionVerdict, Option.bind_some]
  cases opened : package.opening last with
  | none => exact prEvent_pure_false_le _
  | some opening =>
    have fewer : (Heard.handles before).length ≤ messages :=
      (Heard.length_handles before).trans (by omega)
    simp only [Option.elim_some, fewer, ↓reduceIte, StateT.run'_eq, Functor.map_map]
    refine prEvent_map_le_pure_add_map _ _ _ _ fun found _ holds => ?_
    simp only [decide_eq_true_eq] at holds ⊢
    obtain ⟨decided, related, unextracted⟩ := holds
    rcases tableFound : found.1 with _ | table
    · rw [tableFound] at decided
      simp at decided
    · rw [tableFound, Option.bind_some] at decided
      by_cases faithful : ∀ entry ∈ Heard.handles before, ∀ position reply,
          table entry.1 entry.2 position = some reply →
            reply = read entry.1 (package.extract entry.1 entry.2 (seen.logOf entry)) position
      · refine Or.inl ⟨?_, related, unextracted⟩
        rw [CommitmentPackage.handles_map_attach]
        exact simulateQ_tableAnswers_byPosition read table
          (fun label commitment =>
            package.extract label commitment (seen.logOf ⟨label, commitment⟩))
          (Heard.handles before) faithful answer.1 (names.decision claim view).run decided
      · push Not at faithful
        obtain ⟨entry, member, position, reply, answered, differs⟩ := faithful
        exact Or.inr ⟨table, rfl, entry, member, position, reply, answered, differs⟩

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- What a replay of the ideal interaction with the opening heard after it gives, with the
payloads left out: it undoes `committedSummary` at payloads put beside the commitments. -/
def uncommittedSummary
    (found : Path (Heard Plain Label (Salted Com Payload)) CoinType Coin × View ×
      Handles Label (Salted Com Payload) × Plain) :
    Path (Heard Plain Label Com) CoinType Coin × ((View × Handles Label Com) × Plain) :=
  (found.1.map (Path.Step.map Heard.withoutPayload),
    ((found.2.1, found.2.2.1.map fun entry => ⟨entry.1, entry.2.1⟩), found.2.2.2))

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- Leaving the payloads out undoes putting them beside the commitments. -/
theorem CommitmentPackage.uncommittedSummary_committedSummary (seen : Seen hash Label Com)
    (found : Path (Heard Plain Label Com) CoinType Coin × ((View × Handles Label Com) × Plain)) :
    uncommittedSummary (committedSummary (package.attach seen) (package.attachHandle seen) found) =
      found := by
  obtain ⟨path, ⟨view, handles⟩, last⟩ := found
  simp only [uncommittedSummary, committedSummary]
  rw [Path.map_map_step, Path.map_eq_self (Heard.withoutPayload ∘ package.attach seen) path
    fun message _ => package.withoutPayload_attach seen message]
  simp [List.map_map, Function.comp_def, CommitmentPackage.attachHandle]

omit [DecidableEq Claim] [∀ type, SampleableType (Coin type)] in
/-- Where every key of the table has its commitments seen, the table and its ideal table are
related through the payloads of the commitments taken note of at a later log. -/
theorem CommitmentPackage.cellsRelated_idealCells {Seed : Type} (claim : Claim)
    (trace : CommitmentPackage.Trace τ hash Label Com) (more : Handles Label Com)
    (cells : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
    (held : cellsSeen messages (trace, cells)) :
    CellsRelated (package.attach (trace.2.2.note trace.2.1 more)) messages claim cells
      (package.idealCells messages trace.2.2 cells) := by
  intro before short
  rw [← CommitmentPackage.resolve_eq_map _ _ _ 0 _ (by simpa using short)]
  rcases found : cells (claim, before) with _ | seed
  · simp only [CommitmentPackage.idealCells, QueryCache.ofFn_apply]
    rw [CommitmentPackage.map_withoutPayload_resolve, found]
    simp
  · rw [package.resolve_note_of_seen messages trace.2.2 trace.2.1 more before
      (held (claim, before) (by simp [found])), CommitmentPackage.idealCells_resolve, found]

open Classical in
/-- At one play of the committed game, whose table has every key's commitments seen: the
committed referee says yes no more often than the ideal referee at the built player's play and
the referee of the game of the package at the other built player's play together. -/
theorem CommitmentPackage.referee_le (drawing : Drawing CoinType Coin)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (claim : Claim) (heard : List (Heard Plain Label Com)) (answer : Output × OutputWitness)
    (trace : CommitmentPackage.Trace τ hash Label Com)
    (cells : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (held : cellsSeen messages (trace, cells)) :
    Pr{let outcome ← (replay drawing.draw
          (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
            (claim, before))
          ((package.compile names).hearing claim) [] heard).run' cells >>= fun replayed =>
        replayed.elim (pure false) fun found =>
          (package.verdict names messages world relationIn relationOut extract trace claim
            found.1 found.2 answer).run' trace}[outcome = true] ≤
      Pr{let outcome ← (replay drawing.draw
            (fun before => (Cells Claim (Heard Plain Label (Salted Com Payload))
              drawing.Seed).randomOracle (claim, before))
            ((names.ideal Com read).hearing claim) []
            (package.resolve messages (trace.2.2.note trace.2.1
              (Heard.handles (heard.take messages))) 0 heard.dropLast)).run'
            (package.idealCells messages trace.2.2 cells) >>= fun replayed =>
          replayed.elim (pure false) fun found =>
            pure (decide ((names.ideal Com read).accepts claim found.2 answer.1 ∧
              relationOut answer.1 answer.2 ∧
              ¬ ∃ witness, extract claim found.1 answer.1 answer.2 = some witness ∧
                relationIn claim witness))}[outcome = true] +
        Pr{let outcome ← package.extractionVerdict messages read world
            (Heard.handles (heard.take messages).dropLast, openingOf (heard.take messages))
            trace}[outcome = true] := by
  rcases Nat.lt_or_ge messages heard.length with long | short
  · rw [replay_eq_none_of_heardAtMost drawing.draw _ heard _ [] messages (atMost claim) long]
    refine le_trans (le_of_eq ?_) zero_le
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map, bind_map_left, Option.elim_none,
      map_bind, OracleComp.prEvent_bind_const, prEvent_pure]
    simp
  · rw [List.take_of_length_le short]
    set seen := trace.2.2.note trace.2.1 (Heard.handles heard) with seenDef
    rw [CommitmentPackage.resolve_eq_map _ _ _ 0 _ (by simp; omega)]
    have hearingCompiled : (package.compile names).hearing claim =
        ((names.hearing claim).positioned []).bind hearsOpening := rfl
    have hearingIdeal : (names.ideal Com read).hearing claim =
        (names.hearing claim).positioned [] := rfl
    rw [hearingCompiled, hearingIdeal]
    have coupled := replay_coupled (package.attach seen) messages claim
      (package.attachHandle seen) drawing.draw
      (Function.LeftInverse.injective (package.withoutPayload_attach seen))
      (package.named_attach seen) (fun message => package.handles_map_attach seen [message])
      (fun _ => rfl) heard (names.hearing claim) [] [] cells
      (package.idealCells messages trace.2.2 cells) (by simpa using short)
      (package.cellsRelated_idealCells messages claim trace _ cells held)
    simp only [List.map_nil] at coupled
    refine prEvent_bind_le_of_coupled _ _ _ uncommittedSummary
      (package.uncommittedSummary_committedSummary seen) (withOpening heard) coupled _ _ ?_
    refine prEvent_bind_le_add_const _ _ _ _ fun replayed member => ?_
    rw [replay_positioned_filter] at member
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map, support_map, Set.mem_image]
      at member
    obtain ⟨result, _, filtered⟩ := member
    rcases opening : openingOf heard with _ | last
    · simp only [withOpening, opening, Option.bind_none, Option.map_none, Option.elim_none]
      exact prEvent_pure_false_le _
    rcases replayed with _ | ⟨path, view, handles⟩
    · simp only [withOpening, opening, Option.bind_some, Option.map_none, Option.elim_none]
      exact prEvent_pure_false_le _
    have property : Path.messages path = heard.dropLast.map (package.attach seen) ∧
        handles = [] ++ Heard.handles (heard.dropLast.map (package.attach seen)) := by
      simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at filtered
      exact filtered.2
    have split : heard.dropLast ++ [Heard.plain last] = heard := by
      unfold openingOf at opening
      split at opening
      · next value found =>
        cases opening
        exact List.dropLast_append_getLast? _ (by simp [found])
      · cases opening
    have handlesHeard : Heard.handles heard = Heard.handles heard.dropLast := by
      conv_lhs => rw [← split]
      rw [Heard.handles_append]
      simp [Heard.handles]
    have seenBefore : seen = trace.2.2.note trace.2.1 (Heard.handles heard.dropLast) := by
      rw [seenDef, handlesHeard]
    obtain ⟨heardAlong, handlesAlong⟩ := property
    rw [List.nil_append] at handlesAlong
    subst handlesAlong
    have unattached : (Heard.handles (heard.dropLast.map (package.attach seen))).map
        (fun entry => (⟨entry.1, entry.2.1⟩ : (label : Label) × Com label)) =
          Heard.handles heard.dropLast := by
      rw [CommitmentPackage.handles_map_attach, List.map_map]
      simp [Function.comp_def, CommitmentPackage.attachHandle]
    have fewer : heard.dropLast.length + 1 ≤ messages := by
      rw [← split] at short
      simpa using short
    simp only [withOpening, opening, Option.bind_some, Option.map_some, Option.elim_some,
      uncommittedSummary, unattached]
    rw [seenBefore] at heardAlong ⊢
    exact package.opened_le names messages world relationIn relationOut extract read claim
      heard.dropLast last fewer trace path view heardAlong answer

end Verdict

section Played

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Opening : Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]

/-- The advantage in the game of a package: after the player's play in the game's world, the
verdict on what it gives at the state of the hash as it left it. -/
theorem CommitmentPackage.extraction_advantage
    (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening) (messages :
        Nat)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool)))
    (player : Unit → OracleComp (unifSpec + (hash + CommitmentPackage.Declares Label Com))
      (Handles Label Com × Option Plain)) :
    (package.extraction messages read world start classes).advantage player =
      Pr{let won ← (simulateQ (CommitmentPackage.extractionWorld world) (player ())).run (start,
          [], []) >>=
        fun played => package.extractionVerdict messages read world played.1 played.2}[
          won = true] := by
  simp only [CommitmentPackage.extraction]
  rw [Game.search_advantage]
  congr 2
  refine bind_congr fun played => ?_
  simp only [CommitmentPackage.extractionVerdict, StateT.run'_eq, StateT.run_bind, StateT.run_get,
      pure_bind]
  split
  · next found => rw [found]; simp
  · next opening found => rw [found]; split <;> simp

/-- A draw in the game of a package is a sample that leaves the state as it was. -/
theorem CommitmentPackage.extractionWorld_draw (world : QueryImpl hash (StateT τ ProbComp)) (asked
    : ℕ)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∃ sample : ProbComp (Fin (asked + 1)),
      ((CommitmentPackage.extractionWorld world) (.inl asked)).run state =
        (fun drawn => (drawn, state)) <$> sample :=
  ⟨liftM (unifSpec.query asked), by simp [CommitmentPackage.extractionWorld]⟩

/-- A query of the hash in the game of a package is the logged world's. -/
theorem CommitmentPackage.extractionWorld_hash (world : QueryImpl hash (StateT τ ProbComp)) (asked
    : ι)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ((CommitmentPackage.extractionWorld world) (.inr (.inl asked))).run state =
      (CommitmentPackage.logged world asked).run state := rfl

/-- A declaration in the game of a package takes note of the commitment at what has been
asked, and draws nothing. -/
theorem CommitmentPackage.extractionWorld_declare (world : QueryImpl hash (StateT τ ProbComp))
    (entry : (label : Label) × Com label) (state : CommitmentPackage.Trace τ hash Label Com) :
    ((CommitmentPackage.extractionWorld world) (.inr (.inr entry))).run state =
      pure ((), (state.1, state.2.1, state.2.2.note state.2.1 [entry])) := rfl

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] in
/-- The logged hash drawn as it is asked, at an input already drawn: the answer of the cache,
logged again. -/
theorem CommitmentPackage.logged_randomOracle_of_some [DecidableEq ι] [∀ t,
    SampleableType (hash.Range t)]
    {asked : ι} {cache : hash.QueryCache} {reply : hash.Range asked}
    (cached : cache asked = some reply) (log : QueryLog hash) (seen : Seen hash Label Com) :
    ((CommitmentPackage.logged hash.randomOracle) asked).run (cache, log, seen) =
      pure (reply, (cache, log ++ [⟨asked, reply⟩], seen)) := by
  simp only [CommitmentPackage.logged, StateT.run_mk]
  rw [QueryImpl.withCaching_run_some _ cached, pure_bind]

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] in
/-- The logged hash drawn as it is asked, at a new input: a uniform answer, cached and
logged. -/
theorem CommitmentPackage.logged_randomOracle_of_none [DecidableEq ι] [∀ t,
    SampleableType (hash.Range t)]
    {asked : ι} {cache : hash.QueryCache} (fresh : cache asked = none) (log : QueryLog hash)
    (seen : Seen hash Label Com) :
    ((CommitmentPackage.logged hash.randomOracle) asked).run (cache, log, seen) =
      (fun reply => (reply, (cache.cacheQuery asked reply, log ++ [⟨asked, reply⟩], seen))) <$>
        ($ᵗ hash.Range asked) := by
  simp only [CommitmentPackage.logged, StateT.run_mk]
  rw [QueryImpl.withCaching_run_none _ fresh, bind_map_left, uniformSampleImpl_apply]
  simp only [bind_pure_comp]

/-- No step of the game of a package shortens what has been asked or what has been noted. -/
theorem CommitmentPackage.extractionWorld_lengths (world : QueryImpl hash (StateT τ ProbComp))
    (asked : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support (((CommitmentPackage.extractionWorld world) asked).run state),
      state.2.1.length ≤ after.2.2.1.length ∧ state.2.2.length ≤ after.2.2.2.length := by
  rcases asked with asked | asked | entry
  · obtain ⟨sample, run⟩ := CommitmentPackage.extractionWorld_draw world asked state
    intro after member
    rw [run, support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact ⟨le_rfl, le_rfl⟩
  · intro after member
    rw [CommitmentPackage.extractionWorld_hash] at member
    simp only [CommitmentPackage.logged, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    simp
  · intro after member
    rw [CommitmentPackage.extractionWorld_declare, support_pure, Set.mem_singleton_iff] at member
    subst member
    exact ⟨le_rfl, Seen.length_le_note _ _ _⟩

/-- What one step of the game of a package adds to what has been asked and to what has been
noted: an entry of the log for a query of the hash, and a commitment noted for a declaration,
and nothing else. -/
theorem CommitmentPackage.extractionWorld_grows (world : QueryImpl hash (StateT τ ProbComp))
    (asked : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support (((CommitmentPackage.extractionWorld world) asked).run state),
      after.2.2.1.length ≤ state.2.1.length + (match asked with | .inr (.inl _) => 1 | _ => 0) ∧
      after.2.2.2.length ≤ state.2.2.length + (match asked with | .inr (.inr _) => 1 | _ => 0) := by
  rcases asked with asked | asked | entry
  · obtain ⟨sample, run⟩ := CommitmentPackage.extractionWorld_draw world asked state
    intro after member
    rw [run, support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    simp
  · intro after member
    rw [CommitmentPackage.extractionWorld_hash] at member
    simp only [CommitmentPackage.logged, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    simp
  · intro after member
    rw [CommitmentPackage.extractionWorld_declare, support_pure, Set.mem_singleton_iff] at member
    subst member
    simpa using Seen.length_note_le state.2.1 state.2.2 [entry]

/-- In the game of a package, a player that asks the hash at most `count` times, in a class
that counts every query of the hash, adds at most `count` entries to the log. -/
theorem CommitmentPackage.length_log_le (world : QueryImpl hash (StateT τ ProbComp)) {α : Type}
    {counted : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain → Bool}
    (hashes : ∀ asked, counted (.inr (.inl asked)) = true)
    {player : OracleComp (unifSpec + (hash + CommitmentPackage.Declares Label Com)) α} {count : ℕ}
    (bounded : player.IsQueryBoundP (fun index => counted index = true) count)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support ((simulateQ (CommitmentPackage.extractionWorld world) player).run state),
      after.2.2.1.length ≤ state.2.1.length + count :=
  bounded.cost_le_of_mem_support_run_simulateQ (fun state => state.2.1.length)
    (fun asked _ state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).1
      rcases asked with _ | _ | _ <;> simp at grows <;> omega)
    (fun asked uncounted state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).1
      rcases asked with _ | asked | _
      · simpa using grows
      · exact absurd (hashes asked) uncounted
      · simpa using grows)
    state

/-- In the game of a package, a player that declares at most `count` commitments, in a class
that counts every declaration, adds at most `count` commitments to those noted. -/
theorem CommitmentPackage.length_seen_le (world : QueryImpl hash (StateT τ ProbComp)) {α : Type}
    {counted : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain → Bool}
    (declares : ∀ entry, counted (.inr (.inr entry)) = true)
    {player : OracleComp (unifSpec + (hash + CommitmentPackage.Declares Label Com)) α} {count : ℕ}
    (bounded : player.IsQueryBoundP (fun index => counted index = true) count)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support ((simulateQ (CommitmentPackage.extractionWorld world) player).run state),
      after.2.2.2.length ≤ state.2.2.length + count :=
  bounded.cost_le_of_mem_support_run_simulateQ (fun state => state.2.2.length)
    (fun asked _ state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).2
      rcases asked with _ | _ | _ <;> simp at grows <;> omega)
    (fun asked uncounted state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).2
      rcases asked with _ | _ | entry
      · simpa using grows
      · simpa using grows
      · exact absurd (declares entry) uncounted)
    state

end Played

end

end Demonstrandum
