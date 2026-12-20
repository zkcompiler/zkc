module

public import Demonstrandum.Theory.Provider.Compile
public import Demonstrandum.Theory.Provider.Ideal
public import Demonstrandum.Theory.Line.Route
public import Demonstrandum.Theory.Line.Verifier
public import Demonstrandum.Theory.Oracle.Salt
public import Demonstrandum.Theory.StateRestoration.Bound
public import Demonstrandum.Theory.Route.Carried
import Demonstrandum.Theory.Commitment.Referee

/-!
# The routes of a provider

The author's evidence of soundness is a route from the ideal game. A round-by-round record of
the ideal interaction at payloads with no salt, of the interaction that says only whether it
accepts (`NamedInteraction.acceptance`; at an interaction with no output it is the interaction
itself, `NamedInteraction.acceptance_unit`), gives one with no target
(`RoundByRound.idealRoute`): the record holds at every salt, and the bound of state
restoration of the theory bounds the ideal game. It is the standard constructor of the
evidence, not the only one: a protocol with no coin has no record (see
`RoundByRound.coinless_perfect`).

The non-interactive game of a compiled interaction routes to its committed game by the route
of the line, with no loss (`Provider.lineRoute`).

The trivial provider's game has nothing to win (`Provider.trivial_game_zero`), so its theorem
is a bound of zero with no problem (`Provider.trivialTheorem`). Its transfer
(`Provider.trivialTransfer`) is the route of the line and then the carrying of the committed
game onto the ideal game: a player of the committed game asks cells at heard values with no
handle, and the built player (`Provider.toIdealAtTrivial`) asks the same cells of the ideal
game and answers the primitive by a world of its own. So the bound of the theory for an
interaction with no oracle message is the deployed route at the trivial provider
(`Provider.trivial_bounded`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

public section

/-- The extractor of the unit backward maps at other heard values gives the unit. -/
theorem Backward.unit_comap_extract {Message Other Claim : Type} (change : Other → Message) :
    ((Backward.unit Message CoinType Coin Claim).comap change).extract =
      fun _ _ _ _ => some () := by
  funext claim path output witness
  simp only [Backward.extract, Backward.along_comap, List.map_nil, Backward.unit_along]
  rfl

end

section Evidence

variable {Plain Label : Type} {Position Reply Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq CoinType] [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

@[expose] public section

/-- **A round-by-round record is evidence of soundness.** A record of the ideal interaction at
payloads with no salt, of the interaction that says only whether it accepts, with an error of
each block at most `largest` and at most `blocks` blocks on a path, gives a route from the ideal game at any commitments with no target: no
player that asks a number of cells wins with more than that number and the blocks of a path,
times the ratio of the drawing and the largest error. -/
noncomputable def RoundByRound.idealRoute
    {names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output}
    {read : (label : Label) → Payload label → Position label → Reply label}
    {valid : Claim → Prop}
    {error : Claim → Path (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin →
      ENNReal}
    (sound : RoundByRound (names.acceptance.ideal (fun _ => Unit) read)
      (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
      (Backward.unit _ CoinType Coin Claim) error)
    (Com : Label → Type) [∀ label, DecidableEq (Com label)] (drawing : Drawing CoinType Coin)
    (blocks : Nat) (atMost : ∀ claim, ((names.ideal Com read).hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    Route (names.idealGame Com read drawing valid) [] :=
  Route.ofBounded
    (error := fun budget => ((budget cells + blocks : Nat) : ENNReal) * (drawing.ratio * largest))
    (by
      have bounded := (sound.salted Com).stateRestoration drawing blocks atMost largest
        fun claim _ => below claim _
      rwa [Backward.unit_comap_extract] at bounded)

end

end Evidence

section Line

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

@[expose] public section

/-- The route of the line of a compiled interaction: from the non-interactive game to the
committed game, with no loss. -/
noncomputable def Provider.lineRoute {Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route (P.nonInteractive most names line drawing world start classes valid)
      [P.committed most names drawing world start classes valid] :=
  line.route drawing (P.compile most names).hearing prim world start classes
    (P.verdict most names world valid) fun _ state => state

end

end Line

/-! ## The trivial provider's theorem -/

public section

/-- A game of state restoration whose verdict never says yes has nothing to win. -/
theorem stateRestorationAt_zero {Message Claim Transcript : Type}
    [∀ type, SampleableType (Coin type)]
    {K : Type} [DecidableEq K] (key : Claim × List Message → K)
    (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : K → σ → σ)
    (never : ∀ left claim path transcript answer state,
      ∀ outcome ∈ support ((won left claim path transcript answer).run state),
        outcome.1 = false) :
    (stateRestorationAt key drawing hearing others world initial classes won noted).bounded
      fun _ => 0 := by
  intro budget player _
  refine le_of_eq ((Game.search_advantage _ _ _ _ _ player).trans ?_)
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun result member winning => ?_
  rw [mem_support_bind_iff] at member
  obtain ⟨played, -, member⟩ := member
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, support_map,
    support_bind, Set.mem_image, Set.mem_iUnion] at member
  obtain ⟨outcome, ⟨replayed, -, inside⟩, rfl⟩ := member
  rcases replayed with ⟨_ | ⟨path, transcript⟩, state⟩
  · simp at inside
    rw [inside] at winning
    exact Bool.false_ne_true winning
  · simp only [StateT.run_mk, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff] at inside
    obtain ⟨verdict, found, rfl⟩ := inside
    exact Bool.false_ne_true ((never _ _ _ _ _ _ verdict found) ▸ winning)

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain : Type}

/-- Nothing breaks the trivial provider: it has no commitment. -/
theorem Provider.trivial_not_broken (handles : Handles Empty Empty.elim)
    (seen : Seen prim Empty Empty.elim)
    (accepted : List (AnswerTable Empty (Name Empty) Empty.elim Empty.elim)) :
    ¬ (Provider.trivial prim Plain CoinType Coin).Broken handles seen accepted := by
  rintro (⟨_, _, _, entry, _⟩ | ⟨_, entry, _⟩)
  · exact entry.1.elim
  · exact entry.1.elim

/-- **The trivial provider's game has nothing to win.** -/
theorem Provider.trivial_game_zero [DecidableEq Plain] [∀ type, SampleableType (Coin type)]
    (Context : Type) [DecidableEq Context] (most : Empty → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) :
    ((Provider.trivial prim Plain CoinType Coin).game Context most messages openings drawing
      world start classes).bounded fun _ => 0 := by
  classical
  unfold Provider.game stateRestoration
  refine stateRestorationAt_zero id drawing
    (fun claim : Context × Handles Empty Empty.elim × Nat =>
      (Provider.trivial prim Plain CoinType Coin).openings claim.2.1 most claim.2.2)
    _ (CommitmentPackage.extractionWorld world) (start, [], []) _ _ (fun _ state => state)
    fun left claim _ opened _ state => ?_
  intro outcome member
  unfold Provider.gameVerdict at member
  split at member
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at member
    obtain ⟨tables, -, rfl⟩ := member
    exact decide_eq_false (Provider.trivial_not_broken _ _ _)
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
    rw [member]

end

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain : Type}

/-- The theorem of the trivial provider: no problem, and a bound of zero. -/
noncomputable def Provider.trivialTheorem [DecidableEq Plain]
    [∀ type, SampleableType (Coin type)]
    (Context : Type) [DecidableEq Context] (most : Empty → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) :
    ProviderTheorem (Provider.trivial prim Plain CoinType Coin) Context most messages openings
      drawing world start classes where
  problems := []
  route := Route.ofBounded (Provider.trivial_game_zero Context most messages openings drawing
    world start classes)

end

/-! ## The trivial provider's transfer -/

@[expose] public section

/-- A heard value with no handle, at another representation of handles. -/
def Heard.noHandle {Plain : Type} {Handle Other : Empty → Type} :
    Heard Plain Empty Handle → Heard Plain Empty Other
  | .plain value => .plain value
  | .oracle label _ => label.elim

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim Seed : Type}

/-- The handler of the built player of the ideal game at the trivial provider: a draw is passed
on, the primitive is answered by a world of the built player's own, and a cell is asked at the
same claim and heard values, at payloads. -/
def Provider.idealAtTrivialHandler (world : QueryImpl prim (StateT τ ProbComp)) :
    QueryImpl ((unifSpec + prim) + Cells Claim (Heard Plain Empty Empty.elim) Seed)
      (StateT τ (OracleComp
        (unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) Seed))) :=
  ⟨fun
    | .inl (.inl asked) => liftM
      ((unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) Seed).query
        (.inl asked))
    | .inl (.inr asked) => StateT.mk fun state => liftComp ((world asked).run state) _
    | .inr key => liftM
      ((unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) Seed).query
        (.inr (key.1, key.2.map Heard.noHandle)))⟩

/-- The built player of the ideal game at the trivial provider: the given player under the
handler, giving the same claim and heard values at payloads. -/
def Provider.toIdealAtTrivial (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Empty Empty.elim)
      Seed) (Claim × List (Heard Plain Empty Empty.elim) × Unit)) :
    Unit → OracleComp (unifSpec + Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim))
      Seed) (Claim × List (Heard Plain Empty (Salted Empty.elim Empty.elim)) × (Unit × Unit)) :=
  fun input => (fun given => (given.1, given.2.1.map Heard.noHandle, ((), ()))) <$>
    (simulateQ (Provider.idealAtTrivialHandler world) (player input)).run' start

end

public section

/-- What is heard with no handle is a plain value: through another representation of handles
it is told apart as before. -/
theorem Heard.noHandle_injective {Plain : Type} {Handle Other : Empty → Type} :
    Function.Injective (Heard.noHandle : Heard Plain Empty Handle → Heard Plain Empty Other) := by
  rintro (first | ⟨label, _⟩) (second | ⟨label', _⟩) same
  · cases same
    rfl
  · exact label'.elim
  · exact label.elim
  · exact label.elim

/-- A heard value with no handle is the heard value through any map of handles. -/
theorem Heard.noHandle_eq_mapHandle {Plain : Type} {Handle Other : Empty → Type}
    (change : ∀ label, Handle label → Other label) :
    (Heard.noHandle : Heard Plain Empty Handle → Heard Plain Empty Other) =
      Heard.mapHandle change := by
  funext heard
  cases heard with
  | plain _ => rfl
  | oracle label _ => exact label.elim

/-- A hearing process with its transcript through a map hears alike as the process, where the
carried transcript is read through the map. -/
theorem Hearing.Along.map_left {Message Other Transcript Mid Later : Type}
    {change : Message → Other} {carry : Transcript → Later} {carry' : Mid → Later}
    (through : Transcript → Mid)
    (same : ∀ transcript, carry' (through transcript) = carry transcript)
    {hearing : Hearing Message CoinType Coin Transcript} {other : Hearing Other CoinType Coin Later}
    (along : Hearing.Along change carry hearing other) :
    Hearing.Along change carry' (hearing.map through) other := by
  induction along with
  | done transcript => rw [← same]; exact .done _
  | reject => exact .reject
  | hear _ inner => exact .hear inner
  | coin type _ inner => exact .coin type inner

end

@[expose] public section

/-- A table of seeds read through a map of keys: the seed of a key is the seed of its image. -/
def Table.comap {K K' Seed : Type} (change : K → K') (table : (Table K' Seed).QueryCache) :
    (Table K Seed).QueryCache :=
  QueryCache.ofFn fun key => table (change key)

end

public section

/-- A step of a lazily sampled table at the image of a key, through a one-to-one map of keys, is
the step at the key of the table read through the map. -/
theorem randomOracle_run_comap {K K' Seed : Type} [DecidableEq K] [DecidableEq K']
    [SampleableType Seed] {change : K → K'} (injective : Function.Injective change) (key : K)
    (table : (Table K' Seed).QueryCache) :
    Prod.map id (Table.comap change) <$> ((Table K' Seed).randomOracle (change key)).run table =
      ((Table K Seed).randomOracle key).run (Table.comap change table) :=
  randomOracle_run_map (Table.comap change) (change key) key (fun _ => rfl) (fun cache seed => by
    refine QueryCache.ext fun other => ?_
    by_cases hit : other = key
    · subst hit
      simp [Table.comap]
    · simp [Table.comap, hit, injective.ne hit]) table

/-- A replay that asks the cells at the values through a one-to-one map, from a table, is the
replay that asks the cells at the values themselves, from the table read through the map. -/
theorem replay_run_comap {Message Other Claim Transcript Seed : Type} [DecidableEq Claim]
    [DecidableEq Message] [DecidableEq Other] [SampleableType Seed] {change : Message → Other}
    (injective : Function.Injective change)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (table : (Cells Claim Other Seed).QueryCache) :
    Prod.map id (Table.comap (cellAt change)) <$>
        (replay draw (fun before => (Cells Claim Other Seed).randomOracle
          (claim, before.map change)) hearing before heard).run table =
      (replay draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
        hearing before heard).run (Table.comap (cellAt change) table) := by
  rw [replay_eq_simulateQ, replay_eq_simulateQ (cell := fun before =>
    (Cells Claim Message Seed).randomOracle (claim, before)),
    map_run_simulateQ_eq_of_query_map_eq]
  intro before cache
  exact randomOracle_run_comap (cellAt_injective injective) (claim, before) cache

end

public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim View Output : Type}
  [DecidableEq Plain] [DecidableEq Claim] [∀ type, SampleableType (Coin type)]

/-- The committed game at the trivial provider is carried onto the ideal game: the built player
keeps to the budget of the given one, and wins as often. The cells of the two games are asked
at the same claim and heard values, the decision asks no query and reads no state of the
primitive, so the two verdicts agree on every play, and the world of the built player's own
answers the primitive as the game's world does. -/
theorem Provider.trivial_committed_le (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    let committed := (Provider.trivial prim Plain CoinType Coin).committed most names drawing
      world start classes valid
    let ideal := (Provider.trivial prim Plain CoinType Coin).ideal names drawing valid
    (∀ budget player, committed.within budget player →
      ideal.within budget (Provider.toIdealAtTrivial world start player)) ∧
    ∀ budget player, committed.within budget player →
      committed.advantage player ≤
        ideal.advantage (Provider.toIdealAtTrivial world start player) := by
  intro committed ideal
  refine ⟨fun budget player held => ?_, fun budget player _ => le_of_eq ?_⟩
  · refine within_translated_map (Provider.idealAtTrivialHandler world) start _ _ _ _ _ _ _ _ 0 0
      _ _ budget budget ?_ _ player held
    intro entry member
    simp only [List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    refine ⟨(cells, Sum.isRight), List.mem_cons_self, le_rfl, fun asked own => ?_⟩
    rcases asked with ((n | asked) | key)
    · simp [Provider.idealAtTrivialHandler]
    · simpa [Provider.idealAtTrivialHandler] using
        isQueryBoundP_liftComp_left (fun index => index.isRight = true) (by simp) _
    · simp [Provider.idealAtTrivialHandler]
  · refine advantage_translated_map (Provider.idealAtTrivialHandler world) start _ _ _ _ _ _ _ _ _
      0 _ _ (fun restored => (restored.1, Table.comap (cellAt Heard.noHandle) restored.2.2))
      ?setups ?queries ?referees player
    case setups => rfl
    case queries =>
      rintro ((n | asked) | key) own ⟨⟨⟩, table⟩
      · simp [Provider.idealAtTrivialHandler, tableWorld, ownDraws, drawsAnd]
      · simp only [Provider.idealAtTrivialHandler, StateT.run_mk]
        rw [simulateQ_tableWorld_ownDraws_liftComp, tableWorld_run_inl]
        simp [drawsAnd]
      · rw [tableWorld_run_inr, ← randomOracle_run_comap (cellAt_injective Heard.noHandle_injective)
          key table]
        simp only [Provider.idealAtTrivialHandler, StateT.run_monadLift, simulateQ_bind,
          simulateQ_pure, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, tableWorld_run_inr, StateT.run_pure, bind_map_left,
          map_bind, Functor.map_map, map_pure]
        rw [map_eq_bind_pure_comp]
        rfl
    case referees =>
      rintro ⟨⟩ ⟨claim, heard, ⟨⟩⟩ own ⟨⟨⟩, table⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind, id]
      rw [replay_tableWorld, replay_tableWorld, ← replay_run_comap Heard.noHandle_injective]
      have along : Hearing.Along Heard.noHandle
          (fun found : (View × Handles Empty Empty.elim) × Unit =>
            (found.1.1, Handles.mapHandle (fun label => label.elim) found.1.2))
          (((Provider.trivial prim Plain CoinType Coin).compile most names).hearing claim)
          ((names.acceptance.ideal Empty.elim
            (Provider.trivial prim Plain CoinType Coin).read).hearing claim) := by
        rw [Provider.trivial_hearing, Heard.noHandle_eq_mapHandle (fun label => label.elim)]
        exact (Hearing.along_positioned (fun label => label.elim) (names.hearing claim)
          []).map_left _ fun _ => rfl
      have replayed := replay_along drawing.draw (fun before =>
        (Cells Claim (Heard Plain Empty (Salted Empty.elim Empty.elim)) drawing.Seed).randomOracle
          (claim, before)) heard along []
      simp only [List.map_nil] at replayed
      rw [replayed]
      simp only [StateT.run_map, Functor.map_map, map_bind, bind_map_left]
      refine bind_congr fun found => ?_
      rcases found with ⟨_ | ⟨path, ⟨view, handles⟩, ⟨⟩⟩, cache⟩
      · rfl
      · obtain ⟨decided, same⟩ := computation_eq_pure_of_isEmpty (names.decision claim view).run
        have accepts : ∀ table : Handles Empty (Salted Empty.elim Empty.elim),
            (names.acceptance.ideal Empty.elim
              (Provider.trivial prim Plain CoinType Coin).read).accepts claim (view, table) () ↔
              decided.isSome := by
          intro table
          simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
            decideWith, NamedInteraction.acceptance, OptionT.run_mk]
          rw [OptionT.run_map, same]
          cases decided <;> simp
        dsimp only [Prod.map, Option.map, Provider.verdict, id]
        rw [Provider.trivial_decision most names claim (view, handles) ⟨fun asked => asked.1.elim⟩]
        simp [decideWith, NamedInteraction.over, same, accepts]

end

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim View Output : Type}
  [DecidableEq Plain] [DecidableEq Claim] [∀ type, SampleableType (Coin type)]

/-- A player of the trivial provider's game that gives no commitment, no opening and the
unit context, and asks nothing. -/
def Provider.trivialGameIdle (most : Empty → Nat) (messages openings : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) :
    ((Provider.trivial prim Plain CoinType Coin).game Unit most messages openings drawing world
      start classes).Player :=
  fun _ => pure (((), [], 0), [], ())

/-- The route of the committed game at the trivial provider: to the ideal game, by the
carrying, and to the trivial provider's game, whose built player asks nothing. The bound is the
ideal advantage. -/
noncomputable def Provider.trivialCommittedRoute (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) (messages openings : Nat) :
    Route ((Provider.trivial prim Plain CoinType Coin).committed most names drawing world start
        classes valid)
      [(Provider.trivial prim Plain CoinType Coin).ideal names drawing valid,
        (Provider.trivial prim Plain CoinType Coin).game Unit most messages openings drawing world
          start classes] :=
  have law := Provider.trivial_committed_le most names drawing world start classes valid
  { constructions :=
      (⟨Provider.toIdealAtTrivial world start, fun budget => budget, law.1⟩,
        ⟨fun _ => Provider.trivialGameIdle most messages openings drawing world start classes,
          fun budget => budget, fun _ _ _ _ _ _ => isQueryBoundP_pure _ _ _⟩, ())
    error := fun _ advantages => advantages.headD 0
    monotone := fun _ _ _ related => by
      cases related with
      | nil => exact le_rfl
      | cons first _ => exact first
    bound := law.2 }

/-- **The transfer at the trivial provider**: from the non-interactive game of an interaction
with no oracle message, by the route of the line and then the route of the committed game, to
the ideal game and the trivial provider's game. -/
noncomputable def Provider.trivialTransfer {Bytes : Type} [DecidableEq Bytes]
    (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (line : Line Claim (Heard Plain Empty Empty.elim) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) (messages openings : Nat) :
    Route ((Provider.trivial prim Plain CoinType Coin).nonInteractive most names line drawing
        world start classes valid)
      [(Provider.trivial prim Plain CoinType Coin).ideal names drawing valid,
        (Provider.trivial prim Plain CoinType Coin).game Unit most messages openings drawing world
          start classes] :=
  ((Provider.trivial prim Plain CoinType Coin).lineRoute most names line drawing world start
    classes valid).substitute
    (Provider.trivialCommittedRoute most names drawing world start classes valid messages openings)

end

public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Claim View Output : Type}
  [DecidableEq CoinType] [DecidableEq Plain] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)]

/-- **The bound of an interaction with no oracle message is the deployed route at the trivial
provider.** From a round-by-round record of the interaction at payloads, the non-interactive
game of the compiled interaction is bounded by the number of cells and blocks times the ratio
of the drawing and the largest error of a block. -/
theorem Provider.trivial_bounded {Bytes : Type} [DecidableEq Bytes] (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (line : Line Claim (Heard Plain Empty Empty.elim) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    {error : Claim → Path (Heard Plain Empty (Salted (fun _ => Unit) Empty.elim)) CoinType Coin →
      ENNReal}
    (sound : RoundByRound (names.acceptance.ideal (fun _ => Unit) fun label => label.elim)
      (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
      (Backward.unit _ CoinType Coin Claim) error)
    (blocks : Nat)
    (atMost : ∀ claim,
      ((names.ideal (Payload := Empty.elim) Empty.elim fun label => label.elim).hearing
        claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    ((Provider.trivial prim Plain CoinType Coin).nonInteractive most names line drawing world
        start classes valid).bounded
      fun budget => ((budget cells + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
  exact fun budget player held =>
    ((Provider.trivial prim Plain CoinType Coin).deployed most names line drawing world start
      classes valid Unit 0 0
      (Provider.trivialTransfer most names line drawing world start classes valid 0 0)
      (sound.idealRoute Empty.elim drawing blocks atMost largest below)
      (Provider.trivialTheorem Unit most 0 0 drawing world start classes)).bound budget player
      held

end

end Demonstrandum
