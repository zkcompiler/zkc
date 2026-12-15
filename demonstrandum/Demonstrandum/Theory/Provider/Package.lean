module

public import Demonstrandum.Theory.Provider.Route
public import Demonstrandum.Theory.Commitment.Route
public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Commitment.Players

/-!
# The transfer of the provider of a commitment package

The provider of a commitment package (`Provider.ofPackage`) is deployed from the package's own
route, with no hole of its own: its transfer (`Provider.packageTransfer`) is the route of the
line and then the route of its committed game (`Provider.packageRoute`), and its theorem
(`Provider.packageTheorem`) carries its game at one opening to the package's game of
extraction.

The committed game of the provider is the package's committed game, the value of the opening
read as the answer (`Provider.ofPackage_committed_advantage`); so the route of its committed
game is the package's bound with the package's built players. The provider's ideal game is the
package's. Its game at one opening is the package's game of extraction, with the player's own
table for the cells of the openings (`Provider.ofPackage_game_advantage_translated`): its
opening phase hears one value, and its tables are broken exactly where the package's
extraction is (`Provider.broken_iff_of_extracts`). The context of its game is the claim and
the values heard before the opening, and the package's built player of the game of
extraction is a player of it (`packagePlayer`), with the same advantage.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

section Logged

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Label : Type} {Com : Label → Type}

/-- The logged world of a primitive, with what it logged and noted forgotten, is the world. -/
theorem CommitmentPackage.logged_run_forget (world : QueryImpl prim (StateT τ ProbComp))
    {α : Type} (computation : OracleComp prim α)
    (trace : CommitmentPackage.Trace τ prim Label Com) :
    Prod.map id (fun trace : CommitmentPackage.Trace τ prim Label Com => trace.1) <$>
        (simulateQ (CommitmentPackage.logged world) computation).run trace =
      (simulateQ world computation).run trace.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ _ (fun asked trace => by
    obtain ⟨state, log, seen⟩ := trace
    simp [CommitmentPackage.logged]) computation trace

end Logged

section Committed

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (Kept : Label → Type)
  (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
  (opens : List ((label : Label) × Com label × Payload label × Kept label) →
    List ((label : Label) × Com label × Position label) → Plain)

/-- What a player of the committed game of a provider gives, as a player of the committed game
of a package gives it: the answer of soundness is a unit, and an output with no witness. -/
def soundnessAnswer {Claim Message : Type} (played : Claim × List Message × Unit) :
    Claim × List Message × (Unit × Unit) :=
  (played.1, played.2.1, ((), ()))

/-- A player that gives what a player of soundness gives, as a player that gives an output with
no witness. -/
def soundnessPlayer {Index Claim Message : Type} {spec : OracleSpec.{0, 0} Index}
    (player : Unit → OracleComp spec (Claim × List Message × Unit)) :
    Unit → OracleComp spec (Claim × List Message × (Unit × Unit)) :=
  fun input => soundnessAnswer <$> player input

omit [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)] in
/-- A step of the world of the package's committed game, with what the hash logged and noted
forgotten, is the step of the world of the provider's committed game. -/
theorem CommitmentPackage.committedWorld_forget {Seed : Type} [SampleableType Seed]
    (world : QueryImpl prim (StateT τ ProbComp)) (messages : Nat)
    (asked : ((ℕ ⊕ ι) ⊕ (Claim × List (Heard Plain Label Com))))
    (state : CommitmentPackage.Trace τ prim Label Com ×
      (Cells Claim (Heard Plain Label Com) Seed).QueryCache) :
    Prod.map id (fun state : CommitmentPackage.Trace τ prim Label Com ×
        (Cells Claim (Heard Plain Label Com) Seed).QueryCache => (state.1.1, state.2)) <$>
        (tableWorld (drawsAnd (CommitmentPackage.logged world)) (CommitmentPackage.notes messages)
          asked).run state =
      (tableWorld (drawsAnd world) (fun _ state => state) asked).run (state.1.1, state.2) := by
  obtain ⟨⟨state, log, seen⟩, table⟩ := state
  rcases asked with (asked | asked) | key
  · simp [tableWorld, drawsAnd]
  · simp [tableWorld, drawsAnd, CommitmentPackage.logged]
  · simp [tableWorld, CommitmentPackage.notes]

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- The verdict of soundness of the provider of a package, at the state of the primitive, is
the package's verdict at the constant extractor, at a trace with that state. -/
theorem Provider.ofPackage_verdict (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (messages : Nat) (world : QueryImpl prim (StateT τ ProbComp)) (valid : Claim → Prop)
    (trace : CommitmentPackage.Trace τ prim Label Com) (claim : Claim)
    (path : Path (Heard Plain Label Com) CoinType Coin)
    (transcript : (View × Handles Label Com) × Plain) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).verdict most names world valid trace.1 claim path transcript ()).run' trace.1 =
      (package.verdict names.acceptance messages world (fun claim (_ : Unit) => valid claim)
        (fun _ (_ : Unit) => True) (fun _ _ _ _ => some ()) trace claim path transcript
        ((), ())).run' trace := by
  rw [← Provider.verdict_acceptance]
  simp only [Provider.verdict, CommitmentPackage.verdict, Provider.ofPackage_decision,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [← CommitmentPackage.logged_run_forget world _ trace, bind_map_left]
  refine bind_congr fun decided => ?_
  rcases decided with ⟨_ | ⟨⟩, _⟩ <;> simp

omit [∀ label, DecidableEq (Payload label)] in
/-- **The committed game of the provider of a package is the package's committed game for
soundness.** A player of the first wins as often as the same player, giving its answer as a
unit and no witness, wins the second with the constant extractor and the relation of validity:
the package's world logs and takes note of what the provider's does not, and the verdict of
soundness reads neither. -/
theorem Provider.ofPackage_committed_advantage (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).committed most names drawing world start classes valid).advantage player =
      (package.committed names.acceptance drawing messages world start classes
        (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
        (fun _ _ _ _ => some ())).advantage (soundnessPlayer player) := by
  simp only [Provider.committed, CommitmentPackage.committed]
  rw [stateRestoration_advantage]
  refine Eq.trans ?_ (stateRestoration_advantage drawing (package.compile names.acceptance).hearing
    (unifSpec + prim) (drawsAnd (CommitmentPackage.logged world)) (start, [], []) (beside classes)
    (package.verdict names.acceptance messages world (fun claim (_ : Unit) => valid claim)
      (fun _ (_ : Unit) => True) (fun _ _ _ _ => some ())) (CommitmentPackage.notes messages)
    (soundnessPlayer player)).symm
  simp only [soundnessPlayer, simulateQ_map, StateT.run_map, bind_map_left]
  rw [← map_run_simulateQ_eq_of_query_map_eq _ _ _
    (CommitmentPackage.committedWorld_forget world messages) (player ()) ((start, [], []), ∅),
    bind_map_left]
  congr 2
  refine bind_congr fun played => ?_
  rw [Provider.ofPackage_hearing]
  refine bind_congr fun replayed => ?_
  rcases replayed with _ | found
  · rfl
  · exact Provider.ofPackage_verdict package read Kept commit opens most names messages world valid
      played.2.1 played.1.1 found.1 found.2

end Committed

section Openings

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  {m : Type → Type} [Monad m] [LawfulMonad m]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)

/-- A process that hears, replayed on no more values, gives nothing. -/
theorem replay_hear_nil (next : Message → Hearing Message CoinType Coin Transcript)
    (before : List Message) :
    replay draw cell (.hear next) before [] = pure none := by
  simp [replay, settle]

/-- A process that hears, replayed on a value and more, is the process after the value replayed
on the rest, with the value heard first. -/
theorem replay_hear_cons (next : Message → Hearing Message CoinType Coin Transcript)
    (before : List Message) (message : Message) (rest : List Message) :
    replay draw cell (.hear next) before (message :: rest) =
      Option.map (fun found => (.heard message :: found.1, found.2)) <$>
        replay draw cell (next message) (before ++ [message]) rest := by
  simp only [replay, settle, pure_bind, List.nil_append, map_eq_bind_pure_comp]
  rfl

/-- Processes that hear a number of values in turn, with no coin, and end with them: replayed,
they give those values where there are that many, and nothing otherwise; the replay draws
nothing. -/
theorem replay_hearsInTurn (hearings : Nat → Hearing Message CoinType Coin (List Message))
    (zero : hearings 0 = .done [])
    (succ : ∀ count, hearings (count + 1) = .hear fun value => (hearings count).map (value :: ·)) :
    ∀ (count : Nat) {Later : Type} (change : List Message → Later) (before heard : List Message),
      replay draw cell ((hearings count).map change) before heard =
        pure (if heard.length = count then
          some (heard.map (Path.Step.heard (CoinType := CoinType) (Coin := Coin)), change heard)
          else none)
  | 0, _, change, before, [] => by
    rw [zero]
    simp only [Hearing.map]
    rw [replay_done_nil]
    rfl
  | 0, _, change, before, value :: rest => by
    rw [zero]
    simp only [Hearing.map]
    rw [replay_done_cons]
    simp
  | count + 1, _, change, before, [] => by
    rw [succ]
    simp only [Hearing.map]
    rw [replay_hear_nil]
    simp
  | count + 1, _, change, before, value :: rest => by
    rw [succ]
    simp only [Hearing.map]
    rw [replay_hear_cons, Hearing.map_map,
      replay_hearsInTurn hearings zero succ count _ (before ++ [value]) rest]
    by_cases same : rest.length = count <;> simp [same]

/-- The same with the transcript as it is. -/
theorem replay_hearsInTurn_self (hearings : Nat → Hearing Message CoinType Coin (List Message))
    (zero : hearings 0 = .done [])
    (succ : ∀ count, hearings (count + 1) = .hear fun value => (hearings count).map (value :: ·))
    (count : Nat) (before heard : List Message) :
    replay draw cell (hearings count) before heard =
      pure (if heard.length = count then
        some (heard.map (Path.Step.heard (CoinType := CoinType) (Coin := Coin)), heard)
      else none) := by
  have mapped := replay_hearsInTurn draw cell hearings zero succ count id before heard
  rwa [Hearing.map_id] at mapped

end Openings

section Game

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Opening : Type}
  [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (Kept : Label → Type)
  (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
  (opens : List ((label : Label) × Com label × Payload label × Kept label) →
    List ((label : Label) × Com label × Position label) → Plain)

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)] in
/-- The openings of the provider of a package, replayed: a number of openings of one value
each hear that many values, with no coin, so the replay draws nothing. -/
theorem Provider.ofPackage_openings_replay (handles : Handles Label Com) (most : Label → Nat)
    {Seed : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Plain → m Seed)
    (count : Nat) (before heard : List Plain) :
    replay draw cell ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept
        commit opens).openings handles most count) before heard =
      pure (if heard.length = count then
        some (heard.map (Path.Step.heard (CoinType := CoinType) (Coin := Coin)), heard)
      else none) :=
  replay_hearsInTurn_self draw cell
    (fun count => (Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept
      commit opens).openings handles most count) rfl (fun _ => rfl) count before heard

/-- What a player of the provider's game at one opening offers the game of the package: the
value opened, where it gives one opening of one value, and nothing otherwise. -/
@[expose] def onceOpened {Plain : Type} : Nat → List Plain → Option Plain
  | 1, [value] => some value
  | _, _ => none

omit [DecidableEq Plain] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- Accepted tables break a provider all of whose labels extract exactly where one of them
answers a position of a commitment otherwise than the payload extracted from its log. -/
theorem Provider.broken_iff_of_extracts
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (handles : Handles Label Com) (seen : Seen prim Label Com)
    (accepted : List (AnswerTable Label Com Position Reply)) :
    P.Broken handles seen accepted ↔
      ∃ answers ∈ accepted, ∃ entry ∈ handles, ∃ position reply,
        answers entry.1 entry.2 position = some reply ∧
          reply ≠ P.read entry.1 (extract entry.1 entry.2 (seen.logOf entry)) position := by
  constructor
  · rintro (⟨answers, member, entry, inside, found, holding, position, reply, answered, wrong⟩ |
      ⟨entry, _, binds, _⟩)
    · rw [extracts, Holding.extracts.injEq] at holding
      subst holding
      exact ⟨answers, member, entry, inside, position, reply, answered, wrong⟩
    · rw [extracts] at binds
      exact absurd binds nofun
  · rintro ⟨answers, member, entry, inside, position, reply, answered, wrong⟩
    exact Or.inl ⟨answers, member, entry, inside, _, extracts entry.1, position, reply, answered,
      wrong⟩

omit [DecidableEq Plain] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- No table breaks a provider where none is accepted. -/
theorem Provider.not_broken_nil
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (handles : Handles Label Com) (seen : Seen prim Label Com) :
    ¬ P.Broken handles seen [] := by
  rintro (⟨_, member, _⟩ | ⟨_, _, _, ⟨_, member, _⟩, _⟩) <;> exact absurd member List.not_mem_nil

omit [∀ label, DecidableEq (Payload label)] in
/-- **The game of the provider of a package at one opening, as the game of the package.** After
the player's play in the world of the provider's game, the verdict of the game of the package
on the commitments it gives and the value opened, where it gives one opening of one value. -/
theorem Provider.ofPackage_game_advantage (Context : Type) [DecidableEq Context]
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (player : Unit → OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells (Context × Handles Label Com × Nat) Plain drawing.Seed)
      ((Context × Handles Label Com × Nat) × List Plain × Unit)) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).game Context most messages 1 drawing world start classes).advantage player =
      Pr{let outcome ← (simulateQ (tableWorld (CommitmentPackage.extractionWorld world)
          fun _ state => state) (player ())).run ((start, [], []), ∅) >>= fun played =>
        package.extractionVerdict messages read world
          (played.1.1.2.1, onceOpened played.1.1.2.2 played.1.2.1) played.2.1}[outcome = true] := by
  simp only [Provider.game]
  rw [stateRestoration_advantage]
  congr 2
  refine bind_congr fun played => ?_
  obtain ⟨⟨⟨context, handles, count⟩, heard, ⟨⟩⟩, trace, cache⟩ := played
  rw [Provider.ofPackage_openings_replay]
  simp only [StateT.run'_eq, StateT.run_pure, map_pure, pure_bind]
  rcases count with _ | _ | count <;> rcases heard with _ | ⟨value, _ | ⟨other, rest⟩⟩ <;>
    simp [onceOpened, CommitmentPackage.extractionVerdict, Provider.not_broken_nil,
      Provider.gameVerdict]
  · rcases opened : package.opening value with _ | opening
    · split_ifs <;> simp [Provider.not_broken_nil]
    · simp only [Option.elim]
      split_ifs
      · simp only [StateT.run_map, Functor.map_map]
        refine congrArg (· <$> _) (funext fun found => ?_)
        rcases found with ⟨_ | answers, state⟩
        · simp [Provider.not_broken_nil]
        · simp [Provider.broken_iff_of_extracts (Provider.ofPackage (CoinType := CoinType)
            (Coin := Coin) package read Kept commit opens) package.extract (fun _ => rfl)]
      · simp
  · split <;> rfl

end Game

section OwnCells

variable {κ σ K Seed : Type} {rest : OracleSpec.{0, 0} κ} [SampleableType Seed] [DecidableEq K]

/-- The handler that answers the cells of a game with a table from a table of the player's
own, and passes on the other oracles, among which are the player's own draws. -/
@[expose] def ownCells : QueryImpl ((unifSpec + rest) + Table K Seed)
    (StateT (Table K Seed).QueryCache (OracleComp (unifSpec + rest))) :=
  ⟨fun
    | .inl asked => liftM ((unifSpec + rest).query asked)
    | .inr key => StateT.mk fun table =>
      liftComp (((Table K Seed).randomOracle key).run table) (unifSpec + rest)⟩

/-- A computation under a table of its own, in a world beside the draws, is the computation in
the world of a game with the table that notes nothing of the keys, with the two states
swapped. -/
theorem run_simulateQ_ownCells (world : QueryImpl (unifSpec + rest) (StateT σ ProbComp))
    (passes : ∀ (asked : ℕ) (state : σ), (world (.inl asked)).run state =
      (fun value => (value, state)) <$> (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))))
    {α : Type} (computation : OracleComp ((unifSpec + rest) + Table K Seed) α) (state : σ)
    (table : (Table K Seed).QueryCache) :
    (simulateQ world ((simulateQ ownCells computation).run table)).run state =
      (fun result => ((result.1, result.2.2), result.2.1)) <$>
        (simulateQ (tableWorld world fun _ state => state) computation).run (state, table) := by
  have swapped := map_run_simulateQ_eq_of_query_map_eq
    (tableWorld world fun _ state => state) (underWorld ownCells world) Prod.swap ?_ computation
    (state, table)
  · rw [Prod.swap_prod_mk] at swapped
    rw [run_simulateQ_under, ← swapped, Functor.map_map]
    rfl
  rintro (asked | key) ⟨state, table⟩
  · simp [tableWorld, underWorld, ownCells]
  · simp only [tableWorld, underWorld, ownCells, StateT.run_mk, run_simulateQ_liftComp world passes]
    simp

end OwnCells

section Theorem

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Opening : Type}
  [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (Kept : Label → Type)
  (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
  (opens : List ((label : Label) × Com label × Payload label × Kept label) →
    List ((label : Label) × Com label × Position label) → Plain)

/-- What a player of the provider's game at one opening gives the game of the package: the
commitments that it claims, and the value opened where it gives one opening of one value. -/
@[expose] def onceOffered {Context Plain Handles : Type}
    (played : (Context × Handles × Nat) × List Plain × Unit) : Handles × Option Plain :=
  (played.1.2.1, onceOpened played.1.2.2 played.2.1)

/-- The player of the game of the package that a player of the provider's game at one opening
is: under a table of cells of its own, it gives what `onceOffered` says. -/
@[expose] def onceTranslated {Context Seed : Type} [DecidableEq Context] [SampleableType Seed]
    (player : Unit → OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells (Context × Handles Label Com × Nat) Plain Seed)
      ((Context × Handles Label Com × Nat) × List Plain × Unit)) :
    Unit → OracleComp (unifSpec + (prim + CommitmentPackage.Declares Label Com))
      (Handles Label Com × Option Plain) :=
  fun input => onceOffered <$> translated ownCells ∅ player input

omit [∀ label, DecidableEq (Payload label)] in
/-- The player of the provider's game at one opening, under a table of its own, as a player
of the game of the package: the same advantage. -/
theorem Provider.ofPackage_game_advantage_translated (Context : Type) [DecidableEq Context]
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (player : Unit → OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells (Context × Handles Label Com × Nat) Plain drawing.Seed)
      ((Context × Handles Label Com × Nat) × List Plain × Unit)) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).game Context most messages 1 drawing world start classes).advantage player =
      (package.extraction messages read world start classes).advantage
        (onceTranslated player) := by
  rw [Provider.ofPackage_game_advantage, CommitmentPackage.extraction_advantage]
  simp only [onceTranslated, translated, StateT.run'_eq, simulateQ_map, StateT.run_map,
    Functor.map_map]
  rw [run_simulateQ_ownCells (CommitmentPackage.extractionWorld world) (fun _ _ => rfl),
    bind_map_left, bind_map_left]
  rfl

omit [∀ label, DecidableEq (Payload label)] in
/-- The player of the provider's game at one opening, under a table of its own, keeps to the
budget in the game of the package: each class of that game is a class of the provider's game
of the same name, and a cell asks only draws. -/
theorem Provider.ofPackage_game_within_translated (Context : Type) [DecidableEq Context]
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (budget : Budget)
    (player : Unit → OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells (Context × Handles Label Com × Nat) Plain drawing.Seed)
      ((Context × Handles Label Com × Nat) × List Plain × Unit))
    (held : ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).game Context most messages 1 drawing world start classes).within budget player) :
    (package.extraction messages read world start classes).within budget
      (onceTranslated player) := by
  refine within_translated_map ownCells ∅ _ _ _ _ _ _ _ _ 0 0 _ _ budget budget ?_ onceOffered
    player held
  intro entry member
  rcases List.mem_cons.mp member with rfl | member
  · refine ⟨(CommitmentPackage.declared, Sum.elim (Sum.elim (fun _ => false)
      (Sum.elim (fun _ => false) fun _ => true)) fun _ => false), ?_, le_rfl, fun asked own => ?_⟩
    · simp [beside]
    · rcases asked with ((n | asked | entry) | key)
      · simp [ownCells]
      · simp [ownCells]
      · simp [ownCells]
      · simpa [ownCells] using isQueryBoundP_liftComp_left _ (by simp) _
  · obtain ⟨original, inClasses, rfl⟩ := List.mem_map.mp member
    refine ⟨(original.1, Sum.elim (Sum.elim (fun _ => false)
      (Sum.elim original.2 fun _ => false)) fun _ => false), ?_, le_rfl, fun asked own => ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨original, inClasses, rfl⟩), rfl⟩, rfl⟩)
    · rcases asked with ((n | asked | entry) | key)
      · simp [ownCells]
      · by_cases hit : original.2 asked <;> simp [ownCells, hit]
      · simp [ownCells]
      · simpa [ownCells] using isQueryBoundP_liftComp_left _ (by simp) _

end Theorem

section Cells

variable {κ σ K Seed : Type} {others : OracleSpec.{0, 0} κ} [SampleableType Seed] [DecidableEq K]

/-- A computation that asks no cell, in the world of a game with a table, is the computation
in the world, and leaves the table as it was. -/
theorem run_simulateQ_tableWorld_liftComp (world : QueryImpl others (StateT σ ProbComp))
    (noted : K → σ → σ) {α : Type} (computation : OracleComp others α) (state : σ)
    (table : (Table K Seed).QueryCache) :
    (simulateQ (tableWorld world noted) (liftComp computation (others + Table K Seed))).run
        (state, table) =
      (fun result => (result.1, (result.2, table))) <$>
        (simulateQ world computation).run state := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind asked continuation same =>
    rw [liftComp_bind, liftComp_query]
    change (simulateQ (tableWorld world noted)
      (liftM ((others + Table K Seed).query (.inl asked)) >>=
        fun value => liftComp (continuation value) (others + Table K Seed))).run
          (state, table) = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, tableWorld_run_inl,
      bind_map_left, same, map_bind]

omit [SampleableType Seed] [DecidableEq K] in
/-- A computation lifted beside cells asks a class of the oracles beside them as often as it
did a class that agrees with it on the computation's oracles. -/
theorem IsQueryBoundP.liftComp_cells {α : Type} {computation : OracleComp others α}
    {counted : κ → Bool} (lifted : κ ⊕ K → Bool)
    (agrees : ∀ index, lifted (.inl index) = counted index)
    {count : Nat} (held : computation.IsQueryBoundP (fun index => counted index = true) count) :
    (liftComp computation (others + Table K Seed)).IsQueryBoundP
      (fun index => lifted index = true) count := by
  induction computation using OracleComp.inductionOn generalizing count with
  | pure value => simp
  | query_bind asked continuation same =>
    rw [isQueryBoundP_query_bind_iff] at held
    rw [liftComp_bind, liftComp_query]
    change IsQueryBoundP (liftM ((others + Table K Seed).query (.inl asked)) >>=
      fun value => liftComp (continuation value) (others + Table K Seed)) _ count
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨by simpa [agrees] using held.1, fun value => ?_⟩
    have next := same value (held.2 value)
    rcases hit : counted asked <;> simpa [hit, agrees] using next

omit [SampleableType Seed] [DecidableEq K] in
/-- A computation lifted beside cells asks no cell. -/
theorem isQueryBoundP_liftComp_cells {α : Type} (computation : OracleComp others α) (count : Nat) :
    (liftComp computation (others + Table K Seed)).IsQueryBoundP
      (fun index => index.isRight = true) count :=
  IsQueryBoundP.liftComp_cells (counted := fun _ => false) _ (fun _ => rfl) (by simp)

end Cells

section Transfer

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Opening Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (Kept : Label → Type)
  (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
  (opens : List ((label : Label) × Com label × Payload label × Kept label) →
    List ((label : Label) × Com label × Position label) → Plain)

/-- What a player of the committed game of a package gives the provider's game at one
opening: the claim and the values heard before the opening as the context, the commitments
among them, and the opening, where the last of the first `messages` values is a plain value,
as the one opening. -/
@[expose] def packageOutput (messages : Nat) {Answer : Type}
    (played : Claim × List (Heard Plain Label Com) × Answer) :
    ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain × Unit :=
  (((played.1, (played.2.1.take messages).dropLast),
      Heard.handles (played.2.1.take messages).dropLast,
      (openingOf (played.2.1.take messages)).toList.length),
    (openingOf (played.2.1.take messages)).toList, ())

/-- The player of the provider's game built from a player of the committed game of a package:
the given player under the handler of the construction of the package, which declares the
commitments of each key as it is asked and answers the cells from a table of its own, and then
what `packageOutput` says. It asks no cell of the provider's game. -/
@[expose] def packagePlayer (messages : Nat) {Seed Seed' Answer : Type} [SampleableType Seed]
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Answer)) :
    Unit → OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain Seed')
      (((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain × Unit) :=
  fun input => liftComp ((fun played => packageOutput messages played.1) <$>
    (simulateQ (CommitmentPackage.extractionHandler messages) (player input)).run ∅) _

omit [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] in
/-- What the built player gives, as the provider's game at one opening reads it, is what the
construction of the package gives. -/
theorem onceOffered_packageOutput (messages : Nat) {Answer : Type}
    (played : Claim × List (Heard Plain Label Com) × Answer) :
    onceOffered (packageOutput messages played) =
      (Heard.handles (played.2.1.take messages).dropLast,
        openingOf (played.2.1.take messages)) := by
  simp only [onceOffered, packageOutput]
  rcases openingOf (played.2.1.take messages) <;> rfl

omit [∀ label, DecidableEq (Payload label)] in
/-- The built player has the advantage in the provider's game at one opening that the
construction of the package has in the game of the package. -/
theorem Provider.ofPackage_game_advantage_packagePlayer (most : Label → Nat) (messages : Nat)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) {Answer : Type}
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Answer)) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
        classes).advantage (packagePlayer messages player) =
      (package.extraction messages read world start classes).advantage
        (CommitmentPackage.toExtraction messages player) := by
  rw [Provider.ofPackage_game_advantage package read Kept commit opens
    (Claim × List (Heard Plain Label Com)) most messages drawing world start classes
    (packagePlayer messages player), package.extraction_advantage_toExtraction messages read
    world start classes player]
  simp only [packagePlayer, run_simulateQ_tableWorld_liftComp, bind_map_left, simulateQ_map,
    StateT.run_map]
  rw [run_simulateQ_extractionHandler world _ messages ?draws ?hashes ?declares]
  case draws => intro asked trace; rfl
  case hashes => intro asked trace; rfl
  case declares => intro entry trace; rfl
  rw [bind_map_left]
  congr 2
  refine bind_congr fun played => ?_
  exact congrArg (fun offered => package.extractionVerdict messages read world offered _)
    (onceOffered_packageOutput messages played.1)

omit [∀ label, DecidableEq (Payload label)] in
/-- The built player keeps to the counts of the construction of the package: it asks no cell,
declares at most `messages` commitments for each cell that the given player asks, and asks a
class of the primitive as the given player does. -/
theorem Provider.ofPackage_game_within_packagePlayer
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (valid : Claim → Prop) (budget : Budget)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit))
    (held : ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).committed most names drawing world start classes valid).within budget player) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
        classes).within (CommitmentPackage.extractionCounts messages budget)
      (packagePlayer messages player) := by
  have cellsHeld : (player ()).IsQueryBoundP (fun index => index.isRight = true) (budget cells) :=
    held () _ List.mem_cons_self
  intro input entry member
  cases input
  rcases List.mem_cons.mp member with rfl | member
  · exact isQueryBoundP_liftComp_cells _ _
  obtain ⟨besideEntry, besideMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨inner, innerMember, rfl⟩ := List.mem_map.mp besideMember
  rcases List.mem_cons.mp innerMember with rfl | innerMember
  · have declared := toExtraction_declared messages player _ cellsHeld
    simp only [CommitmentPackage.toExtraction, bind_pure_comp, isQueryBoundP_map_iff] at declared
    refine (IsQueryBoundP.liftComp_cells _ (fun index => ?_)
      ((isQueryBoundP_map_iff _ _ _).2 declared)).mono ?_
    · rcases index with n | asked | entry <;> rfl
    · simp [CommitmentPackage.extractionCounts]
  · obtain ⟨original, inClasses, rfl⟩ := List.mem_map.mp innerMember
    have hashHeld := toExtraction_hash messages player _ original.2 (held () (original.1, _)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨original, inClasses, rfl⟩,
        rfl⟩)))
    simp only [CommitmentPackage.toExtraction, bind_pure_comp, isQueryBoundP_map_iff] at hashHeld
    refine (IsQueryBoundP.liftComp_cells _ (fun index => ?_)
      ((isQueryBoundP_map_iff _ _ _).2 hashHeld)).mono ?_
    · rcases index with n | asked | entry <;> rfl
    · simp [CommitmentPackage.extractionCounts]

omit [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)] in
/-- The construction of the package reads no answer of the player: it builds the same player
from a player with its answer changed for the soundness of the package. -/
theorem toExtraction_soundnessPlayer (messages : Nat) {Seed : Type} [SampleableType Seed]
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Unit)) :
    CommitmentPackage.toExtraction messages (soundnessPlayer player) =
      CommitmentPackage.toExtraction messages player := by
  funext input
  simp only [CommitmentPackage.toExtraction, soundnessPlayer, simulateQ_map, StateT.run_map,
    bind_map_left]
  rfl

omit [∀ label, DecidableEq (Payload label)] in
/-- A player of the committed game of the provider of a package, with its answer changed for
the soundness of the package, keeps to the same budget in the committed game of the
package: the two games have the same oracles and classes. -/
theorem Provider.ofPackage_committed_within
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (valid : Claim → Prop) (budget : Budget)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit))
    (held : ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).committed most names drawing world start classes valid).within budget player) :
    (package.committed names.acceptance drawing messages world start classes
        (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
        (fun _ _ _ _ => some ())).within budget (soundnessPlayer player) := by
  intro input entry member
  exact (isQueryBoundP_map_iff _ _ _).2 (held input entry member)

end Transfer

section Route

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Opening Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (Kept : Label → Type)
  (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
  (opens : List ((label : Label) × Com label × Payload label × Kept label) →
    List ((label : Label) × Com label × Position label) → Plain)

/-- **The route of the provider of a package.** From its committed game to its ideal game and
its game at one opening, with the context the claim and the values heard before the opening:
the route of the package, carried. The player of the ideal game is the package's; the player
of the provider's game runs the package's construction and gives the commitments and the
opening that it gives. The bound is the sum of the two advantages. It needs that the compiled
interaction hears at most `messages` values. -/
noncomputable def Provider.packageRoute
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, (((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read
      Kept commit opens).compile most names).hearing claim).heardAtMost messages)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).committed most names drawing world start classes valid)
      [(Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).ideal names drawing valid,
        (Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] :=
  have law := package.committed_le names.acceptance drawing messages
    (fun claim => by
      have heard := atMost claim
      rw [Provider.ofPackage_hearing] at heard
      exact heard) read world start
    classes (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
    (fun _ _ _ _ => some ())
  { constructions :=
      (⟨fun player => package.toIdeal messages world start (soundnessPlayer player),
          fun budget => budget, fun budget player held => law.1 budget _
            (Provider.ofPackage_committed_within package read Kept commit opens names most
              messages drawing world start classes valid budget player held)⟩,
        ⟨fun player => packagePlayer messages player, CommitmentPackage.extractionCounts messages,
          fun budget player held => Provider.ofPackage_game_within_packagePlayer package read Kept
            commit opens names most messages drawing world start classes valid budget player held⟩,
        ())
    error := fun _ advantages => advantages.sum
    monotone := fun _ _ _ related => List.Forall₂.sum_le_sum related
    bound := fun budget player held => by
      have bound := (Provider.ofPackage_committed_advantage package read Kept commit opens most
        names drawing messages world start classes valid player).trans_le
        (law.2.2 budget (soundnessPlayer player) (Provider.ofPackage_committed_within package read
          Kept commit opens names most messages drawing world start classes valid budget player
          held))
      refine bound.trans_eq ?_
      simp only [Constructions.advantages, List.sum_cons, List.sum_nil, add_zero]
      exact congrArg _ ((congrArg _ (toExtraction_soundnessPlayer messages player)).trans
        (Provider.ofPackage_game_advantage_packagePlayer package read Kept commit opens most
          messages drawing world start classes player).symm) }

/-- **The transfer of the provider of a package.** From its non-interactive game to its ideal
game and its game at one opening: the route of the line, and then the route of the provider of
the package. -/
noncomputable def Provider.packageTransfer {Bytes : Type} [DecidableEq Bytes]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, (((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read
      Kept commit opens).compile most names).hearing claim).heardAtMost messages)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).nonInteractive most names line drawing world start classes valid)
      [(Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).ideal names drawing valid,
        (Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] :=
  ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
      opens).lineRoute most names line drawing world start classes valid).substitute
    (Provider.packageRoute package read Kept commit opens names most messages atMost drawing world
      start classes valid)

end Route

section Theorem

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Opening : Type}
  [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (Kept : Label → Type)
  (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
  (opens : List ((label : Label) × Com label × Payload label × Kept label) →
    List ((label : Label) × Com label × Position label) → Plain)

/-- **The theorem of the provider of a package.** Its game at one opening, with any context,
is the game of the package: the player under a table of cells of its own, with the same
advantage and within the same budget. A bound of the game of the package (a hash's) discharges
it. -/
@[expose] noncomputable def Provider.packageTheorem (Context : Type) [DecidableEq Context]
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool))) :
    ProviderTheorem (Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept
      commit opens) Context most messages 1 drawing world start classes where
  problems := [package.extraction messages read world start classes]
  route := Route.added
    ⟨onceTranslated, fun budget => budget, fun budget player held =>
      Provider.ofPackage_game_within_translated package read Kept commit opens Context most
        messages drawing world start classes budget player held⟩
    (fun _ => 0) fun _ player _ => by
      rw [add_zero]
      exact (Provider.ofPackage_game_advantage_translated package read Kept commit opens Context
        most messages drawing world start classes player).le

end Theorem

end

end Demonstrandum
