module

public import Demonstrandum.Theory.Provider.Route
public import Demonstrandum.Theory.Line.Route
public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Commitment.Players

/-!
# The game of the provider of a commitment package

The provider of a commitment package (`Provider.ofPackage`) has no hole of its own. Every
label of it extracts and its opening phase hears one value, so its route and its transfer are
those of a provider all of whose labels extract, at it (`Provider.packageRoute`,
`Provider.packageTransfer`, in `Demonstrandum.Theory.Provider.Extracting`). What is the
package's own is here: its theorem (`Provider.packageTheorem`) carries its game at one opening
to the package's game of extraction.

Its game at one opening is the package's game of extraction, with the player's own table for
the cells of the openings (`Provider.ofPackage_game_advantage_translated`): its tables are
broken exactly where the package's extraction is (`Provider.broken_iff_of_extracts`). The
context of its game is the claim and the values heard before the opening. The worlds of the
package, with what the hash logged and noted forgotten, are the worlds of the provider
(`CommitmentPackage.logged_run_forget`, `CommitmentPackage.committedWorld_forget`).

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
    List ((label : Label) × Nat × Position label) → Plain)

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
    List ((label : Label) × Nat × Position label) → Plain)

omit [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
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
answers a position of the name of a commitment otherwise than the payload extracted from its
log. -/
theorem Provider.broken_iff_of_extracts
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (handles : Handles Label Com) (seen : Seen prim Label Com)
    (accepted : List (AnswerTable Label (Name Label) Position Reply)) :
    P.Broken handles seen accepted ↔
      ∃ answers ∈ accepted, ∃ name entry, handles[name]? = some entry ∧ ∃ position reply,
        answers entry.1 name position = some reply ∧
          reply ≠ P.read entry.1 (extract entry.1 entry.2 (seen.logOf entry)) position := by
  constructor
  · rintro (⟨answers, member, name, entry, found, _, holding, position, reply, answered,
      wrong⟩ | ⟨name, entry, _, binds, _⟩)
    · rw [extracts, Holding.extracts.injEq] at holding
      subst holding
      exact ⟨answers, member, name, entry, found, position, reply, answered, wrong⟩
    · rw [extracts] at binds
      exact absurd binds nofun
  · rintro ⟨answers, member, name, entry, found, position, reply, answered, wrong⟩
    exact Or.inl ⟨answers, member, name, entry, found, _, extracts entry.1, position, reply,
      answered, wrong⟩

omit [DecidableEq Plain] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- No table breaks a provider where none is accepted. -/
theorem Provider.not_broken_nil
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (handles : Handles Label Com) (seen : Seen prim Label Com) :
    ¬ P.Broken handles seen [] := by
  rintro (⟨_, member, _⟩ | ⟨_, _, _, _, ⟨_, member, _⟩, _⟩) <;>
    exact absurd member List.not_mem_nil

omit [DecidableEq Plain] [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- A table at commitments read at names through the handles has a name of a handle where some
property holds of the answers at it exactly where the property holds of the table's answers at
a handle's commitment. -/
theorem AnswerTable.exists_named_iff (handles : Handles Label Com)
    (table : AnswerTable Label Com Position Reply)
    (holds : (entry : (label : Label) × Com label) →
      (Position entry.1 → Option (Reply entry.1)) → Prop) :
    (∃ name entry, handles[name]? = some entry ∧
        holds entry fun position => AnswerTable.named handles table entry.1 name position) ↔
      ∃ entry ∈ handles, holds entry fun position => table entry.1 entry.2 position := by
  constructor
  · rintro ⟨name, entry, found, holding⟩
    refine ⟨entry, List.mem_of_getElem? found, ?_⟩
    have same : (fun position => AnswerTable.named handles table entry.1 name position) =
        fun position => table entry.1 entry.2 position :=
      funext fun position => AnswerTable.named_of_getElem? handles table found position
    rwa [same] at holding
  · rintro ⟨entry, member, holding⟩
    obtain ⟨name, found⟩ := List.mem_iff_getElem?.mp member
    refine ⟨name, entry, found, ?_⟩
    have same : (fun position => AnswerTable.named handles table entry.1 name position) =
        fun position => table entry.1 entry.2 position :=
      funext fun position => AnswerTable.named_of_getElem? handles table found position
    rwa [same]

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
      · simp only [StateT.run_map, Functor.map_map, OptionT.run_map, simulateQ_map]
        refine congrArg (· <$> (simulateQ (CommitmentPackage.logged world)
          (package.check handles opening).run).run trace) (funext fun found => ?_)
        rcases found with ⟨_ | answers, state⟩
        · simp [Provider.not_broken_nil]
        · have key := AnswerTable.exists_named_iff handles answers fun entry answersAt =>
            ∃ position reply, answersAt position = some reply ∧ ¬ reply = read entry.1
              (package.extract entry.1 entry.2 ((trace.2.2.note trace.2.1 handles).logOf entry))
              position
          simp only at key
          simp only [Option.map_some, decide_eq_decide]
          rw [Provider.broken_iff_of_extracts _ package.extract (fun _ => rfl)]
          simp only [List.filterMap_cons, id_eq, List.filterMap_nil, List.mem_singleton,
            exists_eq_left, ne_eq, Option.some.injEq, exists_eq_left']
          exact key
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
    List ((label : Label) × Nat × Position label) → Plain)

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

end Cells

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
    List ((label : Label) × Nat × Position label) → Plain)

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
