module

public import Demonstrandum.Theory.Provider.Extracting.Players
public import Demonstrandum.Theory.Provider.Split.Held

/-!
# The half at the provider's game of the transfer of a provider all of whose labels extract

After one play of the given player in the world of a package's committed game, the check's
table breaks the provider at the commitments of the transcript no more often than the built
player of the provider's game wins at one opening (`Provider.extracting_broken_le`).

The noted play is the play in the world that walks, before each cell, the interaction along
the cell's values (`aheadSplit`), since drawing a cell ahead changes nothing that the play gives
or that a later reading of the table gives (`aheadWorld_read`). That play, its state read as the
built player's (`builtState`), is the built player's play in the world of the provider's game
(`extracting_step`): the built player declares the commitments of each cell as the noted play
takes note of them and keeps the noted table as its own, and the cells of the provider's game
that it has asked are the cells of the opening phase that the noted table holds
(`openedCells`), since every key of the table has its walk (`WalksHeld`) and a key that a walk
draws reaches no cell of the opening phase. After the play, the two tables hold one seed at
the cell of each nonempty list of values heard after the interaction (`heldAlike_openedCells`),
so the replay of the opening phase over either gives one opening in distribution
(`Provider.broken_le_opened`).

This half needs the opening phase to hear before it draws a coin (`Hearing.HearsFirst`): the
coins of one block share the seed of one cell, so a coin drawn at the start of the opening
phase would share the seed of the last coins of the interaction, which the noted table holds
and the provider's game draws afresh.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Route

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

section Coupling

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)] in
/-- Values that are all plain are the plain values that they read. -/
theorem map_plain_of_mapM_plainOnly :
    ∀ (heard : List (Heard Plain Label Com)) (plains : List Plain),
      heard.mapM plainOnly = some plains → plains.map Heard.plain = heard
  | [], plains, read => by simp at read; simp [← read]
  | .oracle _ _ :: _, _, read => by simp [List.mapM_cons, plainOnly] at read
  | .plain value :: rest, plains, read => by
    rcases restRead : rest.mapM plainOnly with _ | values
    · simp [List.mapM_cons, plainOnly, restRead] at read
    · simp only [List.mapM_cons, plainOnly, restRead] at read
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at read
      subst read
      simp [map_plain_of_mapM_plainOnly rest values restRead]

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)] in
/-- Plain values read as themselves. -/
theorem mapM_plainOnly_map (plains : List Plain) :
    (plains.map (Heard.plain : Plain → Heard Plain Label Com)).mapM plainOnly = some plains := by
  induction plains with
  | nil => rfl
  | cons value rest same => simp [List.mapM_cons, plainOnly, same]

/-- The key of the committed game that a cell of the provider's game at one opening stands
for: the claim, and the values up to the end of the interaction followed by the plain values. -/
def openedKey (cell : ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) ×
    List Plain) : Claim × List (Heard Plain Label Com) :=
  (cell.1.1.1, cell.1.1.2 ++ cell.2.map Heard.plain)

/-- The walk of the interaction along the values of a key over the seeds that a table holds;
none where it asks a cell that the table does not hold. -/
def heldSplit (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin)
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (key : Claim × List (Heard Plain Label Com)) :
    Option (Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com))) :=
  splitAtEnd drawing.draw (fun before => table (key.1, before)) ((names.over Com).hearing key.1)
    [] key.2

/-- The cells of the provider's game that the built player has asked, read from a table of the
committed game: a cell holds the seed of the key it stands for, where the walk along that key
over the table reaches the cell. -/
def openedCells
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin)
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) :
    (Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
      drawing.Seed).QueryCache :=
  QueryCache.ofFn fun (cell : ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) ×
      List Plain) =>
    match (heldSplit names drawing table (openedKey cell)).bind (openingCell (openedKey cell).1)
    with
    | some reached => if reached = cell then table (openedKey cell) else none
    | none => none

/-- Every key that a table holds has its walk over the table. -/
def WalksHeld (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin)
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) : Prop :=
  ∀ key, table key ≠ none → heldSplit names drawing table key ≠ none

variable (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
  (drawing : Drawing CoinType Coin)

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)] in
/-- A walk over a table is the walk over a larger one. -/
theorem heldSplit_mono
    {table larger : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (grown : table ≤ larger) {key : Claim × List (Heard Plain Label Com)}
    {found : Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com))}
    (held : heldSplit names drawing table key = some found) :
    heldSplit names drawing larger key = some found :=
  splitAtEnd_held_mono drawing.draw _ _ (fun _ _ cell => grown cell) key.2 _ [] found held

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)] in
/-- A key whose walk reaches a cell of the opening phase is the key that the cell stands
for. -/
theorem openedKey_of_heldSplit
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    {key : Claim × List (Heard Plain Label Com)}
    {found : Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com))}
    {cell : ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain}
    (held : heldSplit names drawing table key = some found)
    (opens : openingCell key.1 found = some cell) : openedKey cell = key := by
  rcases found with _ | ⟨transcript, before, _ | ⟨value, rest⟩⟩
  · simp [openingCell] at opens
  · simp [openingCell] at opens
  · simp only [openingCell, Option.map_eq_some_iff] at opens
    obtain ⟨plains, read, rfl⟩ := opens
    obtain ⟨consumed, ending, split, -⟩ :=
      splitAtEnd_held_extend drawing.draw _ key.2 _ [] _ held
    simp only [List.nil_append] at ending split
    simp only [openedKey, map_plain_of_mapM_plainOnly _ _ read]
    rw [ending, ← split]

/-- A cell of the opening phase that the walk along its key reaches holds the seed of the key. -/
theorem openedCells_of_route
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    {cell : ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain}
    (routed : (heldSplit names drawing table (openedKey cell)).bind
      (openingCell (openedKey cell).1) = some cell) :
    openedCells names drawing table cell = table (openedKey cell) := by
  simp only [openedCells, QueryCache.ofFn_apply, routed, ↓reduceIte]

/-- A cell of the opening phase that the walk along its key does not reach holds nothing. -/
theorem openedCells_of_not_route
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    {cell : ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain}
    (apart : (heldSplit names drawing table (openedKey cell)).bind
      (openingCell (openedKey cell).1) ≠ some cell) :
    openedCells names drawing table cell = none := by
  simp only [openedCells, QueryCache.ofFn_apply]
  split
  · next reached routed =>
    split
    · next same => exact absurd (routed.trans (congrArg some same)) apart
    · rfl
  · rfl

/-- A cell of the opening phase whose key the table does not hold holds nothing. -/
theorem openedCells_of_absent
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    {cell : ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain}
    (absent : table (openedKey cell) = none) :
    openedCells names drawing table cell = none := by
  simp only [openedCells, QueryCache.ofFn_apply]
  split
  · split
    · exact absent
    · rfl
  · rfl

/-- The cells of the opening phase read from a table are those read from a larger one whose
new keys reach no cell of the opening phase. -/
theorem openedCells_of_grown
    {table larger : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (grown : table ≤ larger) (walks : WalksHeld names drawing table)
    (fresh : ∀ key, table key = none → larger key ≠ none →
      ∃ found, heldSplit names drawing larger key = some found ∧ openingCell key.1 found = none) :
    openedCells names drawing larger = openedCells names drawing table := by
  refine QueryCache.ext fun cell => ?_
  rcases held : table (openedKey cell) with _ | seed
  · rw [openedCells_of_absent names drawing held]
    rcases present : larger (openedKey cell) with _ | other
    · exact openedCells_of_absent names drawing present
    · obtain ⟨found, split, unrouted⟩ := fresh _ held (by simp [present])
      exact openedCells_of_not_route names drawing (by simp [split, unrouted])
  · obtain ⟨found, split⟩ :=
      Option.ne_none_iff_exists'.mp (walks (openedKey cell) (by simp [held]))
    have splitLarger := heldSplit_mono names drawing grown split
    by_cases routed : openingCell (openedKey cell).1 found = some cell
    · rw [openedCells_of_route names drawing (by simp [splitLarger, routed]),
        openedCells_of_route names drawing (by simp [split, routed]), held, grown held]
    · rw [openedCells_of_not_route names drawing (by simp [splitLarger, routed]),
        openedCells_of_not_route names drawing (by simp [split, routed])]

set_option synthInstance.maxSize 512 in
/-- A key whose walk reaches a cell of the opening phase, drawn into a table that did not hold
it, draws that cell into the cells of the opening phase. -/
theorem openedCells_cacheQuery
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (walks : WalksHeld names drawing table) {key : Claim × List (Heard Plain Label Com)}
    (absent : table key = none)
    {found : Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com))}
    (split : heldSplit names drawing table key = some found)
    {cell : ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain}
    (opens : openingCell key.1 found = some cell) (seed : drawing.Seed) :
    openedCells names drawing (table.cacheQuery key seed) =
      (openedCells names drawing table).cacheQuery cell seed := by
  have grown : table ≤ table.cacheQuery key seed := fun other value held => by
    rw [QueryCache.cacheQuery_of_ne _ _ (fun same : other = key => by rw [same] at held; simp_all)]
    exact held
  have keyed := openedKey_of_heldSplit names drawing split opens
  have splitGrown := heldSplit_mono names drawing grown split
  refine QueryCache.ext fun other => ?_
  by_cases same : other = cell
  · subst same
    rw [QueryCache.cacheQuery_self, openedCells_of_route names drawing
      (by simp [keyed, splitGrown, opens]), keyed, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ same]
    by_cases sameKey : openedKey other = key
    · rw [openedCells_of_not_route names drawing
          (by simp [sameKey, splitGrown, opens, Ne.symm same]),
        openedCells_of_absent names drawing (by rw [sameKey, absent])]
    · rcases held : table (openedKey other) with _ | value
      · rw [openedCells_of_absent names drawing held]
        exact openedCells_of_absent names drawing (by
          rw [QueryCache.cacheQuery_of_ne _ _ sameKey, held])
      · obtain ⟨reached, splitOther⟩ :=
          Option.ne_none_iff_exists'.mp (walks (openedKey other) (by simp [held]))
        have splitOtherGrown := heldSplit_mono names drawing grown splitOther
        by_cases routed : openingCell (openedKey other).1 reached = some other
        · rw [openedCells_of_route names drawing (by simp [splitOtherGrown, routed]),
            openedCells_of_route names drawing (by simp [splitOther, routed]),
            QueryCache.cacheQuery_of_ne _ _ sameKey]
        · rw [openedCells_of_not_route names drawing (by simp [splitOtherGrown, routed]),
            openedCells_of_not_route names drawing (by simp [splitOther, routed])]

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)] in
/-- A larger table whose new keys have their walks keeps every key's walk. -/
theorem walksHeld_of_grown
    {table larger : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (grown : table ≤ larger) (walks : WalksHeld names drawing table)
    (fresh : ∀ key, table key = none → larger key ≠ none →
      heldSplit names drawing larger key ≠ none) :
    WalksHeld names drawing larger := by
  intro key present
  rcases held : table key with _ | seed
  · exact fresh key held present
  · obtain ⟨found, split⟩ := Option.ne_none_iff_exists'.mp (walks key (by simp [held]))
    simp [heldSplit_mono names drawing grown split]

/-- What the walk of the built player leaves: a larger table over which the walk along the key
is what it gave, and whose new keys have walks that reach no cell of the opening phase. -/
theorem ownSplit_member {key : Claim × List (Heard Plain Label Com)}
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    {walked : Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com)) × (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (member : walked ∈ support ((ownSplit names drawing key.1 key.2).run table)) :
    table ≤ walked.2 ∧ heldSplit names drawing walked.2 key = some walked.1 ∧
      ∀ other, table other = none → walked.2 other ≠ none →
        ∃ found, heldSplit names drawing walked.2 other = some found ∧
          openingCell other.1 found = none := by
  obtain ⟨grown, split, fresh⟩ := splitAtEnd_member drawing.draw key.1 key.2 _ [] table walked
    member
  refine ⟨grown, split, fun other absent present => ?_⟩
  obtain ⟨claimed, consumed, keyed, found, walk, ends⟩ := fresh other absent present
  refine ⟨found, ?_, ?_⟩
  · obtain ⟨first, second⟩ := other
    dsimp only at claimed keyed
    subst claimed
    simp only [List.nil_append] at keyed
    subst keyed
    exact walk
  · rcases found with _ | ⟨transcript, before, _ | _⟩
    · rfl
    · rfl
    · simp at ends

/-- The walk of the interaction along the values of a key, asking the cells of the committed
game: what the built player of the provider's game walks before it answers a cell. -/
def aheadSplit (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (key : Claim × List (Heard Plain Label Com)) :
    OracleComp (Cells Claim (Heard Plain Label Com) drawing.Seed) Unit :=
  (fun _ => ()) <$> splitAtEnd drawing.draw (fun before =>
      (liftM ((Cells Claim (Heard Plain Label Com) drawing.Seed).query (key.1, before)) :
        OracleComp (Cells Claim (Heard Plain Label Com) drawing.Seed) drawing.Seed))
    ((names.over Com).hearing key.1) [] key.2

/-- The walk asking the cells of the committed game, over the random oracle, is the walk of
the built player. -/
theorem simulateQ_aheadSplit (key : Claim × List (Heard Plain Label Com)) :
    simulateQ (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (aheadSplit names drawing key) =
      (fun _ => ()) <$> ownSplit names drawing key.1 key.2 := by
  rw [aheadSplit, simulateQ_map, ownSplit, ← splitAtEnd_of_monad_map
    (fun {α : Type} (computation : OracleComp (Cells Claim (Heard Plain Label Com)
      drawing.Seed) α) =>
      simulateQ (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle computation)
    (fun value => simulateQ_pure _ value) (fun first rest => simulateQ_bind _ first rest)]
  simp

/-- A cell asked in the world of the committed game that walks ahead: the walk of the built
player, then the cell, with the note of the key. -/
theorem aheadWorld_cell (world : QueryImpl prim (StateT τ ProbComp)) (messages : Nat)
    (key : Claim × List (Heard Plain Label Com)) (trace : CommitmentPackage.Trace τ prim Label Com)
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) :
    (aheadWorld (drawsAnd (CommitmentPackage.logged world)) (CommitmentPackage.notes messages)
        (aheadSplit names drawing) (.inr key)).run (trace, table) =
      (ownSplit names drawing key.1 key.2).run table >>= fun walked =>
        ((Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle key).run walked.2 >>=
          fun drawn => pure (drawn.1, (CommitmentPackage.notes messages key trace, drawn.2)) := by
  simp [aheadWorld, StateT.run_bind, silentCells_run, simulateQ_aheadSplit, tableWorld]

set_option synthInstance.maxSize 512 in
/-- A cell asked of the built player of the provider's game, under the world of the provider's
game: the walk with the player's table, then the cell of the provider's game where the walk
reaches a cell of the opening phase, its seed kept in the player's table, and the player's
cell otherwise, with the declarations of the key noted. -/
theorem extractingHandler_cell (world : QueryImpl prim (StateT τ ProbComp)) (messages : Nat)
    (key : Claim × List (Heard Plain Label Com))
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (trace : CommitmentPackage.Trace τ prim Label Com)
    (opened : (Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
      drawing.Seed).QueryCache) :
    (underWorld (Provider.extractingHandler (prim := prim) names drawing messages)
        (tableWorld (CommitmentPackage.extractionWorld world) fun _ state => state)
        (.inr key)).run (table, (trace, opened)) =
      (ownSplit names drawing key.1 key.2).run table >>= fun walked =>
        match openingCell key.1 walked.1 with
        | some cell =>
          ((Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
              drawing.Seed).randomOracle cell).run opened >>= fun drawn =>
            pure (drawn.1, (walked.2.cacheQuery key drawn.1,
              (CommitmentPackage.notes messages key trace, drawn.2)))
        | none =>
          ((Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle key).run walked.2 >>=
            fun drawn => pure (drawn.1, (drawn.2, (CommitmentPackage.notes messages key trace,
              opened))) := by
  have passes : ∀ (asked : ℕ) (state : CommitmentPackage.Trace τ prim Label Com),
      (CommitmentPackage.extractionWorld (Label := Label) (Com := Com) world (.inl asked)).run
        state = (fun value => (value, state)) <$>
          (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))) := by
    intro asked state
    simp [CommitmentPackage.extractionWorld]
  rw [underWorld_run]
  simp only [Provider.extractingHandler, StateT.run_mk, extractingCell, simulateQ_bind,
    StateT.run_bind, declareAll, run_simulateQ_declares, pure_bind,
    run_simulateQ_drawsBeside _ _ passes, bind_map_left]
  simp only [map_bind]
  refine bind_congr fun walked => ?_
  rcases reached : openingCell key.1 walked.1 with _ | cell
  · simp [run_simulateQ_drawsBeside _ _ passes, CommitmentPackage.notes]
  · simp [tableWorld, CommitmentPackage.notes, StateT.run_bind]

/-- The state of the built player of the provider's game, under the world of the provider's
game, that a state of the world of the committed game stands for: the table as the player's
own, the trace, and the cells of the opening phase read from the table. -/
def builtState (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin)
    (state : CommitmentPackage.Trace τ prim Label Com ×
      (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) :
    (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ×
      (CommitmentPackage.Trace τ prim Label Com ×
        (Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
          drawing.Seed).QueryCache) :=
  (state.2, (state.1, openedCells names drawing state.2))

/-- Where the walk of the built player along a key and the cell of the key leave a table, the
new keys of that table have walks over it that reach no cell of the opening phase, unless the
key's own walk reaches one. -/
theorem drawn_fresh {key : Claim × List (Heard Plain Label Com)}
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    {walked : Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com)) × (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (member : walked ∈ support ((ownSplit names drawing key.1 key.2).run table))
    {drawn : drawing.Seed × (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (drawnMember : drawn ∈ support
      (((Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle key).run walked.2)) :
    table ≤ drawn.2 ∧ ∀ other, table other = none → drawn.2 other ≠ none →
      ∃ found, heldSplit names drawing drawn.2 other = some found ∧
        (openingCell other.1 found = none ∨ other = key ∧ found = walked.1) := by
  obtain ⟨grown, split, fresh⟩ := ownSplit_member names drawing member
  obtain ⟨grownDrawn, -, others⟩ := randomOracle_run_member drawnMember
  refine ⟨grown.trans grownDrawn, fun other absent present => ?_⟩
  by_cases same : other = key
  · subst same
    exact ⟨walked.1, heldSplit_mono names drawing grownDrawn split, Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨found, splitOther, unrouted⟩ := fresh other absent (by rwa [← others other same])
    exact ⟨found, heldSplit_mono names drawing grownDrawn splitOther, Or.inl unrouted⟩

set_option synthInstance.maxSize 512 in
/-- **A query of the world that walks ahead is a query of the built player.** From a state of
the world of the committed game that walks ahead whose table has the walk of every key that it
holds, a query, with its state taken to the built player's state, has the distribution of the
query of the built player of the provider's game under the world of the provider's game. -/
theorem extracting_step (world : QueryImpl prim (StateT τ ProbComp)) (messages : Nat)
    (asked : ((unifSpec + prim) + Cells Claim (Heard Plain Label Com) drawing.Seed).Domain)
    (state : CommitmentPackage.Trace τ prim Label Com ×
      (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (walks : WalksHeld names drawing state.2) :
    (Prod.map id (builtState names drawing) <$>
        (aheadWorld (drawsAnd (CommitmentPackage.logged world)) (CommitmentPackage.notes messages)
          (aheadSplit names drawing) asked).run state) =ᵈ
      (underWorld (Provider.extractingHandler (prim := prim) names drawing messages)
        (tableWorld (CommitmentPackage.extractionWorld world) fun _ state => state) asked).run
          (builtState names drawing state) := by
  obtain ⟨trace, table⟩ := state
  rcases asked with (asked | asked) | key
  · refine evalDistEq_of_eq ?_
    simp [aheadWorld, tableWorld, drawsAnd, underWorld, Provider.extractingHandler,
      CommitmentPackage.extractionWorld, builtState, map_eq_bind_pure_comp]
  · refine evalDistEq_of_eq ?_
    simp [aheadWorld, tableWorld, drawsAnd, underWorld, Provider.extractingHandler,
      CommitmentPackage.extractionWorld, builtState, map_eq_bind_pure_comp]
  · dsimp only at walks
    rw [aheadWorld_cell, builtState, extractingHandler_cell]
    simp only [map_bind, map_pure, Prod.map_apply, id_eq]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun walked member => ?_
    obtain ⟨grown, split, fresh⟩ := ownSplit_member names drawing member
    have walksWalked : WalksHeld names drawing walked.2 :=
      walksHeld_of_grown names drawing grown walks fun other absent present => by
        obtain ⟨found, splitOther, -⟩ := fresh other absent present
        simp [splitOther]
    have openedWalked : openedCells names drawing walked.2 = openedCells names drawing table :=
      openedCells_of_grown names drawing grown walks fresh
    rcases reached : openingCell key.1 walked.1 with _ | cell
    · refine evalDistEq_of_eq (bind_congr_of_forall_mem_support _ fun drawn drawnMember => ?_)
      obtain ⟨grownAll, freshAll⟩ := drawn_fresh names drawing member drawnMember
      have opened : openedCells names drawing drawn.2 = openedCells names drawing table :=
        openedCells_of_grown names drawing grownAll walks fun other absent present => by
          obtain ⟨found, splitOther, unrouted | ⟨rfl, rfl⟩⟩ := freshAll other absent present
          · exact ⟨found, splitOther, unrouted⟩
          · exact ⟨walked.1, splitOther, reached⟩
      simp [builtState, opened]
    · have keyed := openedKey_of_heldSplit names drawing split reached
      dsimp only
      rcases heldKey : walked.2 key with _ | seed
      · have tableKey : table key = none := by
          rcases tableHeld : table key with _ | value
          · rfl
          · simp [grown tableHeld] at heldKey
        have openedAbsent : openedCells names drawing table cell = none :=
          openedCells_of_absent names drawing (by rw [keyed]; exact tableKey)
        rw [randomOracle_run_fresh openedAbsent, randomOracle_run_fresh heldKey]
        refine evalDistEq_of_eq ?_
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun seed => ?_
        rw [builtState, openedCells_cacheQuery names drawing walksWalked heldKey split reached seed,
          openedWalked]
      · have tableKey : table key = some seed := by
          rcases tableHeld : table key with _ | value
          · obtain ⟨found, splitKey, unrouted⟩ := fresh key tableHeld (by simp [heldKey])
            rw [split, Option.some.injEq] at splitKey
            rw [← splitKey, reached] at unrouted
            exact absurd unrouted (by simp)
          · rw [grown tableHeld] at heldKey
            exact heldKey
        obtain ⟨found, splitTable⟩ := Option.ne_none_iff_exists'.mp (walks key (by simp [tableKey]))
        have same : found = walked.1 := by
          have := heldSplit_mono names drawing grown splitTable
          rw [split, Option.some.injEq] at this
          exact this.symm
        have openedHeld : openedCells names drawing table cell = some seed := by
          rw [openedCells_of_route names drawing (by simp [keyed, splitTable, same, reached]),
            keyed, tableKey]
        rw [randomOracle_run_held openedHeld, randomOracle_run_held heldKey]
        refine evalDistEq_of_eq ?_
        have kept : walked.2.cacheQuery key seed = walked.2 := by
          refine QueryCache.ext fun other => ?_
          by_cases sameKey : other = key
          · subst sameKey
            rw [QueryCache.cacheQuery_self, heldKey]
          · rw [QueryCache.cacheQuery_of_ne _ _ sameKey]
        simp [builtState, kept, openedWalked]

/-- A query of the world that walks ahead keeps a table that has the walk of every key that it
holds. -/
theorem extracting_keeps (world : QueryImpl prim (StateT τ ProbComp)) (messages : Nat)
    (asked : ((unifSpec + prim) + Cells Claim (Heard Plain Label Com) drawing.Seed).Domain)
    (state : CommitmentPackage.Trace τ prim Label Com ×
      (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (walks : WalksHeld names drawing state.2) :
    ∀ result ∈ support ((aheadWorld (drawsAnd (CommitmentPackage.logged world))
      (CommitmentPackage.notes messages) (aheadSplit names drawing) asked).run state),
      WalksHeld names drawing result.2.2 := by
  obtain ⟨trace, table⟩ := state
  intro result member
  rcases asked with (asked | asked) | key
  · simp only [aheadWorld, tableWorld, drawsAnd, StateT.run_mk, support_bind,
      Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    exact walks
  · simp only [aheadWorld, tableWorld, drawsAnd, StateT.run_mk, support_bind,
      Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    exact walks
  · rw [aheadWorld_cell] at member
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at member
    obtain ⟨walked, walkedMember, drawn, drawnMember, rfl⟩ := member
    obtain ⟨grownAll, freshAll⟩ := drawn_fresh names drawing walkedMember drawnMember
    exact walksHeld_of_grown names drawing grownAll walks fun other absent present => by
      obtain ⟨found, splitOther, -⟩ := freshAll other absent present
      simp [splitOther]

omit [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)] in
/-- A process hears plain values alike as the process that reads them. -/
theorem Hearing.along_reading_plain {Transcript : Type} :
    (hearing : Hearing Plain CoinType Coin Transcript) →
      Hearing.Along (Heard.plain : Plain → Heard Plain Label Com) id hearing
        (hearing.reading plainOnly)
  | .done transcript => .done transcript
  | .reject => .reject
  | .hear next => by
    simp only [Hearing.reading]
    exact .hear fun value => Hearing.along_reading_plain (next value)
  | .coin type next => .coin type fun value => Hearing.along_reading_plain (next value)

set_option synthInstance.maxSize 512 in
/-- The cells of the opening phase read from a table, and the table that a walk of the
interaction along heard values leaves, at the end that the walk reaches: they hold one seed
at a cell of the provider's game at one opening, for nonempty plain values, and at the key of
the values up to the end followed by those plain values. -/
theorem heldAlike_openedCells {claim : Claim} {heard : List (Heard Plain Label Com)}
    {table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (walks : WalksHeld names drawing table)
    {walked : Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com)) × (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache}
    (member : walked ∈ support ((ownSplit names drawing claim heard).run table))
    {transcript : View × Handles Label Com} {before rest : List (Heard Plain Label Com)}
    (ended : walked.1 = some (transcript, before, rest)) :
    HeldAlike (fun plains : List Plain => (claim, before ++ plains.map Heard.plain))
      (fun plains : List Plain => (((claim, before), transcript.2, 1), plains)) walked.2
      (openedCells names drawing table) := by
  obtain ⟨grown, split, fresh⟩ := ownSplit_member names drawing (key := (claim, heard)) member
  rw [ended] at split
  obtain ⟨consumed, ending, -, extended⟩ :=
    splitAtEnd_held_extend drawing.draw _ heard _ [] _ split
  simp only [List.nil_append] at ending
  unfold HeldAlike
  intro plains nonempty
  have splitThere : heldSplit names drawing walked.2 (claim, before ++ plains.map Heard.plain) =
      some (some (transcript, before, plains.map Heard.plain)) := by
    have := extended (plains.map Heard.plain)
    rw [← ending] at this
    exact this
  have opens : openingCell claim (some (transcript, before, plains.map Heard.plain)) =
      some (((claim, before), transcript.2, 1), plains) := by
    obtain ⟨first, others, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [List.map_cons, openingCell]
    rw [← List.map_cons, mapM_plainOnly_map]
    rfl
  have keyed : openedKey (((claim, before), transcript.2, 1), plains) =
      (claim, before ++ plains.map Heard.plain) := rfl
  dsimp only
  rcases held : table (claim, before ++ plains.map Heard.plain) with _ | seed
  · rw [openedCells_of_absent names drawing (by rw [keyed]; exact held)]
    rcases present : walked.2 (claim, before ++ plains.map Heard.plain) with _ | seed
    · rfl
    · obtain ⟨found, splitFound, unrouted⟩ := fresh _ held (by simp [present])
      rw [splitThere, Option.some.injEq] at splitFound
      rw [← splitFound] at unrouted
      simp [opens] at unrouted
  · obtain ⟨found, splitTable⟩ :=
      Option.ne_none_iff_exists'.mp
        (walks (claim, before ++ plains.map Heard.plain) (by simp [held]))
    have same := heldSplit_mono names drawing grown splitTable
    rw [splitThere, Option.some.injEq] at same
    rw [openedCells_of_route names drawing (by rw [keyed, splitTable, ← same]; simpa using opens),
      keyed, held, grown held]

set_option synthInstance.maxSize 512 in
omit [∀ label, DecidableEq (Payload label)] in
open Classical in
/-- **The check's table at one play, by the built player's walk.** At a table that has the walk
of every key that it holds, the replay of heard values reaches a transcript of the interaction
and an opening after it at which the table of the check breaks the provider, no more often than
the built player's walk along the values gives one opening, of plain values, whose replay over
the cells of the opening phase read from the table reaches an opening at which it breaks the
provider. The opening phase hears before it draws a coin, so that it asks no cell at the end of
the interaction. -/
theorem Provider.broken_le_opened
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload) (most : Label → Nat)
    (messages : Nat) (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (world : QueryImpl prim (StateT τ ProbComp)) (claim : Claim)
    (heard : List (Heard Plain Label Com)) (trace : CommitmentPackage.Trace τ prim Label Com)
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (walks : WalksHeld names drawing table) :
    Pr{let outcome ← (P.replayOpened most names drawing claim heard).run' table >>= fun opened =>
        opened.elim (pure false) fun found =>
          P.brokenVerdict messages world trace found.1.2 found.2}[outcome = true] ≤
      Pr{let outcome ← (ownSplit names drawing claim (heard.take messages)).run' table >>=
        fun found => if (openingOutput claim found).1.2.2 = 1 then
          (replay drawing.draw (fun before =>
              (Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
                drawing.Seed).randomOracle ((openingOutput claim found).1, before))
            (P.opening (openingOutput claim found).1.2.1 most) []
            (openingOutput claim found).2.1).run' (openedCells names drawing table) >>=
          fun replayed => replayed.elim (pure false) fun opened =>
            P.brokenVerdict messages world trace (openingOutput claim found).1.2.1 opened.2
        else pure false}[outcome = true] := by
  rcases Nat.lt_or_ge messages heard.length with long | short
  · refine le_trans (le_of_eq ?_) zero_le
    have nothing := splitAtEnd_bind_eq_none_of_heardAtMost
      (m := StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ProbComp)
      drawing.draw (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (claim, before)) (P.afterInteraction most) heard ((names.over Com).hearing claim) []
      messages (atMost claim) long
    simp only [Provider.replayOpened]
    rw [nothing]
    simp
  rw [List.take_of_length_le short]
  have unfolded : (P.replayOpened most names drawing claim heard).run' table =
      (ownSplit names drawing claim heard).run table >>= fun split =>
        (replayAfterSplit drawing.draw (fun before =>
          (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
          (P.afterInteraction most) split.1).run' split.2 := by
    simp only [Provider.replayOpened, ownSplit, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [unfolded, StateT.run'_eq, bind_map_left, bind_assoc]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun split member => ?_
  rcases ended : split.1 with _ | ⟨transcript, before, rest⟩
  · simp [replayAfterSplit]
  simp only [replayAfterSplit, Provider.afterInteraction, replay_map, StateT.run'_eq,
    StateT.run_map, Functor.map_map, bind_map_left, openingOutput]
  rcases read : rest.mapM plainOnly with _ | plains
  · refine le_trans (le_of_eq ?_) zero_le
    rw [replay_reading_unread drawing.draw plainOnly _ rest _ before read]
    simp
  · have restPlain := map_plain_of_mapM_plainOnly rest plains read
    subst restPlain
    simp only [↓reduceIte]
    refine le_of_eq (EvalDistEq.prEvent_eq ?_ _)
    have shifted := replay_after_first drawing.draw (fun later =>
      (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, later)) before
      (plains.map Heard.plain) ((P.opening transcript.2 most).reading plainOnly) []
    rw [List.append_nil] at shifted
    have along := replay_along drawing.draw (fun later =>
      (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before ++ later))
      plains (Hearing.along_reading_plain (Label := Label) (Com := Com)
        (P.opening transcript.2 most)) []
    rw [List.map_nil] at along
    rw [shifted, along]
    have coupled := replay_heldAlike drawing.draw
      (fun plains : List Plain => (claim, before ++ plains.map Heard.plain))
      (fun plains : List Plain => (((claim, before), transcript.2, 1), plains))
      (fun first second same => List.map_injective_iff.mpr (fun _ _ equal => by cases equal; rfl)
        (List.append_cancel_left (Prod.ext_iff.mp same).2))
      (fun first second same => (Prod.ext_iff.mp same).2) plains (P.opening transcript.2 most) []
      split.2 (openedCells names drawing table)
      (heldAlike_openedCells names drawing walks member ended) (Or.inr (hearsFirst _))
    simp only [StateT.run'_eq] at coupled
    refine (evalDistEq_of_eq ?_).trans ((coupled.bind_left fun replayed =>
      replayed.elim (pure false) fun opened =>
        P.brokenVerdict messages world trace transcript.2 opened.2).trans (evalDistEq_of_eq ?_))
    · rw [StateT.run_map, bind_map_left, bind_map_left]
      refine bind_congr fun replayed => ?_
      rcases replayed with ⟨_ | found, _⟩ <;> rfl
    · rw [bind_map_left]

open Classical

set_option synthInstance.maxSize 512 in
/-- **The built player of the provider's game wins as often as the check's table of one noted
play breaks the provider.** After one play of the given player in the world of a package's
committed game, the probability that the replay of the heard values reaches a transcript of the
interaction, and an opening after it, at which the table of the check breaks the provider at
the commitments of the transcript, seen at the logs at which the play took note of them, is at
most the provider's game's advantage of the built player of the provider's game, at one
opening.

The noted play is the play in the world that walks, before each cell, the interaction along the
cell's values (`aheadWorld_read`): drawing cells of the random oracle ahead changes nothing
that the play gives or that a later reading of the table gives. That play is the built
player's play under the world of the provider's game (`extracting_step`): the built player
declares the commitments of each cell as the noted play takes note of them, at the same logs,
keeps the table of the noted play as its own, and the cells of the provider's game that it has
asked are those of the opening phase read from that table (`openedCells`), since every key that
the table holds has its walk (`WalksHeld`) and a key that a walk draws reaches no cell of the
opening phase. After the play, the replay of the opening phase over the noted table and over the
provider's game's cells hold one seed at each cell asked (`Provider.broken_le_opened`): the
opening phase hears before it draws a coin, so it asks no cell at the end of the interaction,
whose seed the interaction's last coins share. -/
theorem Provider.extracting_broken_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool)))
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
        (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
      fun played => (P.replayOpened most names drawing played.1.1 played.1.2.1).run'
        played.2.2 >>= fun opened => opened.elim (pure false) fun found =>
          P.brokenVerdict messages world played.2.1 found.1.2 found.2}[outcome = true] ≤
      (P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
        classes).advantage (Provider.extractingGame names drawing messages player) := by
  have walksEmpty : WalksHeld names drawing
      (∅ : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) :=
    fun _ present => absurd rfl present
  have openedEmpty : openedCells names drawing
      (∅ : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) = ∅ :=
    QueryCache.ext fun _ => openedCells_of_absent names drawing rfl
  -- The replay of the noted play, read over the random oracle.
  have simulated : ∀ (claim : Claim) (heard : List (Heard Plain Label Com)),
      simulateQ (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (splitAtEnd drawing.draw (fun before =>
            (liftM ((Cells Claim (Heard Plain Label Com) drawing.Seed).query (claim, before)) :
              OracleComp (Cells Claim (Heard Plain Label Com) drawing.Seed) drawing.Seed))
          ((names.over Com).hearing claim) [] heard >>=
        replayAfterSplit drawing.draw (fun before =>
            (liftM ((Cells Claim (Heard Plain Label Com) drawing.Seed).query (claim, before)) :
              OracleComp (Cells Claim (Heard Plain Label Com) drawing.Seed) drawing.Seed))
          (P.afterInteraction most)) = P.replayOpened most names drawing claim heard := by
    intro claim heard
    rw [simulateQ_bind, ← splitAtEnd_of_monad_map
      (fun {α : Type} (computation : OracleComp (Cells Claim (Heard Plain Label Com)
        drawing.Seed) α) =>
        simulateQ (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle computation)
      (fun value => simulateQ_pure _ value) (fun first rest => simulateQ_bind _ first rest)]
    simp only [simulateQ_spec_query, Provider.replayOpened]
    refine bind_congr fun split => ?_
    rcases split with _ | found
    · simp [replayAfterSplit]
    · simp [replayAfterSplit, simulateQ_replay]
  -- The noted play, read afterwards, is the play that walks ahead, read afterwards.
  have ahead := aheadWorld_read (drawsAnd (CommitmentPackage.logged world))
    (CommitmentPackage.notes messages) (aheadSplit names drawing) (player ())
    (fun out _ => splitAtEnd drawing.draw (fun before =>
        (liftM ((Cells Claim (Heard Plain Label Com) drawing.Seed).query (out.1, before)) :
          OracleComp (Cells Claim (Heard Plain Label Com) drawing.Seed) drawing.Seed))
        ((names.over Com).hearing out.1) [] out.2.1 >>=
      replayAfterSplit drawing.draw (fun before =>
        (liftM ((Cells Claim (Heard Plain Label Com) drawing.Seed).query (out.1, before)) :
          OracleComp (Cells Claim (Heard Plain Label Com) drawing.Seed) drawing.Seed))
        (P.afterInteraction most)) ((start, [], []), ∅)
  simp only [simulated] at ahead
  have readAhead := EvalDistEq.prEvent_eq (ahead.bind_left fun triple =>
    triple.2.2.elim (pure false) fun found =>
      P.brokenVerdict messages world triple.2.1 found.1.2 found.2) (· = true)
  simp only [bind_assoc, bind_map_left] at readAhead
  rw [← readAhead]
  -- The play that walks ahead is the built player's play, with its states taken over.
  have play := map_run_simulateQ_evalDistEq_of_inv
    (aheadWorld (drawsAnd (CommitmentPackage.logged world)) (CommitmentPackage.notes messages)
      (aheadSplit names drawing))
    (underWorld (Provider.extractingHandler (prim := prim) names drawing messages)
      (tableWorld (CommitmentPackage.extractionWorld world) fun _ state => state))
    (fun state => WalksHeld names drawing state.2) (builtState names drawing)
    (fun asked state held => extracting_keeps names drawing world messages asked state held)
    (fun asked state held => extracting_step names drawing world messages asked state held)
    (player ()) ((start, [], []), ∅) walksEmpty
  rw [builtState, openedEmpty] at play
  dsimp only at play
  rw [P.game_advantage_one (Claim × List (Heard Plain Label Com)) most messages drawing world
    start classes]
  have passes : ∀ (asked : ℕ) (state : CommitmentPackage.Trace τ prim Label Com),
      (CommitmentPackage.extractionWorld (Label := Label) (Com := Com) world (.inl asked)).run
        state = (fun value => (value, state)) <$>
          (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))) := by
    intro asked state
    simp [CommitmentPackage.extractionWorld]
  have gameRun : (simulateQ (tableWorld (CommitmentPackage.extractionWorld world)
        fun _ state => state) (Provider.extractingGame names drawing messages player ())).run
        ((start, [], []), ∅) =
      (simulateQ (underWorld (Provider.extractingHandler (prim := prim) names drawing messages)
          (tableWorld (CommitmentPackage.extractionWorld world) fun _ state => state))
          (player ())).run (∅, ((start, [], []), ∅)) >>= fun built =>
        (fun found => (openingOutput built.1.1 found, built.2.2)) <$>
          (ownSplit names drawing built.1.1 (built.1.2.1.take messages)).run' built.2.1 := by
    simp only [Provider.extractingGame, simulateQ_bind, StateT.run_bind, run_simulateQ_under,
      run_simulateQ_drawsBeside _ _ passes, simulateQ_pure, StateT.run_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rw [gameRun, bind_assoc, ← EvalDistEq.prEvent_eq (play.bind_left _) _, bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun played member => ?_
  have walks := simulateQ_run_preserves_inv_of_query _
    (fun state => WalksHeld names drawing state.2)
    (fun asked state held => extracting_keeps names drawing world messages asked state held)
    (player ()) ((start, [], []), ∅) walksEmpty played member
  rw [bind_map_left]
  exact P.broken_le_opened names drawing most messages atMost hearsFirst world played.1.1
    played.1.2.1 played.2.1 played.2.2 walks

end Coupling

end Route

end

end Demonstrandum
