module

public import Demonstrandum.Theory.Provider.Package
public import Demonstrandum.Theory.Provider.Referee

/-!
# The players built for the transfer of a provider all of whose labels extract

Both built players walk the interaction along the heard values to its end (`splitAtEnd`),
drawing the coins of each block from the seed of its cell. The player of the ideal game runs
the given player as the package's does, each commitment resolved to the payload extracted at
the log at which it was first seen (`resolvingPackage`), and gives the values up to the end of
the interaction; its walk asks the ideal cells along them, so it asks at most `messages + 1`
cells more than the given player (`extractingIdealCounts`). The player of the provider's game
declares the commitments of each cell as it is asked, answers a cell of the interaction from a
table of its own, and a cell of the opening phase, whose values after the end of the
interaction are plain, from the provider's game at the context, the commitments of the
transcript and one opening, with the seed kept in its own table (`Provider.extractingHandler`);
it gives what the opening phase heard. Its counts are the package's.

Draws beside the cells, in a world with a table that passes draws on, are the draws and keep
the state (`run_simulateQ_drawsBeside`), and declarations in the world of the provider's game
take note of the commitments and keep the table (`run_simulateQ_declares`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Players

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ type, SampleableType (Coin type)]

/-- The package that resolves the commitments of a provider all of whose labels extract: the
extraction, with no opening. Only its resolution of commitments to payloads is used. -/
def resolvingPackage (extract : (label : Label) → Com label → QueryLog prim → Payload label) :
    CommitmentPackage prim Plain Label Position Reply Com Payload Empty where
  opening := fun _ => none
  check := fun _ opening => opening.elim
  extract := extract

/-- The built player of the ideal game at a provider all of whose labels extract: the given
player run as the package's built player runs it, each commitment resolved to the payload
extracted at the log at which it was first seen; it gives the resolved values up to the end
of the interaction, which it walks with the cells of the ideal game. -/
def Provider.extractingIdeal
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Unit → OracleComp (unifSpec + Cells Claim (Heard Plain Label (Salted Com Payload))
      drawing.Seed) (Claim × List (Heard Plain Label (Salted Com Payload)) × (Unit × Unit)) :=
  fun input => do
    let (given, trace) ← (simulateQ ((resolvingPackage (Plain := Plain) (Position := Position)
      (Reply := Reply) extract).idealHandler messages world) (player input)).run (start, [], [])
    let seen := trace.2.2.note trace.2.1 (Heard.handles (given.2.1.take messages))
    let resolved := (resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
      extract).resolve messages seen 0 (given.2.1.take messages)
    let found ← splitAtEnd drawing.draw (fun before =>
      (liftM ((unifSpec + Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).query
        (.inr (given.1, before))) : OracleComp _ drawing.Seed))
      ((names.ideal Com read).hearing given.1) [] resolved
    pure (given.1, (found.map fun found => found.2.1).getD resolved, ((), ()))

/-- What the built player of the ideal game asks: the cells of the given player and at most
`messages + 1` cells more, along the values up to the end of the interaction. -/
def extractingIdealCounts (messages : Nat) (budget : Budget) : Budget := fun counted =>
  budget counted + if counted = cells then messages + 1 else 0

/-- The cell of the provider's game at one opening that a cell of the committed game is, where
the values after the end of the interaction are some and plain: the claim and the values up
to the end as the context, the commitments of the transcript, one opening, and the plain
values. -/
def openingCell (claim : Claim) :
    Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com)) →
      Option (((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain)
  | some (transcript, before, value :: rest) =>
    ((value :: rest).mapM plainOnly).map fun plains => (((claim, before), transcript.2, 1), plains)
  | _ => none

/-- What the built player of the provider's game gives: at the end of the interaction, the
context, the commitments of the transcript and the plain values after the end as one
opening; no opening where a value after the end is not plain or the interaction has no end. -/
def openingOutput (claim : Claim) :
    Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
      List (Heard Plain Label Com)) →
      ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain × Unit
  | some (transcript, before, rest) =>
    match rest.mapM plainOnly with
    | some plains => (((claim, before), transcript.2, 1), plains, ())
    | none => (((claim, before), transcript.2, 0), [], ())
  | none => (((claim, []), [], 0), [], ())

/-- Draws, beside other oracles and cells. -/
def drawsBeside {κ K Seed : Type} {others : OracleSpec.{0, 0} κ} {α : Type}
    (computation : ProbComp α) : OracleComp ((unifSpec + others) + Table K Seed) α :=
  liftComp (liftComp computation (unifSpec + others)) _

/-- The walk of the interaction along heard values to its end, with the seeds of a table of
the player's own. -/
def ownSplit (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (claim : Claim) (heard : List (Heard Plain Label Com)) :
    StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ProbComp
      (Option ((View × Handles Label Com) × List (Heard Plain Label Com) ×
        List (Heard Plain Label Com))) :=
  splitAtEnd drawing.draw
    (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
    ((names.over Com).hearing claim) [] heard

/-- The declarations of the commitments among the first `messages` heard values, in the
provider's game. -/
def declareAll {Context Seed : Type} (messages : Nat) (heard : List (Heard Plain Label Com)) :
    OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells (Context × Handles Label Com × Nat) Plain Seed) Unit :=
  (Heard.handles (heard.take messages)).forM fun entry =>
    liftM (((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells (Context × Handles Label Com × Nat) Plain Seed).query (.inl (.inr (.inr entry))))

/-- A cell asked of the built player of the provider's game: the commitments among the first
`messages` values of the key are declared, the interaction is walked with a table of the
player's own, and the cell is answered by the provider's game where it is a cell of the opening
phase (`openingCell`), its seed kept in the player's table, and from the table otherwise. -/
def extractingCell
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (key : Claim × List (Heard Plain Label Com))
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) :
    OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain drawing.Seed)
      (drawing.Seed × (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) := do
  declareAll messages key.2
  let walked ← drawsBeside ((ownSplit names drawing key.1 key.2).run table)
  match openingCell key.1 walked.1 with
  | some cell => do
    let seed ← liftM (((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
        drawing.Seed).query (.inr cell))
    pure (seed, walked.2.cacheQuery key seed)
  | none =>
    drawsBeside (((Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle key).run
      walked.2)

/-- The handler of the built player of the provider's game: a draw and the primitive are
passed on; at a cell, the commitments among the first `messages` values are declared, the
interaction is walked with a table of the player's own, and the cell is answered by the
provider's game where it is a cell of the opening phase (`openingCell`), its seed kept in the
player's table, and from the table otherwise. -/
def Provider.extractingHandler
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat) :
    QueryImpl ((unifSpec + prim) + Cells Claim (Heard Plain Label Com) drawing.Seed)
      (StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache
        (OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
          Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
            drawing.Seed))) :=
  ⟨fun
    | .inl (.inl asked) => liftM (((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
        Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
          drawing.Seed).query (.inl (.inl asked)))
    | .inl (.inr asked) => liftM (((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
        Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain
          drawing.Seed).query (.inl (.inr (.inl asked))))
    | .inr key => StateT.mk (extractingCell names drawing messages key)⟩

/-- The built player of the provider's game at one opening: the given player under the
handler, and then what the opening phase heard after the end of the interaction among the
first `messages` values (`openingOutput`). -/
def Provider.extractingGame
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Unit → OracleComp ((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
      Cells ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) Plain drawing.Seed)
      (((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain × Unit) :=
  fun input => do
    let (given, table) ←
      (simulateQ (Provider.extractingHandler names drawing messages) (player input)).run ∅
    let found ← drawsBeside ((ownSplit names drawing given.1 (given.2.1.take messages)).run' table)
    pure (openingOutput given.1 found)

end Players

section Counts

/-- Draws beside other oracles and cells ask no class that counts no draw. -/
theorem isQueryBoundP_drawsBeside {κ K Seed : Type} {others : OracleSpec.{0, 0} κ} {α : Type}
    (counted : (ℕ ⊕ κ) ⊕ K → Bool) (free : ∀ n, counted (.inl (.inl n)) = false)
    (computation : ProbComp α) :
    (drawsBeside (K := K) (Seed := Seed) (others := others) computation).IsQueryBoundP
      (fun index => counted index = true) 0 :=
  IsQueryBoundP.liftComp_cells (counted := fun index => counted (.inl index)) counted
    (fun _ => rfl) (isQueryBoundP_liftComp_left _ (by simp [free]) computation)

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Claim Seed : Type}

/-- A walk to the end of a hearing process with the cells of a game asks at most one cell for
each value and one more. -/
theorem isQueryBoundP_splitAtEnd_cells (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (claim : Claim) :
    ∀ (hearing : Hearing Message CoinType Coin Transcript) (before rest : List Message),
      (splitAtEnd draw (fun before =>
          (liftM ((unifSpec + Cells Claim Message Seed).query (.inr (claim, before))) :
            OracleComp (unifSpec + Cells Claim Message Seed) Seed)) hearing before
          rest).IsQueryBoundP
        (fun index : ℕ ⊕ (Claim × List Message) => index.isRight = true) (rest.length + 1) := by
  have settled : ∀ (hearing : Hearing Message CoinType Coin Transcript) (before : List Message),
      (settle draw (fun before =>
          (liftM ((unifSpec + Cells Claim Message Seed).query (.inr (claim, before))) :
            OracleComp (unifSpec + Cells Claim Message Seed) Seed)) hearing before).IsQueryBoundP
        (fun index : ℕ ⊕ (Claim × List Message) => index.isRight = true) 1 := by
    intro hearing before
    cases hearing <;> simp [settle]
  intro hearing before rest
  induction rest generalizing hearing before with
  | nil =>
    refine isQueryBoundP_bind_le (settled hearing before) (m := 0) (fun found _ => ?_) (by simp)
    rcases found with _ | ⟨path, _ | _ | next | _⟩ <;> simp
  | cons message rest same =>
    refine isQueryBoundP_bind_le (settled hearing before) (m := rest.length + 1)
      (fun found _ => ?_) (by simp; omega)
    rcases found with _ | ⟨path, _ | _ | next | _⟩
    · simp
    · simp
    · simp
    · exact same (next message) (before ++ [message])
    · simp

end Counts

section Within

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ type, SampleableType (Coin type)]

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)] in
/-- The declarations of the commitments among the first `messages` values ask a class at most
`messages` times. -/
theorem isQueryBoundP_declareAll {Context Seed : Type} (messages : Nat)
    (heard : List (Heard Plain Label Com))
    (counted : (ℕ ⊕ (ι ⊕ (label : Label) × Com label)) ⊕ (Context × Handles Label Com × Nat) ×
      List Plain → Bool) :
    (declareAll (prim := prim) (Seed := Seed) messages heard).IsQueryBoundP
      (fun index => counted index = true) messages := by
  unfold declareAll
  refine (isQueryBoundP_forM _ _ 1 (fun entry => ?_) _).mono ?_
  · by_cases hit : counted (.inl (.inr (.inr entry))) <;> simp [hit]
  · simpa using (Heard.length_handles _).trans (List.length_take_le _ _)

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)] in
/-- The declarations ask no class that counts no declaration. -/
theorem isQueryBoundP_declareAll_zero {Context Seed : Type} (messages : Nat)
    (heard : List (Heard Plain Label Com))
    (counted : (ℕ ⊕ (ι ⊕ (label : Label) × Com label)) ⊕ (Context × Handles Label Com × Nat) ×
      List Plain → Bool) (free : ∀ entry, counted (.inl (.inr (.inr entry))) = false) :
    (declareAll (prim := prim) (Seed := Seed) messages heard).IsQueryBoundP
      (fun index => counted index = true) 0 := by
  unfold declareAll
  simpa using isQueryBoundP_forM _ _ 0 (fun entry => by simp [free]) _

/-- A cell asked of the built player of the provider's game asks a class that counts no draw
as often as its declarations do, and once more where it counts the cells of the provider's
game. -/
theorem isQueryBoundP_extractingCell
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (key : Claim × List (Heard Plain Label Com))
    (table : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (counted : (ℕ ⊕ (ι ⊕ (label : Label) × Com label)) ⊕
      ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain → Bool)
    (free : ∀ n, counted (.inl (.inl n)) = false) (declares cellCost : Nat)
    (declared : (declareAll (prim := prim) (Seed := drawing.Seed) messages key.2).IsQueryBoundP
      (fun index => counted index = true) declares)
    (cellBound : ∀ cell, (if counted (.inr cell) then 1 else 0) ≤ cellCost) :
    (extractingCell (prim := prim) names drawing messages key table).IsQueryBoundP
      (fun index => counted index = true) (declares + cellCost) := by
  unfold extractingCell
  refine isQueryBoundP_bind_le declared (m := cellCost) (fun _ _ => ?_) le_rfl
  refine isQueryBoundP_bind_le (isQueryBoundP_drawsBeside counted free _) (m := cellCost)
    (fun walked _ => ?_) (by simp)
  split
  · next cell _ =>
    refine isQueryBoundP_bind_le (m := 0) ?_ (fun _ _ => by simp) (by simpa using cellBound cell)
    by_cases hit : counted (.inr cell) <;> simp [hit]
  · exact (isQueryBoundP_drawsBeside counted free _).mono (Nat.zero_le _)

/-- The built player of the provider's game asks a class that counts no draw at most `cost`
times for each query of the given player in a class of the committed game, where each step
of the handler keeps to that. -/
theorem isQueryBoundP_extractingGame
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit))
    (counted : (ℕ ⊕ (ι ⊕ (label : Label) × Com label)) ⊕
      ((Claim × List (Heard Plain Label Com)) × Handles Label Com × Nat) × List Plain → Bool)
    (free : ∀ n, counted (.inl (.inl n)) = false)
    (source : (ℕ ⊕ ι) ⊕ Claim × List (Heard Plain Label Com) → Bool) (count cost : Nat)
    (held : (player ()).IsQueryBoundP (fun index => source index = true) count)
    (inside : ∀ asked, source asked = true → ∀ table,
      ((Provider.extractingHandler (prim := prim) names drawing messages asked).run
        table).IsQueryBoundP
        (fun index => counted index = true) cost)
    (outside : ∀ asked, ¬ source asked = true → ∀ table,
      ((Provider.extractingHandler (prim := prim) names drawing messages asked).run
        table).IsQueryBoundP
        (fun index => counted index = true) 0) :
    (Provider.extractingGame (prim := prim) names drawing messages player ()).IsQueryBoundP
      (fun index => counted index = true) (count * cost) := by
  unfold Provider.extractingGame
  refine isQueryBoundP_bind_le (held.simulateQ_run_of_step_le inside outside ∅) (m := 0)
    (fun _ _ => isQueryBoundP_bind_zero _ _ (isQueryBoundP_drawsBeside counted free _)
      fun _ => by simp) (by simp)

/-- The built player of the provider's game keeps to the counts of the construction of a
package: no more cells than the given player, at most `messages` declarations for each of its
cells, and the primitive as the given player asks it. -/
theorem Provider.extractingGame_within
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (valid : Claim → Prop) (budget : Budget)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit))
    (held : (P.committed most names drawing world start classes valid).within budget player) :
    (P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
        classes).within (CommitmentPackage.extractionCounts messages budget)
      (Provider.extractingGame names drawing messages player) := by
  have cellsHeld : (player ()).IsQueryBoundP (fun index => Sum.isRight index = true)
      (budget cells) := held () _ List.mem_cons_self
  intro input entry member
  cases input
  rcases List.mem_cons.mp member with rfl | member
  · refine (isQueryBoundP_extractingGame names drawing messages player Sum.isRight
      (fun _ => rfl) Sum.isRight (budget cells) 1 cellsHeld ?_ ?_).mono ?_
    · rintro (asked | key) inside table
      · simp at inside
      · exact isQueryBoundP_extractingCell names drawing messages key table _ (fun _ => rfl) 0 1
          (isQueryBoundP_declareAll_zero messages key.2 _ fun _ => rfl) fun _ => by simp
    · rintro ((n | asked) | key) outside table
      · simp [Provider.extractingHandler]
      · simp [Provider.extractingHandler]
      · simp at outside
    · simp [CommitmentPackage.extractionCounts]
  obtain ⟨besideEntry, besideMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨inner, innerMember, rfl⟩ := List.mem_map.mp besideMember
  rcases List.mem_cons.mp innerMember with rfl | innerMember
  · refine (isQueryBoundP_extractingGame names drawing messages player
      (Sum.elim (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun _ => true))
        fun _ => false) (fun _ => rfl) Sum.isRight (budget cells) messages cellsHeld ?_ ?_).mono ?_
    · rintro (asked | key) inside table
      · simp at inside
      · exact (isQueryBoundP_extractingCell names drawing messages key table _ (fun _ => rfl)
          messages 0 (isQueryBoundP_declareAll messages key.2 _) fun _ => by simp).mono (by simp)
    · rintro ((n | asked) | key) outside table
      · simp [Provider.extractingHandler]
      · simp [Provider.extractingHandler]
      · simp at outside
    · simp [CommitmentPackage.extractionCounts]
  · obtain ⟨original, inClasses, rfl⟩ := List.mem_map.mp innerMember
    have hashHeld := held () (original.1, Sum.elim (Sum.elim (fun _ => false) original.2)
      fun _ => false) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨original, inClasses, rfl⟩, rfl⟩))
    refine (isQueryBoundP_extractingGame names drawing messages player
      (Sum.elim (Sum.elim (fun _ => false) (Sum.elim original.2 fun _ => false)) fun _ => false)
      (fun _ => rfl) (Sum.elim (Sum.elim (fun _ => false) original.2) fun _ => false)
      (budget original.1) 1 hashHeld ?_ ?_).mono ?_
    · rintro ((n | asked) | key) inside table
      · simp at inside
      · simp [Provider.extractingHandler]
      · simp at inside
    · rintro ((n | asked) | key) outside table
      · simp [Provider.extractingHandler]
      · have outside : original.2 asked = false := by simpa using outside
        simp [Provider.extractingHandler, outside]
      · exact isQueryBoundP_extractingCell names drawing messages key table _ (fun _ => rfl) 0 0
          (isQueryBoundP_declareAll_zero messages key.2 _ fun _ => rfl) fun _ => by simp
    · simp [CommitmentPackage.extractionCounts]

variable [∀ label, DecidableEq (Payload label)]

/-- The built player of the ideal game asks at most `messages + 1` cells more than the given
player. -/
theorem Provider.extractingIdeal_within
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (valid : Claim → Prop) (budget : Budget)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit))
    (held : (P.committed most names drawing world start classes valid).within budget player) :
    (P.ideal names drawing valid).within (extractingIdealCounts messages budget)
      (Provider.extractingIdeal extract names P.read drawing messages world start player) := by
  intro input entry member
  simp only [Provider.ideal, NamedInteraction.idealGame, Interaction.stateRestoration,
    stateRestoration, stateRestorationAt, Game.search, List.map_nil] at member
  obtain rfl := List.mem_singleton.mp member
  cases input
  have first := toIdeal_cells (resolvingPackage (Plain := Plain) (Position := Position)
    (Reply := Reply) extract) messages world start player _ (held () _ List.mem_cons_self)
  simp only [CommitmentPackage.toIdeal, bind_pure_comp, isQueryBoundP_map_iff] at first
  simp only [Provider.extractingIdeal]
  refine isQueryBoundP_bind_le (p := fun index : ℕ ⊕ (Claim × List (Heard Plain Label
    (Salted Com Payload))) => Sum.isRight index = true) (n := budget cells) (m := messages + 1)
    first (fun given _ => ?_) (by simp [extractingIdealCounts])
  refine isQueryBoundP_bind_le (isQueryBoundP_splitAtEnd_cells _ _ _ _ _) (m := 0)
    (fun _ _ => isQueryBoundP_pure _ _ _) ?_
  rw [CommitmentPackage.resolve_eq_map _ messages _ 0 _ (by simp)]
  simp

end Within

section Steps

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type} {Com : Label → Type}
  [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]

/-- Draws beside other oracles and cells, in a world with a table whose world passes draws
on, are the draws and keep the state. -/
theorem run_simulateQ_drawsBeside {κ K Seed σ : Type} [DecidableEq K] [SampleableType Seed]
    {others : OracleSpec.{0, 0} κ} (world : QueryImpl (unifSpec + others) (StateT σ ProbComp))
    (noted : K → σ → σ)
    (passes : ∀ (asked : ℕ) (state : σ), (world (.inl asked)).run state =
      (fun value => (value, state)) <$> (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))))
    {α : Type} (computation : ProbComp α) (state : σ × (Table K Seed).QueryCache) :
    (simulateQ (tableWorld world noted) (drawsBeside (K := K) (Seed := Seed) computation)).run
      state = (fun value => (value, state)) <$> computation := by
  let left : QueryImpl (unifSpec + others)
      (StateT (σ × (Table K Seed).QueryCache) ProbComp) :=
    ⟨fun asked => tableWorld world noted (.inl asked)⟩
  rw [drawsBeside, QueryImpl.simulateQ_liftComp_left_eq_of_apply (tableWorld world noted) left
    (fun _ => rfl)]
  refine run_simulateQ_liftComp left (fun asked state => ?_) computation state
  simp [left, tableWorld, passes, map_eq_bind_pure_comp]

/-- Declarations of commitments in the world of the provider's game take note of them at what
has been asked, and keep the table. -/
theorem run_simulateQ_declares {Context Seed : Type} [DecidableEq Context] [SampleableType Seed]
    (world : QueryImpl prim (StateT τ ProbComp))
    (noted : (Context × Handles Label Com × Nat) × List Plain →
      CommitmentPackage.Trace τ prim Label Com → CommitmentPackage.Trace τ prim Label Com)
    (table : (Cells (Context × Handles Label Com × Nat) Plain Seed).QueryCache) :
    ∀ (entries : Handles Label Com) (trace : CommitmentPackage.Trace τ prim Label Com),
      (simulateQ (tableWorld (CommitmentPackage.extractionWorld world) noted)
        (entries.forM fun entry =>
          (liftM (((unifSpec + (prim + CommitmentPackage.Declares Label Com)) +
            Cells (Context × Handles Label Com × Nat) Plain Seed).query (.inl (.inr (.inr entry))))
            : OracleComp _ PUnit))).run (trace, table) =
        pure ((), ((trace.1, trace.2.1, trace.2.2.note trace.2.1 entries), table))
  | [], trace => by simp [Seen.note]
  | entry :: rest, (state, log, seen) => by
    simp only [List.forM, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have step : ((tableWorld (CommitmentPackage.extractionWorld world) noted)
        (.inl (.inr (.inr entry)))).run ((state, log, seen), table) =
          pure ((), ((state, log, seen.note log [entry]), table)) := by
      simp [tableWorld, CommitmentPackage.extractionWorld]
    rw [step, pure_bind, run_simulateQ_declares world noted table rest]
    rfl

end Steps

end

end Demonstrandum
