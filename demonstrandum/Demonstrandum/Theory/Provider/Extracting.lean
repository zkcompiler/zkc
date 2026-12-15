module

public import Demonstrandum.Theory.Provider.Package
public import Demonstrandum.Theory.Provider.Referee

/-!
# The transfer of a provider all of whose labels extract

A provider all of whose labels extract has the transfer of the provider of a package: a route
from its committed game to its ideal game and its game at one opening
(`Provider.extractingRoute`), and from its non-interactive game by the route of the line
(`Provider.extractingTransfer`). The context of the provider's game is the claim and the
values heard before the end of the interaction.

The two built players are written. Both walk the interaction along the heard values to its
end (`splitAtEnd`), drawing the coins of each block from the seed of its cell. The player of
the ideal game runs the given player as the package's does, each commitment resolved to the
payload extracted at the log at which it was first seen (`resolvingPackage`), and gives the
values up to the end of the interaction; its walk asks the ideal cells along them, so it asks
at most `messages + 1` cells more than the given player (`extractingIdealCounts`). The player
of the provider's game declares the commitments of each cell as it is asked, answers a cell
of the interaction from a table of its own, and a cell of the opening phase, whose values
after the end of the interaction are plain, from the provider's game at the context, the
commitments of the transcript and one opening (`Provider.extractingHandler`); it gives what
the opening phase heard. Its counts are the package's.

The transfer needs three things. Every label extracts. The compiled interaction hears at most
`messages` values. The opening phase hears before it draws a coin (`Hearing.HearsFirst`): the
coins of one block share the seed of one cell, so coins drawn at the start of the opening
phase share the seed of the last coins of the interaction, and the provider's game draws them
from a cell of its own; with a coin first there is no carrying. The provider of a package
opens by hearing one value, and the hash provider of the tests by hearing the vectors.

The bound of the route (`Provider.extracting_committed_le`) is read after one play of the
given player in the world of a package's committed game: there the committed referee says yes
no more often than the ideal decision at the extracted payloads accepts a claim that is not
valid and the check's table breaks the provider, together (`Provider.referee_le_of_extracts`),
and these two are bounded by the two built players (`Provider.extracting_referees_le`).

SKELETON: real for the built players, their counts, the route's constructions and the bound of
the route from the case split of the committed referee. The coupling of the noted play with
the two built players is the hole `provider.extracting`. At the provider of a package a route
of the same type is proved from the package's own built players and bound
(`Provider.packageRoute`); it does not prove the hole's inequality for the players built here.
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
phase (`openingCell`), and from the table otherwise. -/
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
    pure (seed, walked.2)
  | none =>
    drawsBeside (((Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle key).run
      walked.2)

/-- The handler of the built player of the provider's game: a draw and the primitive are
passed on; at a cell, the commitments among the first `messages` values are declared, the
interaction is walked with a table of the player's own, and the cell is answered by the
provider's game where it is a cell of the opening phase (`openingCell`), and from the table
otherwise. -/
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

section Route

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

section Coupling

open Classical

set_option warn.sorry false in
/-- **The two built players win as often as the two referees of one noted play.** After one
play of the given player in the world of a package's committed game, the probability that the
replay of the heard values reaches a transcript of the interaction, and an opening after it, at
which the ideal decision, at the commitments each beside the payload extracted from the log at
which the play saw it, accepts a claim that is not valid, and the probability that the table
of the check breaks the provider at the commitments of the transcript, are together at most
the ideal game's advantage of the built player of the ideal game and the provider's game's
advantage of the built player of the provider's game, at one opening.

HOLE(provider.extracting): the coupling of the noted play with the two built players. The
built player of the ideal game sees each commitment at the log of the noted play, and the
cells of the interaction are answered alike under the resolution of commitments; its walk
gives the transcript of the replay. The built player of the provider's game declares the
commitments as the noted play takes note of them, at the same logs, and answers the cells of
the interaction alike from a table of its own; the cells of the opening phase, whose values
after the end of the interaction are plain, are answered alike under the map to the cells of
the provider's game, which is one to one, since the opening phase hears before it draws a
coin, and which a later walk does not change, since a walk asks only cells of the
interaction. -/
theorem Provider.extracting_referees_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
        (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
      fun played => (P.replayOpened most names drawing played.1.1 played.1.2.1).run' played.2.2 >>=
        fun opened => opened.elim (pure false) fun found =>
          pure (decide ((names.acceptance.ideal Com P.read).accepts played.1.1
            (found.1.1, found.1.2.map fun entry =>
              (⟨entry.1, (entry.2, extract entry.1 entry.2
                ((played.2.1.2.2.note played.2.1.2.1
                  (Heard.handles (played.1.2.1.take messages))).logOf entry))⟩ :
                (label : Label) × Salted Com Payload label)) () ∧
            ¬ valid played.1.1))}[outcome = true] +
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
        fun played => (P.replayOpened most names drawing played.1.1 played.1.2.1).run'
          played.2.2 >>= fun opened => opened.elim (pure false) fun found =>
            P.brokenVerdict messages world played.2.1 found.1.2 found.2}[outcome = true] ≤
      (P.ideal names drawing valid).advantage
          (Provider.extractingIdeal extract names P.read drawing messages world start player) +
        (P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes).advantage (Provider.extractingGame names drawing messages player) :=
  sorry

end Coupling

/-- **The bound of the transfer of a provider all of whose labels extract.** The committed
game's advantage is at most the ideal game's advantage of the built player of the ideal game
and the provider's game's advantage of the built player of the provider's game, at one
opening. After one play of the given player in the world of a package's committed game, the
committed referee says yes no more often than the ideal decision at the extracted payloads
accepts a claim that is not valid and the check's table breaks the provider, together
(`Provider.referee_le_of_extracts`); these two are bounded by the two built players
(`Provider.extracting_referees_le`). -/
theorem Provider.extracting_committed_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (P.committed most names drawing world start classes valid).advantage player ≤
      (P.ideal names drawing valid).advantage
          (Provider.extractingIdeal extract names P.read drawing messages world start player) +
        (P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes).advantage (Provider.extractingGame names drawing messages player) := by
  rw [P.committed_advantage_noted most names drawing messages world start classes valid player]
  refine le_trans ?_ (P.extracting_referees_le extract extracts names most messages atMost
    hearsFirst drawing world start classes valid player)
  refine prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun played _ => ?_
  exact P.referee_le_of_extracts extract extracts most names messages atMost hearsFirst drawing
    world valid played.1.1 played.1.2.1 played.2.1 played.2.2

/-- **The route of a provider all of whose labels extract.** From the committed game to the
ideal game, by the built player of the ideal game, and to the provider's game at one opening,
by the built player of the provider's game. The bound is the sum of the two advantages. -/
noncomputable def Provider.extractingRoute
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route (P.committed most names drawing world start classes valid)
      [P.ideal names drawing valid,
        P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] where
  constructions :=
    (⟨fun player => Provider.extractingIdeal extract names P.read drawing messages world start
        player, extractingIdealCounts messages, fun budget player held =>
          Provider.extractingIdeal_within P extract names most messages drawing world start
            classes valid budget player held⟩,
      ⟨fun player => Provider.extractingGame names drawing messages player,
        CommitmentPackage.extractionCounts messages, fun budget player held =>
          Provider.extractingGame_within P names most messages drawing world start classes valid
            budget player held⟩,
      ())
  error := fun _ advantages => advantages.sum
  monotone := fun _ _ _ related => List.Forall₂.sum_le_sum related
  bound := fun _ player _ => by
    refine (Provider.extracting_committed_le P extract extracts names most messages atMost
      hearsFirst drawing world start classes valid player).trans_eq ?_
    simp only [Constructions.advantages, List.sum_cons, List.sum_nil, add_zero]

/-- **The transfer of a provider all of whose labels extract.** From its non-interactive game
to its ideal game and its game at one opening: the route of the line, and then the route of
the committed game. -/
noncomputable def Provider.extractingTransfer {Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route (P.nonInteractive most names line drawing world start classes valid)
      [P.ideal names drawing valid,
        P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] :=
  (P.lineRoute most names line drawing world start classes valid).substitute
    (P.extractingRoute extract extracts names most messages atMost hearsFirst drawing world start
      classes valid)

end Route

end

end Demonstrandum
