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
and these two are bounded by the two built players (`Provider.extracting_referees_le`). The
first is bounded by the built player of the ideal game (`Provider.extracting_accepted_le`): at
each play the cells of the interaction are answered alike under the resolution of commitments,
whose payloads are extracted from the logs at which the play saw them, and the built player's
walk gives the transcript of the replay. The hearing first is read there only to leave out
heard values beyond the bound. The second is bounded by the built player of the provider's
game (`Provider.extracting_broken_le`).

SKELETON: real for the built players, their counts, the route's constructions, the bound of
the route from the case split of the committed referee and the half of the ideal game. The
half of the provider's game, the coupling of the noted play with the built player of the
provider's game, is the hole `provider.extracting`. At the provider of a package a route of the
same type is proved from the package's own built players and bound (`Provider.packageRoute`);
it does not prove the hole's inequality for the player built here.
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

section Accepted

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)] in
/-- The walk of a game with a table, whose world keeps another state beside the table, is the
walk over the table alone, and keeps the other state. -/
theorem splitAtEnd_tableWorld {Message Transcript Seed κ σ : Type} [DecidableEq Message]
    [SampleableType Seed] {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp))
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (state : σ) (cache : (Cells Claim Message Seed).QueryCache) :
    (splitAtEnd draw (fun before => tableWorld world (fun _ (state : σ) => state)
        (.inr (claim, before))) hearing before heard).run (state, cache) =
      (fun result => (result.1, (state, result.2))) <$>
        (splitAtEnd draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
          hearing before heard).run cache := by
  let beside : {α : Type} → StateT (Cells Claim Message Seed).QueryCache ProbComp α →
      StateT (σ × (Cells Claim Message Seed).QueryCache) ProbComp α := fun computation =>
    StateT.mk fun state => (fun result => (result.1, (state.1, result.2))) <$>
      computation.run state.2
  have cells : (fun before => tableWorld world (fun _ (state : σ) => state)
      (.inr (claim, before))) = fun before =>
        beside ((Cells Claim Message Seed).randomOracle (claim, before)) := by
    funext before
    refine StateT.ext fun state => ?_
    simp [tableWorld, beside]
  rw [cells, splitAtEnd_of_monad_map (m := StateT (Cells Claim Message Seed).QueryCache ProbComp)
    (n := StateT (σ × (Cells Claim Message Seed).QueryCache) ProbComp) beside ?_ ?_ draw
    (fun before => (Cells Claim Message Seed).randomOracle (claim, before))]
  · simp [beside]
  · intro α value
    refine StateT.ext fun state => ?_
    simp [beside]
  · intro α β first rest
    refine StateT.ext fun state => ?_
    simp [beside]

open Classical in
/-- The advantage of the built player of the ideal game: after one play of the given player in
the world of a package's committed game, the walk of the ideal interaction along the values
heard, each commitment beside the payload extracted from the log at which the play saw it, over
the ideal table of the table that the play left; then the replay of the values up to the end,
and the ideal verdict. -/
theorem Provider.extractingIdeal_advantage
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (messages : Nat) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (P.ideal names drawing valid).advantage
        (Provider.extractingIdeal extract names P.read drawing messages world start player) =
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
        fun played => (do
          let resolved := (resolvingPackage (Plain := Plain) (Position := Position)
            (Reply := Reply) extract).resolve messages (played.2.1.2.2.note played.2.1.2.1
              (Heard.handles (played.1.2.1.take messages))) 0 (played.1.2.1.take messages)
          let found ← splitAtEnd drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (played.1.1, before))
            ((names.ideal Com P.read).hearing played.1.1) [] resolved
          let replayed ← replay drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (played.1.1, before))
            ((names.ideal Com P.read).hearing played.1.1) []
            ((found.map fun found : (View × Handles Label (Salted Com Payload)) ×
              List (Heard Plain Label (Salted Com Payload)) ×
                List (Heard Plain Label (Salted Com Payload)) => found.2.1).getD resolved)
          pure (replayed.elim false fun found =>
            decide ((names.acceptance.ideal Com P.read).accepts played.1.1 found.2 () ∧
              ¬ valid played.1.1))).run'
          ((resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
            extract).idealCells messages played.2.1.2.2 played.2.2)}[outcome = true] := by
  simp only [Provider.ideal, NamedInteraction.idealGame, Interaction.stateRestoration]
  rw [stateRestoration_advantage]
  simp only [Provider.extractingIdeal, simulateQ_bind, StateT.run_bind]
  rw [show ((), (∅ : (Cells Claim (Heard Plain Label (Salted Com Payload))
      drawing.Seed).QueryCache)) =
    ((), (resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
      extract).idealCells messages ([] : Seen prim Label Com) ∅) by
      rw [CommitmentPackage.idealCells_empty]]
  rw [run_simulateQ_idealHandler _ messages world (player ()) (start, [], []) ∅
    (cellsSeen_empty messages _)]
  simp only [bind_map_left, bind_assoc]
  congr 2
  refine bind_congr fun played => ?_
  rw [← splitAtEnd_of_monad_map (fun computation => simulateQ (tableWorld ownDraws
    fun _ (state : Unit) => state) computation) (fun value => simulateQ_pure _ value)
    (fun first rest => simulateQ_bind _ first rest)]
  simp only [simulateQ_spec_query]
  rw [splitAtEnd_tableWorld]
  simp only [simulateQ_pure, StateT.run_pure, bind_map_left, pure_bind, StateT.run'_eq,
    StateT.run_bind, map_bind]
  refine bind_congr fun found => ?_
  refine bind_congr fun replayed => ?_
  rcases replayed with ⟨_ | ⟨path, transcript⟩, state⟩ <;> simp

omit [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- An event after a computation over a state is compared with an event after the computation
and a continuation over the state by one comparison at each value and state that the
computation may give. -/
theorem prEvent_run'_bind_le {σ α : Type} (computation : StateT σ ProbComp α) (state : σ)
    (first : α → ProbComp Bool) (second : α → StateT σ ProbComp Bool)
    (compared : ∀ result ∈ support (computation.run state),
      Pr{let outcome ← first result.1}[outcome = true] ≤
        Pr{let outcome ← (second result.1).run' result.2}[outcome = true]) :
    Pr{let outcome ← computation.run' state >>= first}[outcome = true] ≤
      Pr{let outcome ← (computation >>= second).run' state}[outcome = true] := by
  have left : computation.run' state >>= first =
      computation.run state >>= fun result => first result.1 := by
    simp [StateT.run'_eq]
  have right : (computation >>= second).run' state =
      computation.run state >>= fun result => (second result.1).run' result.2 := by
    simp [StateT.run'_eq]
  rw [left, right]
  exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ compared

open Classical in
/-- **The accepting referee at one noted play, by the walk of the ideal interaction.** At one
play whose table has every key's commitments seen, the replay of the heard values reaches a
transcript of the interaction, and an opening after it, at which the ideal decision accepts a
claim that is not valid, each commitment beside the payload extracted from the log at which the
play saw it, no more often than the walk of the ideal interaction along the values with their
payloads, over the ideal table, and the replay of the values up to its end give a transcript
that the ideal decision accepts at a claim that is not valid. The cells of the interaction are
answered alike under the resolution of commitments (`splitAtEnd_coupled`), and the replay after
the walk gives the walk's transcript (`replay_of_splitAtEnd`). -/
theorem Provider.accepted_le_of_extracts
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) (claim : Claim)
    (heard : List (Heard Plain Label Com)) (trace : CommitmentPackage.Trace τ prim Label Com)
    (cache : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (held : cellsSeen messages (trace, cache)) :
    Pr{let outcome ← (P.replayOpened most names drawing claim heard).run' cache >>=
        fun opened => opened.elim (pure false) fun found =>
          pure (decide ((names.acceptance.ideal Com P.read).accepts claim
            (found.1.1, found.1.2.map fun entry =>
              (⟨entry.1, (entry.2, extract entry.1 entry.2
                ((trace.2.2.note trace.2.1 (Heard.handles (heard.take messages))).logOf
                  entry))⟩ : (label : Label) × Salted Com Payload label)) () ∧
            ¬ valid claim))}[outcome = true] ≤
      Pr{let outcome ← (do
          let resolved := (resolvingPackage (Plain := Plain) (Position := Position)
            (Reply := Reply) extract).resolve messages (trace.2.2.note trace.2.1
              (Heard.handles (heard.take messages))) 0 (heard.take messages)
          let found ← splitAtEnd drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (claim, before))
            ((names.ideal Com P.read).hearing claim) [] resolved
          let replayed ← replay drawing.draw (fun before =>
              (Cells Claim (Heard Plain Label (Salted Com Payload)) drawing.Seed).randomOracle
                (claim, before))
            ((names.ideal Com P.read).hearing claim) []
            ((found.map fun found : (View × Handles Label (Salted Com Payload)) ×
              List (Heard Plain Label (Salted Com Payload)) ×
                List (Heard Plain Label (Salted Com Payload)) => found.2.1).getD resolved)
          pure (replayed.elim false fun found =>
            decide ((names.acceptance.ideal Com P.read).accepts claim found.2 () ∧
              ¬ valid claim))).run'
          ((resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
            extract).idealCells messages trace.2.2 cache)}[outcome = true] := by
  rcases Nat.lt_or_ge messages heard.length with long | short
  · refine le_trans (le_of_eq ?_) zero_le
    rw [← Provider.replay_compile_eq_replayOpened P most hearsFirst,
      replay_eq_none_of_heardAtMost drawing.draw _ heard _ [] messages (atMost claim) long]
    simp
  rw [List.take_of_length_le short]
  set package := resolvingPackage (Plain := Plain) (Position := Position) (Reply := Reply)
    extract with packageDef
  set seen := trace.2.2.note trace.2.1 (Heard.handles heard) with seenDef
  rw [CommitmentPackage.resolve_eq_map package messages seen 0 heard (by simpa using short)]
  have hearingOver : (names.over Com).hearing claim = (names.hearing claim).positioned [] := rfl
  have hearingIdeal : (names.ideal Com P.read).hearing claim =
      (names.hearing claim).positioned [] := rfl
  -- The committed event is no more often than the walk of the interaction gives a transcript
  -- that the ideal decision accepts.
  have walked :
      Pr{let outcome ← (P.replayOpened most names drawing claim heard).run' cache >>=
          fun opened => opened.elim (pure false) fun found =>
            pure (decide ((names.acceptance.ideal Com P.read).accepts claim
              (found.1.1, found.1.2.map (package.attachHandle seen)) () ∧
              ¬ valid claim))}[outcome = true] ≤
        Pr{let outcome ← (Option.map (fun found : (View × Handles Label Com) ×
              List (Heard Plain Label Com) × List (Heard Plain Label Com) =>
              ((found.1.1, found.1.2.map (package.attachHandle seen)), found.2.1.map
                (package.attach seen), found.2.2.map (package.attach seen))) <$>
            (splitAtEnd drawing.draw (fun before =>
                (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
              ((names.hearing claim).positioned []) [] heard).run' cache) >>= fun split =>
            pure (split.elim false fun found =>
              decide ((names.acceptance.ideal Com P.read).accepts claim found.1 () ∧
                ¬ valid claim))}[outcome = true] := by
    have unfolded : ∀ (continuation : Option ((View × Handles Label Com) × P.Opened) →
        ProbComp Bool),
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
    rw [unfolded, bind_map_left, StateT.run'_eq, bind_map_left]
    refine prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) _ _ _ _ _
      fun split _ => ?_
    rcases split with ⟨_ | ⟨transcript, before, rest⟩, after⟩
    · simp [replayAfterSplit]
    simp only [replayAfterSplit, Provider.afterInteraction, replay_map, StateT.run'_eq,
      StateT.run_map, Functor.map_map, bind_map_left, Option.map_some, Option.elim_some]
    refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _ fun replayed _ => ?_
    rcases replayed with ⟨_ | ⟨path, opened⟩, state⟩
    · simp
    · exact le_rfl
  refine walked.trans ?_
  -- The walks of the two interactions are coupled under the resolution of commitments.
  have coupled := splitAtEnd_coupled (package.attach seen) messages claim
    (package.attachHandle seen) drawing.draw
    (Function.LeftInverse.injective (package.withoutPayload_attach seen))
    (package.named_attach seen) (fun message => package.handles_map_attach seen [message])
    heard (names.hearing claim) [] [] cache (package.idealCells messages trace.2.2 cache)
    (by simpa using short) (package.cellsRelated_idealCells messages claim trace _ cache held)
  simp only [List.map_nil] at coupled
  rw [EvalDistEq.prEvent_eq (coupled.bind_left _) (· = true), hearingIdeal]
  -- The replay of the values up to the end of the walk gives the walk's transcript.
  refine prEvent_run'_bind_le _ _ _ _ fun split member => ?_
  rcases split with ⟨_ | found, after⟩
  · simp
  obtain ⟨-, replayed⟩ := replay_of_splitAtEnd drawing.draw claim _ _ [] _ _ member
  obtain ⟨consumed, prefixed, replays⟩ := replayed found rfl
  obtain ⟨path, replayRun⟩ := replays after le_rfl
  rw [List.nil_append] at prefixed
  simp only [Option.map_some, Option.getD_some, prefixed]
  rw [StateT.run'_eq, StateT.run_bind, replayRun]
  simp

end Accepted

open Classical in
/-- **The built player of the ideal game wins as often as the ideal decision of one noted play
accepts.** After one play of the given player in the world of a package's committed game, the
probability that the replay of the heard values reaches a transcript of the interaction, and an
opening after it, at which the ideal decision, at the commitments each beside the payload
extracted from the log at which the play saw it, accepts a claim that is not valid, is at most
the ideal game's advantage of the built player of the ideal game. At each play the cells of
the interaction are answered alike under the resolution of commitments, each commitment seen
at the same log, and the walk of the built player gives the transcript of the replay
(`Provider.accepted_le_of_extracts`). -/
theorem Provider.extracting_accepted_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (valid : Claim → Prop)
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
            ¬ valid played.1.1))}[outcome = true] ≤
      (P.ideal names drawing valid).advantage
        (Provider.extractingIdeal extract names P.read drawing messages world start player) := by
  rw [P.extractingIdeal_advantage extract names messages drawing world start valid player]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun played member => ?_
  exact P.accepted_le_of_extracts extract names most messages atMost hearsFirst drawing valid
    played.1.1 played.1.2.1 played.2.1 played.2.2
    (simulateQ_run_preserves_inv_of_query _ (cellsSeen messages)
      (fun asked state held => cellsSeen_query messages world asked state held) (player ())
      ((start, [], []), ∅) (cellsSeen_empty messages _) played member)

section Coupling

open Classical

set_option warn.sorry false in
/-- **The built player of the provider's game wins as often as the check's table of one noted
play breaks the provider.** After one play of the given player in the world of a package's
committed game, the probability that the replay of the heard values reaches a transcript of the
interaction, and an opening after it, at which the table of the check breaks the provider at
the commitments of the transcript, seen at the logs at which the play took note of them, is at
most the provider's game's advantage of the built player of the provider's game, at one
opening.

HOLE(provider.extracting): the coupling of the noted play with the built player of the
provider's game. The built player declares the commitments of each cell as the noted play takes
note of them, at the same logs. It answers a cell of the interaction from a table of its own,
and a cell of the opening phase, whose values after the end of the interaction are plain, from
the provider's game at the cell of the context, the commitments of the transcript and the plain
values. That map of cells is one to one, since the cell of the provider's game gives back the
claim and the values; it is the same at every later walk, since a walk asks only cells of the
interaction, before the end, and those are drawn once; and the opening phase, which hears
before it draws a coin, asks no cell at the end of the interaction, so no coin of the opening
phase shares a seed with the interaction. What is owed is the coupling of the two tables of the
built player with the one table of the noted play: each walk of the built player draws cells of
the interaction that the noted play draws later or never, so the two plays are related through
the noted play that walks its own table before each cell, which drawing cells of the random
oracle ahead does not change. -/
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
        classes).advantage (Provider.extractingGame names drawing messages player) :=
  sorry

end Coupling

open Classical in
/-- **The two built players win as often as the two referees of one noted play.** After one
play of the given player in the world of a package's committed game, the probability that the
replay of the heard values reaches a transcript of the interaction, and an opening after it, at
which the ideal decision, at the commitments each beside the payload extracted from the log at
which the play saw it, accepts a claim that is not valid, and the probability that the table
of the check breaks the provider at the commitments of the transcript, are together at most
the ideal game's advantage of the built player of the ideal game and the provider's game's
advantage of the built player of the provider's game, at one opening
(`Provider.extracting_accepted_le`, `Provider.extracting_broken_le`). -/
theorem Provider.extracting_referees_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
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
  add_le_add
    (P.extracting_accepted_le extract names most messages atMost hearsFirst drawing world start
      valid player)
    (P.extracting_broken_le names most messages atMost hearsFirst drawing world start classes
      player)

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
  refine le_trans ?_ (P.extracting_referees_le extract names most messages atMost hearsFirst
    drawing world start classes valid player)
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
