module

public import Demonstrandum.Theory.Opening.Games
public import Demonstrandum.Theory.Commitment.Players
public import Demonstrandum.Theory.Interaction.Split
public import Demonstrandum.Theory.Oracle.Ideal
import Demonstrandum.Theory.Route.Draws

/-!
# The two players built from a player of the compiled game, and their budgets

A player of the game of the compiled interaction (`Rules.committed`, of `Games`) gives a player
of the provider game and a player of the ideal game. The player of the provider game
(`Rules.providerPlayer`) runs the given player under the handler of the game of commitments
(`CommitmentPackage.extractionHandler`, of `Demonstrandum.Theory.Commitment`): the primitive is
passed on, the commitments among the first values of a key are declared before the key's seed is
given, and the cells are answered from a table of its own. It then replays the compiled hearing
at the claim and values that the player gives, with the cells of that table, and gives the
occurrences of the transcript reached, or none. The replay asks nothing of the primitive; the
referee pays for the check.

Where the given player is within a budget, the player of the provider game is within the counts
of the game of commitments at the values heard and the queries together (`Rules.claims_within`):
the primitive as the given player asks it, and the commitments among the first values of each
key, with no charge to the primitive for the replay of the decision; and the built player of the
ideal game, which resolves each commitment to the payload extracted at the log at which it was
first seen (`Provider.extractingIdeal`),
is within the counts of the ideal game (`Rules.ideal_within`): the cells of the given player
and, beyond them, at most as many cells as the values heard and the queries together, and one
more.

The built player of the ideal game walks the interaction along the heard values to its end
(`splitAtEnd`), drawing the coins of each block from the seed of its cell. It runs the given player
as a package's built player does, each commitment resolved by `resolvingPackage`, and gives the
values up to the end of the interaction; its walk asks the ideal cells along them, so it asks at
most one cell for each value and one more beyond the given player's (`extractingIdealCounts`,
`isQueryBoundP_splitAtEnd_cells`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The player built for the ideal game at commitments that extract -/

section Players

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ type, SampleableType (Coin type)]

/-- The package that resolves the commitments of labels that all extract: the
extraction, with no opening. Only its resolution of commitments to payloads is used. -/
def resolvingPackage (extract : (label : Label) → Com label → QueryLog prim → Payload label) :
    CommitmentPackage prim Plain Label Position Reply Com Payload Empty where
  opening := fun _ => none
  check := fun _ opening => opening.elim
  extract := extract

/-- The built player of the ideal game at labels that all extract: the given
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

end Players

section Counts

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

end

end Demonstrandum

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable [DecidableEq Label] (P : Rules prim Com Payload Position Reply Evidence)
  (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

variable [DecidableEq Plain] [DecidableEq Claim] [∀ l, DecidableEq (Com l)]
  [∀ l, DecidableEq (Payload l)] [∀ t, SampleableType (Coin t)]
  (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
  (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)

/-- The player of the provider game built from a player of the compiled game. A private table
of cells is consulted. Commitments are declared when a key is first
encountered, before its seed is given. Replaying the decision requires no primitive
calls from this player. The referee pays for checking. -/
def Rules.providerPlayer (messages : Nat)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Unit → OracleComp (Services prim Com) (List (Assertion Com Position Reply Evidence)) :=
  fun input => do
    let (given, cache) ←
      (simulateQ (CommitmentPackage.extractionHandler messages) (player input)).run ∅
    let ran ← liftComp ((replay drawing.draw
      (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (given.1, before))
      ((P.compile format names).hearing given.1) [] given.2.1).run' cache) (Services prim Com)
    pure (ran.elim [] fun found => found.2.2.2)

variable (extract : ∀ l, Com l → QueryLog prim → Payload l)
  (tariff : Label → Nat) (messages count work : Nat)

omit [∀ l, DecidableEq (Payload l)] in
/-- No charge to the primitive for the simulation of the decision. -/
theorem Rules.claims_within (budget : Budget) (player)
    (held : (P.committed format names drawing world start classes valid).within budget player) :
    (P.game tariff count work world start classes).within
      (CommitmentPackage.extractionCounts (messages + count) budget)
      (P.providerPlayer format names drawing (messages + count) player) := by
  intro input entry member
  cases input
  simp only [Rules.game, gameClasses] at member
  rcases List.mem_cons.mp member with rfl | member
  · have first := toExtraction_declared (messages + count) player _ (held () _ List.mem_cons_self)
    simp only [CommitmentPackage.toExtraction, bind_pure_comp, isQueryBoundP_map_iff] at first
    unfold Rules.providerPlayer
    refine isQueryBoundP_bind_le first (m := 0) (fun _ _ => ?_) ?_
    · simp only [bind_pure_comp]
      refine (isQueryBoundP_map_iff _ _ _).2 ?_
      exact isQueryBoundP_liftComp_left _ (by simp) _
    · simp [CommitmentPackage.extractionCounts]
  · obtain ⟨original, inClasses, rfl⟩ := List.mem_map.mp member
    have within := toExtraction_hash (messages + count) player _ original.2
      (held () (original.1, _) (by
        simp only [Rules.committed, stateRestoration, stateRestorationAt, Game.search, beside,
          List.map_map, Function.comp_def]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨original, inClasses, rfl⟩)))
    simp only [CommitmentPackage.toExtraction, bind_pure_comp, isQueryBoundP_map_iff] at within
    unfold Rules.providerPlayer
    refine isQueryBoundP_bind_le within (m := 0) (fun _ _ => ?_) ?_
    · simp only [bind_pure_comp]
      refine (isQueryBoundP_map_iff _ _ _).2 ?_
      exact isQueryBoundP_liftComp_left _ (by simp) _
    · simp [CommitmentPackage.extractionCounts]

/-- Where a player of the game of the compiled interaction is within a budget, the built player
of the ideal game (`Provider.extractingIdeal`) is within the counts `extractingIdealCounts`. -/
theorem Rules.ideal_within (budget : Budget) (player)
    (held : (P.committed format names drawing world start classes valid).within budget player) :
    (names.idealGame Com P.read drawing valid).within
      (extractingIdealCounts (messages + count) budget)
      (Provider.extractingIdeal extract names P.read drawing (messages + count) world start
        player) :=
  by
  intro input entry member
  simp only [NamedInteraction.idealGame, Interaction.stateRestoration,
    stateRestoration, stateRestorationAt, Game.search, List.map_nil] at member
  obtain rfl := List.mem_singleton.mp member
  cases input
  have first := toIdeal_cells (resolvingPackage (Plain := Plain) (Position := Position)
    (Reply := Reply) extract) (messages + count) world start player _ (held () _ List.mem_cons_self)
  simp only [CommitmentPackage.toIdeal, bind_pure_comp, isQueryBoundP_map_iff] at first
  simp only [Provider.extractingIdeal]
  refine isQueryBoundP_bind_le (p := fun index : ℕ ⊕ (Claim × List (Heard Plain Label
    (Salted Com Payload))) => Sum.isRight index = true) (n := budget cells)
    (m := (messages + count) + 1)
    first (fun given _ => ?_) (by simp [extractingIdealCounts])
  refine isQueryBoundP_bind_le (isQueryBoundP_splitAtEnd_cells _ _ _ _ _) (m := 0)
    (fun _ _ => isQueryBoundP_pure _ _ _) ?_
  rw [CommitmentPackage.resolve_eq_map _ (messages + count) _ 0 _ (by simp)]
  simp

end

end Demonstrandum.Opening
