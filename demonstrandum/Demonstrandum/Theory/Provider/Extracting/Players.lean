module

public import Demonstrandum.Theory.Provider.Package
public import Demonstrandum.Theory.Provider.Referee

/-!
# The player built for the ideal game at commitments that extract

The built player walks the interaction along the heard values to its end (`splitAtEnd`), drawing the
coins of each block from the seed of its cell. It runs the given player as a package's built player
does, each commitment resolved to the payload extracted at the log at which it was first seen
(`resolvingPackage`), and gives the values up to the end of the interaction
(`Provider.extractingIdeal`); its walk asks the ideal cells along them, so it asks at most
`messages + 1` cells more than the given player (`extractingIdealCounts`,
`isQueryBoundP_splitAtEnd_cells`).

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
