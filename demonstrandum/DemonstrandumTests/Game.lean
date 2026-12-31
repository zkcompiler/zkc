module

import Demonstrandum.Statement.GoalStatement
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! A game has the library's shape. A game that a player wins or loses keeps what it draws: a
player sees what it is shown and nothing else, so a guess of a hidden bit is a game with a half
as its baseline. A budget is a hypothesis on a player, by the named classes of the game. -/

namespace DemonstrandumTests.Game

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## A guess of a hidden bit, with no oracle -/

abbrev noOracle : OracleSpec.{0, 0} Empty := fun index => nomatch index

def noWorld : QueryImpl.Stateful unifSpec noOracle Unit := ⟨fun index => nomatch index⟩

/-- The game draws the bit, keeps it, and shows a value computed from it. -/
noncomputable def hides (shown : Bool → Bool) : StateT Unit ProbComp (Bool × Bool) := do
  let secret ← ($ᵗ Bool : ProbComp Bool)
  pure (secret, shown secret)

/-- The player wins by answering the bit. -/
def judges : Bool → Bool → StateT Unit ProbComp Bool := fun secret answer =>
  pure (answer == secret)

noncomputable def guess (shown : Bool → Bool) : Game :=
  Game.search noOracle noWorld () (hides shown) judges (1 / 2) []

/-- The player that answers what it is shown. -/
def repeats : Bool → OracleComp noOracle Bool := fun shown => pure shown

/-- Shown the bit, the player always wins. -/
example : Pr{let won ← play noWorld () (hides id) judges repeats}[won = true] = 1 := by
  simp [play, hides, judges, repeats]

/-- Shown nothing of the bit, the same player wins half of the time: its advantage is none. -/
example : Pr{let won ← play noWorld () (hides fun _ => false) judges repeats}[won = true] =
    1 / 2 := by
  simp [play, hides, judges, repeats, SampleableType.prEvent_uniformSample_eq_singleton]

/-- A game with no named class holds every player within every budget. -/
example (budget : Budget) : (guess id).within budget repeats :=
  fun _ _ member => nomatch member

/-! ## A budget -/

/-- One oracle: a bit is asked for. -/
abbrev oneBit : OracleSpec.{0, 0} Unit := fun _ => Bool

/-- The world that answers by a constant. -/
def constant (answer : Bool) : QueryImpl.Stateful unifSpec oneBit Unit :=
  ⟨fun _ => pure answer⟩

def asked : Key := key% "asked"

/-- A game whose player asks for a bit and wins whatever it says; every query is of the class
`asked`. -/
noncomputable def asksABit : Game :=
  Game.search oneBit (constant true) () (pure ((), ())) (fun _ (_ : Bool) => pure true) 0
    [(asked, fun _ => true)]

/-- The player that asks once and says the answer. -/
def asksOnce : Unit → OracleComp oneBit Bool := fun _ => liftM (oneBit.query ())

/-- It is within a budget of one query, and of no budget of none. -/
theorem asksOnce_within : asksABit.within (fun _ => 1) asksOnce := by
  intro input entry member
  obtain rfl : entry = (asked, fun _ => true) := List.mem_singleton.mp member
  exact (isQueryBoundP_query_iff (spec := oneBit) _ () 1).mpr fun _ => Nat.one_pos

example : ¬ asksABit.within (fun _ => 0) asksOnce := by
  intro within
  have bound := within () (asked, fun _ => true) (List.mem_singleton.mpr rfl)
  exact Nat.lt_irrefl 0 ((isQueryBoundP_query_iff (spec := oneBit) _ () 0).mp bound rfl)

/-- What a budget says of a class, query by query: a query of the class needs a number that is left
and takes one from it, and any other query is free. The library states the bound of a class by a
charge of one for each of its queries and proves that the two say the same. -/
example (game : Game) (budget : Budget) (player : game.Player) :
    game.within budget player ↔ ∀ input, ∀ entry ∈ game.classes,
      (player input).IsQueryBound (budget entry.1)
        (fun index left => ¬ entry.2 index = true ∨ 0 < left)
        (fun index left => if entry.2 index = true then left - 1 else left) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => isQueryBoundP_def _ _ _

end DemonstrandumTests.Game
