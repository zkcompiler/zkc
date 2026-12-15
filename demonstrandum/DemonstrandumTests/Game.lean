module

import Demonstrandum.Statement.GoalStatement
import Demonstrandum.Game.Laws
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! A game has the library's shape. A game that a player wins or loses keeps what it draws: a
player sees what it is shown and nothing else, so a guess of a hidden bit is a game with a
half as its baseline. A game of two worlds has the library's advantage of two handlers. A
budget is a hypothesis on a player, by the named classes of the game. -/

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

/-! ## Two worlds, and a budget -/

/-- One oracle: a bit is asked for. -/
abbrev oneBit : OracleSpec.{0, 0} Unit := fun _ => Bool

/-- The world that answers by a constant. -/
def constant (answer : Bool) : QueryImpl.Stateful unifSpec oneBit Unit :=
  ⟨fun _ => pure answer⟩

def asked : Key := key% "asked"

/-- The game of the two constants; every query is of the class `asked`. -/
noncomputable def twoConstants (left right : Bool) : Game :=
  Game.distinguish oneBit (constant left) () (constant right) () [(asked, fun _ => true)]

/-- A world against itself: no player has an advantage. -/
example (answer : Bool) (player : (twoConstants answer answer).Player) :
    (twoConstants answer answer).advantage player = 0 :=
  QueryImpl.Stateful.advantage_self _ _ _

/-- The player that asks once and says the answer. -/
def asksOnce : Unit → OracleComp oneBit Bool := fun _ => liftM (oneBit.query ())

/-- It tells the two constants apart always: the advantage is one, and not a half as in a
guess of which world it is in. -/
example : (twoConstants false true).advantage asksOnce = 1 := by
  simp [twoConstants, Game.distinguish, QueryImpl.Stateful.advantage, asksOnce, constant,
    MeasureTheory.Measure.boolDist, QueryImpl.Stateful.run, ENNReal.absDiff]

/-- It is within a budget of one query, and of no budget of none. -/
theorem asksOnce_within : (twoConstants false true).within (fun _ => 1) asksOnce := by
  intro input entry member
  obtain rfl : entry = (asked, fun _ => true) := List.mem_singleton.mp member
  exact (isQueryBoundP_query_iff (spec := oneBit) _ () 1).mpr fun _ => Nat.one_pos

example : ¬ (twoConstants false true).within (fun _ => 0) asksOnce := by
  intro within
  have bound := within () (asked, fun _ => true) (List.mem_singleton.mpr rfl)
  exact Nat.lt_irrefl 0 ((isQueryBoundP_query_iff (spec := oneBit) _ () 0).mp bound rfl)

/-- A budget is read at the names of the game's classes and at no other: the player is within
every budget of one query of the game's class, whatever the budget is at another name. -/
example (budget : Budget) (one : budget asked = 1) :
    (twoConstants false true).within budget asksOnce :=
  ((twoConstants false true).within_congr (first := fun _ => 1) (second := budget)
    (fun counted member => by
      obtain rfl : counted = asked := List.mem_singleton.mp member
      exact one.symm) asksOnce).mp asksOnce_within

end DemonstrandumTests.Game
