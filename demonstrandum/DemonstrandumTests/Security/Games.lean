module

import Demonstrandum.Security.Spec.GoalStatement
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! A game keeps what it draws: a player sees what the play gives it and nothing else. So a
guess of a hidden bit is a game, with a half as its baseline. -/

namespace DemonstrandumTests.Security.Games

open Demonstrandum Quod.Datum OracleSpec OracleComp

abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

/-- A player that may perform no operation, run at its inputs: a closed computation. -/
def alone (player : Adversary I fun _ => false) (inputs : List (Val I.carrier)) :
    ProbComp (Val I.carrier) :=
  simulateQ (⟨fun operation => by
    have allowed := operation.property
    simp at allowed⟩ : QueryImpl (restrict I fun _ => false) ProbComp) (player.run inputs)

/-- A guess of a bit. The game draws the bit and keeps it, shows the player a value computed
from it, and the player wins by answering the bit. -/
noncomputable def guess (shown : Bool → Bool) : Game I where
  allowed := fun _ => false
  play := fun player => do
    let hidden ← ($ᵗ Bool : ProbComp Bool)
    let answer ← alone I player [.bool (shown hidden)]
    pure (match answer with
      | .bool said => said == hidden
      | _ => false)
  baseline := 1 / 2

/-- The player that answers what it is shown. -/
def repeats : Adversary I fun _ => false := ⟨fun inputs => pure (inputs.headD (.bool false))⟩

/-- Shown the bit, the player always wins. -/
example : Pr{let won ← (guess I id).play (repeats I)}[won = true] = 1 := by
  simp [guess, alone, repeats]

/-- Shown nothing of the bit, the same player wins half of the time: its advantage is none. -/
example : Pr{let won ← (guess I fun _ => false).play (repeats I)}[won = true] = 1 / 2 := by
  simp [guess, alone, repeats, SampleableType.prEvent_uniformSample_eq_singleton]

end DemonstrandumTests.Security.Games
