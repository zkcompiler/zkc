module

import Demonstrandum.Theory.Speaking.Along
import Demonstrandum.Theory.Speaking.Through

/-!
What a speaker says along its path, at a small instance.

A speaker says a bit, awaits a coin of four values, says whether the coin is odd, awaits a second
coin and returns both (`talk`). At a source that gives three everywhere it says `wire`. A second
source gives three at the two places of that path where a coin is drawn and nothing anywhere
else (`byPlace`): the run at it is the same run (`Speaking.said_congr`), and evaluated it is. The
control: a source that gives another coin at the first place (`otherwise`) gives another run,
with another bit said after it.

The path of a run extends the path it starts from (`Speaking.said_extends`), a function over the
result goes through the run (`Speaking.said_map`), a coin of a path through a map is a coin of
the path (`Path.mapHeard_split`), and the map keeps the coins since the last value heard
(`Path.coinsSince_mapHeard`).
-/

namespace DemonstrandumTests.Theory.Speaking.Along

open Demonstrandum OracleSpec OracleComp

/-- The speaker's own operation: a private bit, which it does not ask. -/
@[reducible] def privateBit : OracleSpec.{0, 0} Unit := fun _ => Bool

/-- A coin of four values. -/
abbrev Quarter : Unit → Type := fun _ => Fin 4

/-- The speaker says a bit, awaits a coin, says whether it is odd, awaits a second coin and
returns both. -/
def talk : Speaking privateBit Bool Quarter (Fin 4 × Fin 4) :=
  Speaking.say true >>= fun _ => Speaking.await () >>= fun one =>
    Speaking.say (one.val % 2 == 1) >>= fun _ => Speaking.await () >>= fun two => pure (one, two)

/-- The private bit is true. -/
def answered : QueryImpl privateBit Option := ⟨fun _ => some true⟩

/-- A source that gives three everywhere. -/
def constant : Path Bool Unit Quarter → (type : Unit) → Option (Quarter type) :=
  fun _ _ => some 3

/-- What the speaker says at that source. -/
def wire : Path Bool Unit Quarter := [.heard true, .coin () 3, .heard true, .coin () 3]

example : Speaking.said answered constant talk [] = some ((3, 3), wire) := rfl

/-- A source that gives three at the two places of `wire` where a coin is drawn, and nothing
anywhere else. -/
def byPlace : Path Bool Unit Quarter → (type : Unit) → Option (Quarter type)
  | [.heard true], _ => some 3
  | [.heard true, .coin () 3, .heard true], _ => some 3
  | _, _ => none

/-- The two sources give the same coin at every place of `wire` where a coin is drawn. -/
theorem same_along (more : Path Bool Unit Quarter) (type : Unit) (value : Fin 4)
    (rest : Path Bool Unit Quarter) (split : wire = [] ++ more ++ .coin type value :: rest) :
    byPlace ([] ++ more) type = constant ([] ++ more) type := by
  rcases more with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, more⟩⟩⟩⟩
  all_goals first
    | (cases split; rfl)
    | (cases split)
    | (simp [wire] at split)

-- The run at the second source is the run at the first.
example : Speaking.said answered byPlace talk [] = some ((3, 3), wire) :=
  Speaking.said_congr answered byPlace constant talk [] rfl same_along

-- Evaluated, it is.
example : Speaking.said answered byPlace talk [] = some ((3, 3), wire) := rfl

/-- A source that gives two at the first place and three everywhere else. -/
def otherwise : Path Bool Unit Quarter → (type : Unit) → Option (Quarter type)
  | [.heard true], _ => some 2
  | _, _ => some 3

-- The control: another coin at a place of the path, and the run is another, with another bit
-- said after it.
example : Speaking.said answered otherwise talk [] =
    some ((2, 3), [.heard true, .coin () 2, .heard false, .coin () 3]) := rfl

-- The path of a run extends the path it starts from.
example : ∃ after, ([.heard false, .heard true, .coin () 3, .heard true, .coin () 3] :
    Path Bool Unit Quarter) = [.heard false] ++ after :=
  Speaking.said_extends answered constant talk [.heard false] (out := ((3, 3), _)) rfl

-- A function over the result goes through the run.
example : Speaking.said answered constant (Prod.fst <$> talk) [] = some (3, wire) :=
  (Speaking.said_map answered constant Prod.fst talk []).trans rfl

-- A coin of the path through a map is a coin of the path, at the place that maps to its place.
example : ∃ before after, wire = before ++ .coin () 3 :: after ∧
    Path.mapHeard Bool.toNat before = [.heard 1, .coin () 3, .heard 1] ∧
      Path.mapHeard Bool.toNat after = [] :=
  Path.mapHeard_split Bool.toNat wire [.heard 1, .coin () 3, .heard 1] () 3 [] rfl

-- The map keeps the coins since the last value heard.
example : Path.coinsSince (Path.mapHeard Bool.toNat wire) = 1 :=
  (Path.coinsSince_mapHeard Bool.toNat wire).trans rfl

end DemonstrandumTests.Theory.Speaking.Along
