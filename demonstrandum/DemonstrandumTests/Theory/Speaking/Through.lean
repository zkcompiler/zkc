module

public import Demonstrandum.Theory.Speaking.Through

/-!
A speaker carried to another wire and other own operations, at a small instance.

A prover with a private bit asks it, says it and awaits a coin of four values, which it returns
(`secret`). Carried to a wire of numbers, with its bit asked as a computation over a number of
its own, whether the number is odd (`carried`), it says one where the number is seven: the run
is evaluated, and it is the run at the first wire with the path through the map, at every draw
of coins (`Speaking.said_through`). The controls: a draw that reads the path sees the path of
numbers, so the law's draw at the first wire reads through the map; and where the number is not
answered the run does not return.

Values said in order extend the path by the values, as heard; and a run from a path is the run
from the rest with the front put before, at a draw that reads the whole path
(`Speaking.said_shift`), at a draw that gives the length of the path.
-/

namespace DemonstrandumTests.Theory.Speaking.Through

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-- The prover's own operation at the first wire: a private bit. -/
@[reducible] def privateBit : OracleSpec.{0, 0} Unit := fun _ => Bool

/-- The prover's own operation at the second wire: a private number. -/
@[reducible] def privateNumber : OracleSpec.{0, 0} Unit := fun _ => Nat

/-- A coin of four values. -/
abbrev Quarter : Unit → Type := fun _ => Fin 4

/-- The prover asks its private bit, says it and awaits a coin, which it returns. -/
def secret : Speaking privateBit Bool Quarter (Fin 4) :=
  Speaking.asking (liftM (privateBit.query ())) >>= fun value =>
    Speaking.say value >>= fun _ => Speaking.await ()

/-- The bit as a computation over the number: whether the number is odd. -/
def parity : QueryImpl privateBit (OracleComp privateNumber) :=
  ⟨fun _ => (fun number => number % 2 == 1) <$> liftM (privateNumber.query ())⟩

/-- The prover carried to a wire of numbers, its bit asked of the number. -/
def carried : Speaking privateNumber Nat Quarter (Fin 4) :=
  simulateQ (Speaking.through Bool.toNat parity) secret

/-- The number is seven. -/
def seven : QueryImpl privateNumber Option := ⟨fun _ => some 7⟩

-- The carried prover says one, hears the coin and returns it.
example : Speaking.said seven (fun _ _ => some 2) carried [] =
    some (2, [.heard 1, .coin () 2]) := rfl

-- At the first wire, with the bit answered as the computation over the number answers, the
-- prover says true: the carried run is that run with its path through the map.
example : Speaking.said (m := Option) ⟨fun asked => simulateQ seven (parity asked)⟩
    (fun _ _ => some 2) secret [] = some (2, [.heard true, .coin () 2]) := rfl

example (draw : Path Nat Unit Quarter → (type : Unit) → Option (Quarter type)) :
    Speaking.said seven draw carried [] =
      (fun out => (out.1, Path.mapHeard Bool.toNat out.2)) <$>
        Speaking.said (m := Option) ⟨fun asked => simulateQ seven (parity asked)⟩
          (fun path => draw (Path.mapHeard Bool.toNat path)) secret [] :=
  Speaking.said_through Bool.toNat parity seven draw secret []

/-- A draw that reads the path: the number last heard, as a coin. -/
def echo : Path Nat Unit Quarter → (type : Unit) → Option (Quarter type)
  | [.heard number], _ => some ⟨number % 4, Nat.mod_lt _ (by decide)⟩
  | _, _ => none

-- The control of the draw: the carried prover's coin is drawn at the path of numbers.
example : Speaking.said seven echo carried [] = some (1, [.heard 1, .coin () 1]) := rfl

-- The control of the own operation: where the number is not answered, the run does not return.
example : Speaking.said (m := Option) (⟨fun _ => none⟩ : QueryImpl privateNumber Option)
    (fun _ _ => some 2) carried [] = none := rfl

/-! ## Values said in order, and a run from a path -/

-- Values said in order extend the path.
example : Speaking.said seven (fun _ _ => some 2)
    (Speaking.sayAll [3, 4] : Speaking privateNumber Nat Quarter Unit) [.heard 9] =
      some ((), [.heard 9, .heard 3, .heard 4]) :=
  Speaking.said_sayAll_alone seven _ [3, 4] [.heard 9]

/-- A draw that gives the length of the path. -/
def byLength : Path Nat Unit Quarter → (type : Unit) → Option (Quarter type) :=
  fun path _ => some ⟨path.length % 4, Nat.mod_lt _ (by decide)⟩

-- From a path of two values, the carried prover's coin is drawn at the path of three; from no
-- path, at a draw that reads two values more, the same coin: the run from the rest with the
-- front put before.
example : Speaking.said seven byLength carried [.heard 5, .heard 6] =
    some (3, [.heard 5, .heard 6, .heard 1, .coin () 3]) := rfl

example : Speaking.said seven byLength carried ([.heard 5, .heard 6] ++ []) =
    (fun out => (out.1, [.heard 5, .heard 6] ++ out.2)) <$>
      Speaking.said seven (fun path => byLength ([.heard 5, .heard 6] ++ path)) carried [] :=
  Speaking.said_shift seven byLength carried [.heard 5, .heard 6] []

end

end DemonstrandumTests.Theory.Speaking.Through
