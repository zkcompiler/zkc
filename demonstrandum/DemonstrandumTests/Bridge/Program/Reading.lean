module

import Demonstrandum.Bridge.Program.Reading

/-! The hearing process of a verifier's program, on programs written by hand over the core
operations: a value is heard and read at the type of the program's node, a coin is said at
the node's type, and every end with no result is a rejection: the program's rejection, a stop,
and any other node. The readings are maps of monads. -/

namespace DemonstrandumTests.Bridge.Program.Reading

open Demonstrandum Quod.Datum

/-- The core operations are in scope of every vocabulary: an empty one is enough here. -/
abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

def hear : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩
def draw : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩
def sample : Operation I := ⟨Core.sample, [], [.bool], rfl, ()⟩

/-- The verifier hears, draws its coin and says it, and hears the answer: its view. -/
def verifier : Process I (Bool × Bool × Bool) := do
  let first : Bool ← perform (hear I)
  let coin : Bool ← perform (draw I)
  let second : Bool ← perform (hear I)
  pure (first, coin, second)

/-- How a hearing process stands. -/
inductive Stands where
  | done (view : Bool × Bool × Bool)
  | rejects
  | hears
  | says (type : GroundTy)

/-- How a hearing process stands after the values heard and the bits said as coins, in
order; a rejection where they are no steps of it. -/
def stands : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)
    (Bool × Bool × Bool) →
    List (Val I.carrier ⊕ Bool) → Stands
  | .done view, [] => .done view
  | .reject, [] => .rejects
  | .hear _, [] => .hears
  | .coin type _, [] => .says type.val
  | .hear next, .inl message :: rest => stands (next message) rest
  | .coin ⟨.bool, _⟩ next, .inr value :: rest => stands (next value) rest
  | _, _ :: _ => .rejects

-- The program hears a value, says a coin of the node's type, hears a value and has its view.
example : stands I (hearingOf I (verifier I)) [] = .hears := rfl

example : stands I (hearingOf I (verifier I)) [.inl (.bool true)] = .says .bool := rfl

example : stands I (hearingOf I (verifier I)) [.inl (.bool true), .inr false, .inl (.bool true)] =
    .done (true, false, true) := rfl

-- A heard value that does not read at the node's type is a rejection.
example : stands I (hearingOf I (verifier I)) [.inl (.nat 3)] = .rejects := rfl

-- A program is followed along a path by comparing the types of its coins, which is computed:
-- a path with a coin of the node's type is a path of the program, and one with a coin of
-- another type is not.
example : ((hearingOf I (verifier I)).advance
      [.heard (.bool true), .coin ⟨.bool, rfl⟩ false, .heard (.bool true)]).map (stands I · []) =
    some (.done (true, false, true)) := rfl

example : ((hearingOf I (verifier I)).advance
      [.heard (.bool true), .coin ⟨.bounded 2, rfl⟩ (0 : Fin 2)]).isSome = false := rfl

/-- A verifier that samples of its own before it hears. -/
def sampling : Process I (Bool × Bool × Bool) := do
  let own : Bool ← perform (sample I)
  let first : Bool ← perform (hear I)
  pure (own, first, first)

-- A node that neither hears nor says a coin is a rejection, and so is a stop.
example : stands I (hearingOf I (sampling I)) [] = .rejects := rfl

example : stands I (hearingOf I (exit .stop : Process I (Bool × Bool × Bool))) [] = .rejects :=
  rfl

-- The program's rejection is a rejection.
example : stands I (hearingOf I (exit .reject : Process I (Bool × Bool × Bool))) [] = .rejects :=
  rfl

-- The hearing of a bind is the bind of the hearings.
example : hearingOf I (perform (hear I) >>= fun (first : Bool) => pure (first, first, first)) =
    (hearingOf I (perform (hear I))).bind fun (first : Bool) => .done (first, first, first) :=
  hearingOfBy_bind _ _ _

-- A decision: a process that asks nothing gives its value, and every end with no value fails.
example : decidingOf I (pure (true, true, true) : Process I (Bool × Bool × Bool)) =
    pure (true, true, true) := rfl
example : decidingOf I (exit .stop : Process I Bool) = failure := decidingOf_exit .stop
example : decidingOf I (perform (hear I)) = failure :=
  decidingAt_of_not_query I (hear I) (fun reply => pure reply) rfl

end DemonstrandumTests.Bridge.Program.Reading
