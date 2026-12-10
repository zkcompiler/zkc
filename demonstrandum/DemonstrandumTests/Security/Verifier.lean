module

import Demonstrandum.Security.Spec.Verifier

/-! The hearing process of a verifier's program, on programs written by hand over the core
operations: a value is heard and read at the type of the program's node, a coin is said at
the node's type, and any other node is a rejection. -/

namespace DemonstrandumTests.Security.Verifier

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
def stands : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Bool × Bool × Bool) →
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

/-- A verifier that samples of its own before it hears. -/
def sampling : Process I (Bool × Bool × Bool) := do
  let own : Bool ← perform (sample I)
  let first : Bool ← perform (hear I)
  pure (own, first, first)

-- A node that neither hears nor says a coin is a rejection.
example : stands I (hearingOf I (sampling I)) [] = .rejects := rfl

end DemonstrandumTests.Security.Verifier
