module

meta import Demonstrandum.Semantics.Spec.Answered
meta import Demonstrandum.Semantics.Spec.Eval
meta import DemonstrandumTests.Support.Sources

/-!
# Many rounds that perform no operation

The stack of a program has nothing of a round that performs no operation, so it does not bound the
number of these rounds. The number here is above that of the calls that fill the stack which Lean
gives a thread by itself. So a program that keeps one call of each round cannot run the tests: Lean
ends with the words `deep recursion was detected`, and the build with it. It then writes a line for
each call on its stack, more than a million, and names no line of this module.
-/

namespace DemonstrandumTests.Semantics.Turns

open Demonstrandum Quod.Datum

meta section

/-- The value of a statement at a natural and at values in scope, where no operation is answered. -/
def value (statement : Statement) (count : Nat)
    (values : List (Val Sources.interpretation.carrier)) :
    Option (Val Sources.interpretation.carrier) :=
  match (evalStatement Sources.interpretation ⟨[], [], []⟩ [count] statement [] values).answered
      fun _ => none with
  | some (.ok value) => some value
  | _ => none

/-- The number of the items that a loop gives, of as many rounds. Each round gives the value that
stands beside the initial one, and computes nothing. -/
def looped (count : Nat) : Option Nat :=
  match value (.loop .bool (.parameter 0) .bool 0 [] .bool (.mk [] 2)) count
      [.bool true, .tuple [.bool false, .bool true]] with
  | some (.tuple [.bool false, .sequence items]) => some items.size
  | _ => none

/-- The state after a search of as many rounds, of which none ends it. -/
def searched (count : Nat) : Option Bool :=
  match value (.search .bool (.parameter 0) .bool 0 [] .bool (.mk [] 2)) count
      [.bool true, .inject 0 (.bool false)] with
  | some (.inject 0 (.bool last)) => some last
  | _ => none

#guard looped (2 ^ 21) = some (2 ^ 21)
#guard searched (2 ^ 21) = some false

/-- The state after the turns of as many rounds, each of which counts on from its state. -/
def counted (count : Nat) : Option Nat :=
  match OracleComp.toFreeM (turns (I := Sources.interpretation) (ρ := Empty)
      (fun _ state => pure (.inl (state + 1))) count 0 0) with
  | .pure (.inl last) => some last
  | _ => none

/- The turns go from round to round by a call of the function itself, and nothing is left to do
after it. -/
#guard counted (2 ^ 21) = some (2 ^ 21)

end

end DemonstrandumTests.Semantics.Turns
