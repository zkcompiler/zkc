module

import Demonstrandum.Source.Law.Inside.Linked

/-!
A loop that reads sequences: what its items are at a round (`Law.itemsOf`), the scope that a round
runs at (`Law.Whole.rounds`), and which loops the check of the nodes takes (`Law.built`).

Controls. The check refuses a loop that reads a sequence which the group holds, alone, with another
role or as everyone does, and one that is not in scope. In a loop in a loop it refuses one that
reads what everyone holds, where that stands behind the items of the loop around it.
-/

namespace DemonstrandumTests.Source.Law.Follows.LoopReading

open Demonstrandum Demonstrandum.Source Demonstrandum.Source.Law Quod Quod.Datum

section Items

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}
  (first second third : Val I.carrier)

/-- The item of a sequence at the round. -/
example : itemsOf [first, .sequence #[second, third]] [1] 1 = [third] := rfl

/-- Of two sequences, in the order in which they are read. -/
example : itemsOf [.sequence #[first], .sequence #[second]] [1, 0] 0 = [second, first] := rfl

/-- At a value that is no sequence, the empty tuple: so it stands for a role's own sequence. -/
example : itemsOf (I := I) [.tuple []] [0] 0 = [.tuple []] := rfl

/-- Past the end of the sequence, the empty tuple. -/
example : itemsOf [.sequence #[first]] [0] 1 = [.tuple []] := rfl

/-- At a position that the scope does not have, the empty tuple. -/
example : itemsOf [.sequence #[first]] [1] 0 = [.tuple []] := rfl

/-- Where nothing is read, nothing. -/
example (scope : List (Val I.carrier)) (round : Nat) : itemsOf scope [] round = [] := rfl

end Items

section Scope

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Message Kept : Type}

/-- **The scope of a round**: the carried value first, then the items, the last read first, then the
loop's values, as a view has them (`Local.run`) and as typing counts them (`Joint.enterLoop`). The
body here yields those of its values that stand before the loop's; the sequence of the rounds'
fields stands before them, the last first. -/
example (carried first second : Val I.carrier) (kept : Kept) :
    Whole.rounds (Message := Message) (fun _ scope => .done ⟨scope, True, []⟩) 1 [0, 1]
        (fun _ => [carried]) (fun last => last.1.take 3)
        ([.sequence #[first], .sequence #[second]], kept) =
      .done ⟨(.sequence #[.tuple []] :: [carried, second, first].reverse ++
        [.sequence #[first], .sequence #[second]], kept), True ∧ True,
          [.sequence #[.tuple []]]⟩ := rfl

end Scope

section Check

/-- Whether the check takes a loop of one round that reads the one value in scope, for a group that
is role 1, where the value is held so. -/
def takesReading (holders : List Holders) : Bool :=
  built (fun _ _ => false) (· == 1) holders
    (.node (.loop (.literal 1) [] [0] (.mk [] [])) [⟨.everyone, .tuple []⟩] [] [.mk [] []])

/-- A sequence that another role alone holds is in neither view. -/
example : takesReading [.roles [0]] = true := by decide

/-- **Control**: a loop that reads a sequence which the group holds is refused. -/
example : takesReading [.roles [1]] = false := by decide

/-- **Control**: and one that the group holds with another role. -/
example : takesReading [.roles [0, 1]] = false := by decide

/-- **Control**: and one that everyone holds, which the view of no role reads too. -/
example : takesReading [.everyone] = false := by decide

/-- **Control**: and one that is not in scope. -/
example : takesReading [] = false := by decide

/-- Whether the check takes a loop in a loop, where the inner one reads the value at a position: the
item of the outer one is at 0, and what the outer one reads at 1. -/
def takesNested (holders : List Holders) (position : Nat) : Bool :=
  built (fun _ _ => false) (· == 1) holders
    (.node (.loop (.literal 1) [] [0] (.mk [] [])) [⟨.everyone, .tuple []⟩] []
      [.mk [.node (.loop (.literal 1) [] [position] (.mk [] [])) [⟨.everyone, .tuple []⟩] []
        [.mk [] []]] []])

/-- The item of a sequence is held by who holds the sequence. -/
example : takesNested [.roles [0]] 0 = true := by decide

/-- What stands around a loop stands behind the items: here at 1 the sequence, and at 2 a value that
everyone holds. -/
example : takesNested [.roles [0], .everyone] 1 = true ∧
    takesNested [.roles [0], .everyone] 2 = false := by decide

end Check

end DemonstrandumTests.Source.Law.Follows.LoopReading
