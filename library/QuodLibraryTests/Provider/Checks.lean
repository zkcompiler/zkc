module

public import QuodLibraryTests.Provider.Receipt
public import QuodLibrary.Provider.Checks

/-!
# The law of the provider's checks at the tree's library

The instances of `QuodLibrary.Provider.checkedAfter_run` at the library of the tree's test
(`L`), at the tree's commitment of one byte and the pair, with two handles of two openings, in
an environment whose second slot gives one truth value at every call. At the state of two
handles of the root 7, each of two openings, the walk is the check of the four openings against
the root, handle after handle and opening after opening, at every typed check; at two handles
of two roots, each handle's openings are checked against its own root. Where every check passes
the run gives the decision's output, and where every check fails it rejects.

The controls: at the state of no handle nothing is checked, so the run gives the output even
where every check fails, and at the state of one handle the slot not made is passed over; at
the state after a receipt, a handle made with no openings, the run rejects even where every
check passes.

The law at a share of a commitment is instantiated at the tree's share, in the environment that
the verdict after the hearing builds of the decision under the provider and the commitment's
check, at every typed state.
-/

namespace QuodLibraryTests.Provider.Checks

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Answers
open QuodLibraryTests.Provider.Receipt OracleSpec OracleComp

public section

/-- An environment whose second slot gives one truth value at every call. -/
@[expose] def constant (verdict : Bool) : Environment L :=
  ⟨[], [fun _ _ => exit .fault, fun _ _ => pure (.bool verdict)], []⟩

/-- The code that follows a decision of a natural, at the tree's commitment. -/
abbrev after (decided : Val L.carrier) : Code (Val L.carrier) :=
  checkedAfter .nat (digest 1) (openedType 1 .nat 1) [] 2 2 decided

/-- The law in that environment: the walk at the truth value, and then the output. -/
theorem after_run (verdict : Bool) (result : Val L.carrier) (state : State) :
    (after (.tuple [result, encode L.carrier _ state])).run L (constant verdict) [] [] =
      stateChecks (fun _ _ => pure verdict) state >>= fun _ => pure result :=
  checkedAfter_run (fun _ _ => pure verdict) (constant verdict) [] [] [] _ rfl (fun _ => rfl)
    (fun _ _ => (map_pure _ _).symm) [] _ _ _ result state

/-- At two handles of the root 7, the walk is the check of the four openings against the root,
handle after handle and opening after opening, at every typed check. -/
theorem walk_two (checks : El L.carrier (digestType 1) → El L.carrier (openedG .nat siblings) →
      Process L Bool) :
    stateChecks checks Answers.twoHandles =
      [[opened 0 10, opened 0 11], [opened 1 21, opened 0 20]].forM fun openings =>
        openings.forM (passes checks (root 7)) := rfl

/-- Two handles of two roots, 7 and 9, each of two openings. -/
@[expose] def twoRoots : State :=
  ((2 : Nat),
    (fun handle => if handle.val = 0 then writeOption (some (root 7))
      else writeOption (some (root 9))),
    (fun handle =>
      if handle.val = 0 then heard (opened 0 10) (opened 0 11)
      else heard (opened 1 21) (opened 0 20)), ())

-- At two handles of two roots, each handle's openings are checked against its own root.
example (checks : El L.carrier (digestType 1) → El L.carrier (openedG .nat siblings) →
      Process L Bool) :
    stateChecks checks twoRoots =
      [(root 7, [opened 0 10, opened 0 11]), (root 9, [opened 1 21, opened 0 20])].forM
        fun entry => entry.2.forM (passes checks entry.1) := rfl

-- Where every check passes the run gives the output, and where every check fails it rejects.
example : (after (.tuple [.nat 5, encode L.carrier _ Answers.twoHandles])).run L
    (constant true) [] [] = pure (.nat 5) :=
  after_run true _ _

example : (after (.tuple [.nat 5, encode L.carrier _ Answers.twoHandles])).run L
    (constant false) [] [] = exit .reject := by
  rw [after_run, walk_two]
  simp [passes, exit_bind, map_eq_bind_pure_comp]

-- Controls. At no handle nothing is checked: the output even where every check fails.
example : (after (.tuple [.nat 5, encode L.carrier _ started])).run L (constant false) [] [] =
    pure (.nat 5) :=
  after_run false _ _

-- At one handle the slot not made is passed over: the walk is the check of the handle's two
-- openings.
example (checks : El L.carrier (digestType 1) → El L.carrier (openedG .nat siblings) →
      Process L Bool) :
    stateChecks checks Answers.oneHandle =
      [[opened 0 10, opened 0 11], []].forM fun openings =>
        openings.forM (passes checks (root 7)) := rfl

-- A handle made with no openings is a rejection, even where every check passes.
example : (after (.tuple [.nat 5, encode L.carrier _ afterOne])).run L (constant true) [] [] =
    exit .reject := by
  refine (after_run true _ _).trans ?_
  show (exit Ending.reject >>= _) >>= _ = _
  rw [exit_bind, exit_bind]

-- The law at the tree's share, in the environment that the verdict after the hearing builds of
-- a decision under the provider and the commitment's check: neither has a leading natural, so
-- its slots are their meanings at no natural, at every list of naturals of the run.
example (deciding : Resolved) (naturals : List Nat) (result : Val L.carrier)
    (state : El L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 1 2)) :
    (checkedAfter .nat pairCode.com pairCode.opening pairCode.statics 1 2
        (.tuple [result, encode L.carrier _ state])).run L
        ⟨[], meanings L [] [(deciding, []), (pairCode.check, [])], packageMeanings L [] []⟩
        naturals [] =
      stateChecks pairShare.checks state >>= fun _ => pure result :=
  pairShare.checkedAfter_run _ naturals [] (checkSlot L [] (deciding, []) pairCode.check) .nat
    1 2 result state

end

end QuodLibraryTests.Provider.Checks
