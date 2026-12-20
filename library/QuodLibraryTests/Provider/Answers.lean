module

public import QuodLibraryTests.Tree.Provider
public import QuodLibrary.Provider.Answers

/-!
# The law of the provider's answers, at the tree

The instances of `QuodLibrary.Provider.queryBody_answers` at the library of the tree's test
(`L`), at the tree's opening of one byte and the pair. The typed state holds two handles of the
root 7, the first opened at the position 0 twice and the second at 1 and at 0, as the run of
the answers in the tree's test does. The interpreter at the query's body replies the state with
the first opening at the handle's own name that holds the position: at the position 0 the
first handle's first opening through the first and the second handle's through the second; at
the position 1 the second handle's opening through the second, and a rejection through the
first, whose openings do not hold it. With one handle made it rejects at the name that holds no
opening and at a position that no opening holds, and at a name past the bound it rejects.

The control of the name: the two handles hold one root, and the lookup through each answers
differently, so the answer is read at the name and not at the commitment. The tree's share at
the table of the two services (`lawTable`) is defined here (`pairShare`), for the tests of the
laws at a share.
-/

namespace QuodLibraryTests.Provider.Answers

open Quod.Datum Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider

public section

/-- What the tree's opening adds: the siblings, one at the pair. -/
abbrev siblings : List GroundTy := [.sequence 1 fun _ => digestType 1]

/-- A digest of one byte. -/
@[expose] def root (byte : Fin 256) : El L.carrier (digestType 1) := fun _ => byte

/-- An opening of a position with an item, and one sibling. -/
@[expose] def opened (position item : Nat) : El L.carrier (openedG .nat siblings) :=
  (position, item, (fun _ => root 0), ())

/-- Two openings as the openings of a handle. -/
@[expose] def heard (first second : El L.carrier (openedG .nat siblings)) :
    El L.carrier (optionOf (.sequence 2 fun _ => openedG .nat siblings)) :=
  writeOption (some fun position => if position.val = 0 then first else second)

/-- Two handles of the root 7: the first opened at the position 0 twice, the second at 1 and
at 0. -/
@[expose] def twoHandles : El L.carrier (stateG (digestType 1) .nat siblings 2 2) :=
  ((2 : Nat), (fun _ => writeOption (some (root 7))),
    (fun handle =>
      if handle.val = 0 then heard (opened 0 10) (opened 0 11)
      else heard (opened 1 21) (opened 0 20)), ())

/-- One handle of the root 7, opened at the position 0 twice, and no second handle. -/
@[expose] def oneHandle : El L.carrier (stateG (digestType 1) .nat siblings 2 2) :=
  ((1 : Nat),
    (fun handle => if handle.val = 0 then writeOption (some (root 7)) else writeOption none),
    (fun handle =>
      if handle.val = 0 then heard (opened 0 10) (opened 0 11) else writeOption none), ())

-- The typed states are the states that the answers of the tree's test were run at.
example : encode L.carrier _ twoHandles = QuodLibraryTests.Tree.Provider.twoHandles := rfl
example : encode L.carrier _ oneHandle = QuodLibraryTests.Tree.Provider.oneHandle := rfl

/-- The query's body at the tree's opening and the pair, two handles of two openings. -/
abbrev body : Body :=
  queryBody (openedType 1 .nat 1) .nat 2 2 2 (pairState 2 2)

/-- The law at the body: the reply by the typed lookup. -/
theorem body_answers (env : Environment L)
    (state : El L.carrier (stateG (digestType 1) .nat siblings 2 2)) (name : Nat)
    (asked : Fin 2) :
    evalBody L env [] body [] [.nat asked.val, .handle pair.key [] [] name,
        encode L.carrier _ state] =
      replied (encode L.carrier _ state) (stateAnswer state name asked.val) :=
  queryBody_answers env [] [] (openedType 1 .nat 1) (fun _ _ _ => rfl) .nat 2 asked _ state
    pair.key [] [] name

-- Through the second handle at the position 0: its own opening there answers, though the first
-- handle, of the same root, holds the position first with another item.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 0, .handle pair.key [] [] 1,
        encode L.carrier _ twoHandles] =
      pure (.tuple [encode L.carrier _ twoHandles, .nat 20]) :=
  body_answers env twoHandles 1 0

-- Through the first handle, the first of its two openings at the position.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 0, .handle pair.key [] [] 0,
        encode L.carrier _ twoHandles] =
      pure (.tuple [encode L.carrier _ twoHandles, .nat 10]) :=
  body_answers env twoHandles 0 0

-- At the position 1, only the second handle's openings hold it: a rejection through the first,
-- of the same root, and the item through the second.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 1, .handle pair.key [] [] 0,
        encode L.carrier _ twoHandles] = exit .reject :=
  body_answers env twoHandles 0 1

example (env : Environment L) :
    evalBody L env [] body [] [.nat 1, .handle pair.key [] [] 1,
        encode L.carrier _ twoHandles] =
      pure (.tuple [encode L.carrier _ twoHandles, .nat 21]) :=
  body_answers env twoHandles 1 1

-- Refused: no opening at the name holds the position 1.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 1, .handle pair.key [] [] 0,
        encode L.carrier _ oneHandle] = exit .reject :=
  body_answers env oneHandle 0 1

-- Refused: the name 1 holds no opening.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 0, .handle pair.key [] [] 1,
        encode L.carrier _ oneHandle] = exit .reject :=
  body_answers env oneHandle 1 0

-- Refused: a name past the bound, at every state.
example (env : Environment L)
    (state : El L.carrier (stateG (digestType 1) .nat siblings 2 2)) :
    evalBody L env [] body [] [.nat 0, .handle pair.key [] [] 2, encode L.carrier _ state] =
      exit .reject :=
  body_answers env state 2 0

-- The control of the name: the two handles hold one root, and the lookup at each name answers
-- from that name's openings alone.
example : stateAnswer twoHandles 0 0 = some (10 : Nat) ∧
    stateAnswer twoHandles 1 0 = some (20 : Nat) ∧
    stateAnswer twoHandles 0 1 = none ∧
    stateAnswer twoHandles 1 1 = some (21 : Nat) := ⟨rfl, rfl, rfl, rfl⟩

/-- The tree's share at the table of the two services, at the pair. -/
noncomputable def pairShare :=
  treeShare lawTable lawInstalled lawLeaf lawNode rfl 0 pair .nat 2 (by decide) (by decide)
    nat_readsBack

end

end QuodLibraryTests.Provider.Answers
