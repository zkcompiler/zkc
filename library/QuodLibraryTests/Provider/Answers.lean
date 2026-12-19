module

public import QuodLibraryTests.Tree.Provider
public import QuodLibrary.Provider.Answers

/-!
# The law of the provider's answers, at the tree

The instances of `QuodLibrary.Provider.queryBody_answers` at the library of the tree's test
(`L`), at the tree's commitment of one byte and the pair: the comparison of two commitments is
the tree's, with its law from the installation (`lawInstalled`). The typed state holds two
handles of the root 7, the first opened at the position 0 twice and the second at 1 and at 0, as
the run of the answers in the tree's test does. The interpreter at the query's body replies the
state with the first opening of the first handle at the position 0, and with the second
handle's opening at the position 1, through either handle; with one handle made it rejects at
the name that holds no commitment and at a position that no opening holds, and at a name past
the bound it rejects. The written type of the test's state evaluates to the type of these typed
states.

The control of the comparison: at a comparison that never agrees, the lookup of the same state
finds nothing, so the answer is read through the law of the function that compares. The law at
a share of a commitment is instantiated at the tree's share at the table of the two services
(`lawTable`), at every typed state.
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

/-- The tree's comparison of two digests. -/
@[expose] def agree (left right : El L.carrier (digestType 1)) : Bool :=
  decide (bytesOf left = bytesOf right)

/-- The query's body at the tree's commitment and the pair, two handles of two openings. -/
abbrev body : Body :=
  queryBody (digest 1) (openedType 1 .nat 1) (same 1).key .nat 2 2 2 (pairState 2 2)

/-- The law at the body: the reply by the typed lookup. -/
theorem body_answers (env : Environment L)
    (state : El L.carrier (stateG (digestType 1) .nat siblings 2 2)) (name : Nat)
    (asked : Fin 2) :
    evalBody L env [] body [] [.nat asked.val, .handle pair.key [] [] name,
        encode L.carrier _ state] =
      replied (encode L.carrier _ state) (stateAnswer agree state name asked.val) :=
  queryBody_answers agree env [] [] (same 1).key lawInstalled.same (digest 1) (digest_eval 1) _
    .nat 2 asked _ state pair.key [] [] name

-- Through the second handle at the position 0: the first handle with its root holds the
-- position, and its first opening there answers.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 0, .handle pair.key [] [] 1,
        encode L.carrier _ twoHandles] =
      pure (.tuple [encode L.carrier _ twoHandles, .nat 10]) :=
  body_answers env twoHandles 1 0

-- The same answer through the first handle, whose root is the same.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 0, .handle pair.key [] [] 0,
        encode L.carrier _ twoHandles] =
      pure (.tuple [encode L.carrier _ twoHandles, .nat 10]) :=
  body_answers env twoHandles 0 0

-- At the position 1, only the second handle's openings hold it, through either handle.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 1, .handle pair.key [] [] 0,
        encode L.carrier _ twoHandles] =
      pure (.tuple [encode L.carrier _ twoHandles, .nat 21]) :=
  body_answers env twoHandles 0 1

example (env : Environment L) :
    evalBody L env [] body [] [.nat 1, .handle pair.key [] [] 1,
        encode L.carrier _ twoHandles] =
      pure (.tuple [encode L.carrier _ twoHandles, .nat 21]) :=
  body_answers env twoHandles 1 1

-- Refused: no opening of the root holds the position 1.
example (env : Environment L) :
    evalBody L env [] body [] [.nat 1, .handle pair.key [] [] 0,
        encode L.carrier _ oneHandle] = exit .reject :=
  body_answers env oneHandle 0 1

-- Refused: the name 1 holds no commitment.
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

-- The control of the comparison: at one that never agrees, the lookup of the same state finds
-- nothing where the tree's comparison finds the item.
example : stateAnswer agree twoHandles 1 0 = some (10 : Nat) ∧
    stateAnswer (fun _ _ => false) twoHandles 1 0 = none := ⟨rfl, rfl⟩

-- The written type of the state of the tree's test evaluates to the type of the typed states.
example : (pairState 2 2).eval [] [] [] = stateG (digestType 1) .nat siblings 2 2 :=
  providerState_eval (digest 1) (openedType 1 .nat 1) (digest_eval 1)
    (openedType_eval 1 .nat 1) 2 2 [] [] []

/-- The tree's share at the table of the two services, at the pair. -/
noncomputable def pairShare :=
  treeShare lawTable lawInstalled lawLeaf lawNode rfl 0 pair .nat 2 (by decide) (by decide)
    nat_readsBack

-- The law at the tree's share: two commitments agree as they read as the same digest.
example (env : Environment L)
    (state : El L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 2 2))
    (name : Nat) (asked : Fin 2) :
    evalBody L env [] body [] [.nat asked.val, .handle pair.key [] [] name,
        encode L.carrier _ state] =
      replied (encode L.carrier _ state) (stateAnswer pairShare.agree state name asked.val) :=
  pairShare.queryBody_answers env [] [] .nat 2 2 2 asked (pairState 2 2) state pair.key [] [] name

-- The written type of the state over the tree's code evaluates to the type of the typed state
-- at the share's ground types.
example : (pairState 2 2).eval [] [] [] =
    stateG pairShare.comG pairShare.itemG pairShare.more 2 2 :=
  pairShare.providerState_eval 2 2 [] [] []

end

end QuodLibraryTests.Provider.Answers
