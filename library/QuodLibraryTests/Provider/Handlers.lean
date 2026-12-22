module

public import QuodLibraryTests.Provider.Receipt
public import QuodLibrary.Provider.Handlers

/-!
# The provider's receipt and answers as handlers on typed states, at the tree

The instances of `QuodLibrary.Provider.receiptSimulates` and `answersSimulates` at the library
of the tree's test (`L`), at the tree's commitment of one byte and the pair, with two handles of
two openings. Both packages are installed in the library, and every program run under either,
from a typed state written, is the program run under the handler on typed states.
The typed receipt's states are the typed states that count their handles (`Tallied`): the state
of no handle and the states after one receipt and after two are such states.

The nodes of the pair: its receipt replies a handle of the pair's label and its query a natural.
At the receipt's node the typed receipt hears a root and gives the handle 0 from the state of no
handle and the handle 1 after one receipt, and rejects after two. At the query's node the typed
answers give the item of the first opening at the handle's name that holds the position, and
refuse a position that no opening at the name holds and a name past the bound.

The controls: the typed receipt passes the pair's query on with the state as it was; and of two
handles of one root the typed answers refuse through the first a position that only the
second's openings hold. The laws at a share of a commitment are instantiated at the tree's
share, at the packages that the tree's verifier in hand is built over, which are installed in the library.
-/

namespace QuodLibraryTests.Provider.Handlers

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Answers
open QuodLibraryTests.Provider.Receipt OracleSpec OracleComp

public section

/-- The pair is a kind of fixed vectors of two naturals. -/
theorem pairShaped : vectorKind? pair = some (.nat, 2) := by decide

/-- The library's vocabulary declares the pair. -/
theorem pairDeclared : joint.kind? pair.key = some pair := by decide +kernel

/-- The receipt's package at the tree's commitment and the pair, two handles of two openings. -/
abbrev receiptAt : Package :=
  receiptPackage [] [] [] 2 2 pair (digest 1) (openedType 1 .nat 1)

/-- The answers' package at the tree's commitment and the pair. -/
abbrev answersAt : Package :=
  answerPackage [] [] [] 2 2 pair (digest 1) (openedType 1 .nat 1) .nat 2

-- Both packages are installed in the library.
example : ∃ handler, evalPackage L ⟨[], [], []⟩ receiptAt [] [] = .ok handler :=
  evalPackage_installed _ (by decide +kernel) rfl rfl

example : ∃ handler, evalPackage L ⟨[], [], []⟩ answersAt [] [] = .ok handler :=
  evalPackage_installed _ (by decide +kernel) rfl rfl

/-- A typed state of the test that counts its handles. -/
abbrev Tallied : Type := {state : State // Counted state}

/-- The state of no handle, as a state that counts its handles. -/
@[expose] def atStart : Tallied := ⟨started, counted_start⟩

/-- The state after one receipt, as a state that counts its handles. -/
@[expose] def atOne : Tallied := ⟨afterOne, counted_start.received (by decide) _⟩

/-- The state after two receipts, as a state that counts its handles. -/
@[expose] def atTwo : Tallied :=
  ⟨afterTwo, (counted_start.received (by decide) _).received (by decide) _⟩

-- Every program under the answers' package, from a typed state written, is the program under
-- the typed answers.
example {α : Type}
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (PackageState L)}
    (installed : evalPackage L ⟨[], [], []⟩ answersAt [] [] = .ok handler)
    (program : Process L α) (state : State) :
    Prod.map id (fun state => (encode L.carrier _ state, [])) <$>
        (simulateQ (typedAnswers pair.key) program).run state =
      (simulateQ (underPackage L handler) program).run (encode L.carrier _ state, []) :=
  (answersSimulates _ (digest 1) [] [] [] pair (openedType 1 .nat 1) .nat 2 (fun _ _ _ => rfl)
    pairShaped installed).run program state

/-- The node of the pair's receipt. -/
@[expose] def receiveNode : Operation L := ⟨pair.operation .receive, [], [], by decide +kernel, ()⟩

/-- The node of the pair's query at the name of a handle and a position. -/
@[expose] def queryNode (name : Nat) (asked : Fin 2) : Operation L :=
  ⟨pair.operation .query, [], [], by decide +kernel, (⟨name⟩, asked, ())⟩

-- The receipt replies a handle of the pair's label, and the query a natural.
example : receiveNode.reply = .handle pair.key [] [] :=
  vectorReceive_reply (vectorShape pairShaped) pairDeclared receiveNode rfl

example (name : Nat) (asked : Fin 2) : (queryNode name asked).reply = .nat :=
  vectorQuery_reply (vectorShape pairShaped) pairDeclared (queryNode name asked) rfl

-- A natural reads at the query's reply type.
example (name : Nat) (asked : Fin 2) (answer : Nat) : ∃ reply,
    decode L.carrier (queryNode name asked).reply (encode L.carrier .nat answer) = some reply ∧
      encode L.carrier (queryNode name asked).reply reply = encode L.carrier .nat answer :=
  vectorQuery_reads (vectorShape pairShaped) pairDeclared rfl (queryNode name asked) rfl answer

-- The typed receipt at the node, from no handle: the handle 0 and the state after the receipt,
-- which counts its handles.
example : (typedReceipt pair.key (.inl receiveNode)).run atStart =
    hearAt L (digestType 1) fun heard =>
      pure (⟨0⟩, (⟨stateReceived started heard, counted_start.received (by decide) heard⟩ :
        Tallied)) := rfl

-- After one receipt: the handle 1.
example : (typedReceipt pair.key (.inl receiveNode)).run atOne =
    hearAt L (digestType 1) fun heard =>
      pure (⟨1⟩, (⟨stateReceived afterOne heard, atOne.property.received (by decide) heard⟩ :
        Tallied)) := rfl

-- After two: the root is heard and the receipt rejects.
example : (typedReceipt pair.key (.inl receiveNode)).run atTwo =
    hearAt L (digestType 1) fun _ => exit .reject := rfl

-- The control: the typed receipt passes the pair's query on, with the state as it was.
example (state : Tallied) :
    (typedReceipt (comG := digestType 1) pair.key (.inl (queryNode 0 0))).run state =
      (·, state) <$> perform (queryNode 0 0) := rfl

-- The typed answers at the query's node: through the second handle at the position 0, its own
-- opening there, and through the first handle the first of its openings there.
example : (typedAnswers pair.key (.inl (queryNode 1 0))).run Answers.twoHandles =
    pure ((20 : Nat), Answers.twoHandles) := rfl

example : (typedAnswers pair.key (.inl (queryNode 0 0))).run Answers.twoHandles =
    pure ((10 : Nat), Answers.twoHandles) := rfl

-- At the position 1, the second handle's openings hold it.
example : (typedAnswers pair.key (.inl (queryNode 1 1))).run Answers.twoHandles =
    pure ((21 : Nat), Answers.twoHandles) := rfl

-- Refused: no opening at the name holds the position 1.
example : (typedAnswers pair.key (.inl (queryNode 0 1))).run Answers.oneHandle =
    exit .reject := rfl

-- Refused: a name past the bound.
example : (typedAnswers pair.key (.inl (queryNode 2 0))).run Answers.twoHandles =
    exit .reject := rfl

-- The control of the name: through the first handle, a position that only the openings of the
-- second hold is refused, though the two hold one root.
example : (typedAnswers pair.key (.inl (queryNode 0 1))).run Answers.twoHandles =
    exit .reject := rfl

-- The packages that the tree's verifier in hand is built over, one handle of two openings over
-- the vocabulary of the decision's code, are installed in the library.
example : ∃ handler, packageMeaning L
    (receiptOf pairCode (Deployment.codeVocabulary decision) 1 2 pair) [] [] = .ok handler :=
  receiptOf_installed L pairCode _ 1 2 pair (by decide +kernel)

example : ∃ handler, packageMeaning L
    (answersOf pairCode (Deployment.codeVocabulary decision) 1 2 pair .nat 2) [] [] =
      .ok handler :=
  answersOf_installed L pairCode _ 1 2 pair .nat 2 (by decide +kernel)

-- The laws at the tree's share, at those packages.
example
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (PackageState L)}
    (installed : packageMeaning L
      (receiptOf pairCode (Deployment.codeVocabulary decision) 1 2 pair) [] [] = .ok handler) :
    Simulates (underPackage L handler) (typedReceipt (comG := pairShare.comG) pair.key)
      (fun state => (encode L.carrier
        (stateG pairShare.comG pairShare.itemG pairShare.more 1 2) state.val, [])) :=
  pairShare.receiptSimulates _ 1 2 pair installed

example
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (PackageState L)}
    (installed : packageMeaning L
      (answersOf pairCode (Deployment.codeVocabulary decision) 1 2 pair .nat 2) [] [] =
        .ok handler) :
    Simulates (underPackage L handler)
      (typedAnswers (itemG := pairShare.itemG) pair.key)
      (fun state => (encode L.carrier
        (stateG pairShare.comG pairShare.itemG pairShare.more 1 2) state, [])) :=
  pairShare.answersSimulates _ 1 2 pair .nat 2 pairShaped installed

end

end QuodLibraryTests.Provider.Handlers
