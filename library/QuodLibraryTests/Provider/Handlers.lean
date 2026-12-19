module

public import QuodLibraryTests.Provider.Receipt
public import QuodLibrary.Provider.Handlers

/-!
# The provider's receipt and answers as handlers on typed states, at the tree

The instances of `QuodLibrary.Provider.receiptSimulates` and `answersSimulates` at the library
of the tree's test (`L`), at the tree's commitment of one byte and the pair, with two handles of
two openings. Both packages are installed in the library, and every program run under either,
from a typed state written, is the program run under the handler on typed states; under the
receipt from the value that the hearing starts from, it is the run from the state of no handle.

The nodes of the pair: its receipt replies a handle of the pair's label and its query a natural.
At the receipt's node the typed receipt hears a root and gives the handle 0 from the state of no
handle and the handle 1 after one receipt, and rejects after two. At the query's node the typed
answers give the item of the first opening of the root at the position, through either handle,
and refuse a position that no opening of the root holds and a name past the bound.

The controls: the typed receipt passes the pair's query on with the state as it was; and at a
comparison that never agrees the typed answers refuse the query that the tree's comparison
answers. The laws at a share of a commitment are instantiated at the tree's share, at the
packages that the tree's verifier in hand is built over, which are installed in the library.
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
  answerPackage [] [] [] 2 2 pair (digest 1) (openedType 1 .nat 1) (same 1).key .nat 2

-- Both packages are installed in the library.
example : ∃ handler, evalPackage L ⟨[], [], []⟩ receiptAt [] [] = .ok handler :=
  evalPackage_installed _ (by decide +kernel) rfl rfl

example : ∃ handler, evalPackage L ⟨[], [], []⟩ answersAt [] [] = .ok handler :=
  evalPackage_installed _ (by decide +kernel) rfl rfl

-- Every program under the receipt's package, from a typed state written, is the program under
-- the typed receipt.
example {α : Type}
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (Val L.carrier)}
    (installed : evalPackage L ⟨[], [], []⟩ receiptAt [] [] = .ok handler)
    (program : Process L α) (state : State) :
    Prod.map id (encode L.carrier _) <$>
        (simulateQ (typedReceipt admitted pair.key) program).run state =
      (simulateQ (underPackage L handler) program).run (encode L.carrier _ state) :=
  (receiptSimulates _ (digest 1) (digest_eval 1) admitted [] [] [] pair _ installed).run
    program state

-- From the value that the hearing starts from, it is the run from the state of no handle.
example {α : Type}
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (Val L.carrier)}
    (installed : evalPackage L ⟨[], [], []⟩ receiptAt [] [] = .ok handler)
    (program : Process L α) :
    (simulateQ (underPackage L handler) program).run
        (.tuple [.nat 0, .sequence #[.inject 0 (.tuple []), .inject 0 (.tuple [])],
          .sequence #[.inject 0 (.tuple []), .inject 0 (.tuple [])]]) =
      Prod.map id (encode L.carrier _) <$>
        (simulateQ (typedReceipt admitted pair.key) program).run started :=
  receipt_fromStart _ (digest 1) (digest_eval 1) admitted [] [] [] pair _ installed program

-- Every program under the answers' package, from a typed state written, is the program under
-- the typed answers at the tree's comparison.
example {α : Type}
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (Val L.carrier)}
    (installed : evalPackage L ⟨[], [], []⟩ answersAt [] [] = .ok handler)
    (program : Process L α) (state : State) :
    Prod.map id (encode L.carrier _) <$>
        (simulateQ (typedAnswers agree pair.key) program).run state =
      (simulateQ (underPackage L handler) program).run (encode L.carrier _ state) :=
  (answersSimulates _ (digest 1) (digest_eval 1) agree (same 1).key lawInstalled.same [] [] []
    pair _ .nat 2 pairShaped installed).run program state

/-- The node of the pair's receipt. -/
def receiveNode : Operation L := ⟨pair.operation .receive, [], [], by decide +kernel, ()⟩

/-- The node of the pair's query at the name of a handle and a position. -/
def queryNode (name : Nat) (asked : Fin 2) : Operation L :=
  ⟨pair.operation .query, [], [], by decide +kernel, (⟨name⟩, asked, ())⟩

-- The receipt replies a handle of the pair's label, and the query a natural.
example : receiveNode.reply = .handle pair.key [] [] :=
  vectorReceive_reply (vectorShape pairShaped) pairDeclared receiveNode rfl

example (name : Nat) (asked : Fin 2) : (queryNode name asked).reply = .nat :=
  vectorQuery_reply (vectorShape pairShaped) pairDeclared (queryNode name asked) rfl

-- A handle of the pair's label reads at the receipt's reply type, and a natural at the query's.
example (name : Nat) : ∃ handle,
    decode L.carrier receiveNode.reply (.handle pair.key [] [] name) = some handle ∧
      encode L.carrier receiveNode.reply handle = .handle pair.key [] [] name :=
  vectorReceive_reads (vectorShape pairShaped) pairDeclared receiveNode rfl name

example (name : Nat) (asked : Fin 2) (answer : Nat) : ∃ reply,
    decode L.carrier (queryNode name asked).reply (encode L.carrier .nat answer) = some reply ∧
      encode L.carrier (queryNode name asked).reply reply = encode L.carrier .nat answer :=
  vectorQuery_reads (vectorShape pairShaped) pairDeclared rfl (queryNode name asked) rfl answer

-- The typed receipt at the node, from no handle: the handle 0 and the state after the receipt.
example : (typedReceipt admitted pair.key (.inl receiveNode)).run started =
    perform (receiveAt L (digestType 1) admitted) >>= fun heard =>
      pure (⟨0⟩, stateReceived started (heardOf L admitted heard)) := rfl

-- After one receipt: the handle 1.
example : (typedReceipt admitted pair.key (.inl receiveNode)).run afterOne =
    perform (receiveAt L (digestType 1) admitted) >>= fun heard =>
      pure (⟨1⟩, stateReceived afterOne (heardOf L admitted heard)) := rfl

-- After two: the root is heard and the receipt rejects.
example : (typedReceipt admitted pair.key (.inl receiveNode)).run afterTwo =
    perform (receiveAt L (digestType 1) admitted) >>= fun _ => exit .reject := rfl

-- The control: the typed receipt passes the pair's query on, with the state as it was.
example (state : State) :
    (typedReceipt admitted pair.key (.inl (queryNode 0 0))).run state =
      (·, state) <$> perform (queryNode 0 0) := rfl

-- The typed answers at the query's node: through the second handle at the position 0, the
-- first opening of the root there.
example : (typedAnswers agree pair.key (.inl (queryNode 1 0))).run Answers.twoHandles =
    pure ((10 : Nat), Answers.twoHandles) := rfl

-- At the position 1, only the second handle's openings hold it, through the first handle too.
example : (typedAnswers agree pair.key (.inl (queryNode 0 1))).run Answers.twoHandles =
    pure ((21 : Nat), Answers.twoHandles) := rfl

-- Refused: no opening of the root holds the position 1.
example : (typedAnswers agree pair.key (.inl (queryNode 0 1))).run Answers.oneHandle =
    exit .reject := rfl

-- Refused: a name past the bound.
example : (typedAnswers agree pair.key (.inl (queryNode 2 0))).run Answers.twoHandles =
    exit .reject := rfl

-- The control of the comparison: at one that never agrees, the query that the tree's
-- comparison answers is refused.
example : (typedAnswers (fun _ _ => false) pair.key (.inl (queryNode 1 0))).run Answers.twoHandles =
    exit .reject := rfl

-- At a kind of fixed vectors the position of the typed request is the natural asked.
example (state : State) : ∃ name asked : Nat, asked < 2 ∧
    encodeAll L.carrier _ (queryNode 1 0).arguments = [.handle pair.key [] [] name, .nat asked] ∧
    (typedAnswers agree pair.key (.inl (queryNode 1 0))).run state =
      answered (queryNode 1 0) state (stateAnswer agree state name asked) :=
  typedAnswers_query agree (vectorShape pairShaped) pairDeclared (queryNode 1 0) rfl state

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
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (Val L.carrier)}
    (installed : packageMeaning L
      (receiptOf pairCode (Deployment.codeVocabulary decision) 1 2 pair) [] [] = .ok handler) :
    Simulates (underPackage L handler) (typedReceipt shareAdmitted pair.key)
      (encode L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 1 2)) :=
  pairShare.receiptSimulates shareAdmitted _ 1 2 pair installed

example
    {handler : QueryImpl.Stateful (signature L) (Demonstrandum.operations L) (Val L.carrier)}
    (installed : packageMeaning L
      (answersOf pairCode (Deployment.codeVocabulary decision) 1 2 pair .nat 2) [] [] =
        .ok handler) :
    Simulates (underPackage L handler)
      (typedAnswers (itemG := pairShare.itemG) pairShare.agree pair.key)
      (encode L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 1 2)) :=
  pairShare.answersSimulates _ 1 2 pair .nat 2 pairShaped installed

end

end QuodLibraryTests.Provider.Handlers
