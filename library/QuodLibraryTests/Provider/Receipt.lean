module

public import QuodLibraryTests.Provider.Answers
public import QuodLibrary.Provider.Receipt

/-!
# The law of the provider's receipt, at the tree

The instances of `QuodLibrary.Provider.receiveBody_receives` at the library of the tree's test
(`L`), at the tree's commitment of one byte and the pair, with two handles of two openings. The
node of the receipt is admitted at the type of a digest in the library's vocabulary, so the
hearing there is the node performed; the control is a handle's type, which the node is not
admitted at and where the hearing is a fault. From the state of no handle the receipt hears a root and gives the handle 0 with the root stored there
and the count 1; from that state it gives the handle 1; at two handles made it hears a root and
rejects. The states after one receipt and after two are written as the values that the run of
the answers in the tree's test holds in its count and its commitments, and the state of no
handle as the value that the hearing starts from.

The count: the state of no handle and the states after receipts count their handles, and the
handle that a receipt names holds the root heard. The control: a state whose count is one and
that holds no commitment does not count its handles. The law at a share of a commitment is
instantiated at the tree's share, at every typed state.
-/

namespace QuodLibraryTests.Provider.Receipt

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Answers

public section

/-- The typed states of two handles of two openings at the tree's commitment and the pair. -/
abbrev State : Type := El L.carrier (stateG (digestType 1) .nat siblings 2 2)

/-- The node of the receipt is admitted at the type of a digest. -/
theorem admitted : admits joint Core.receive [] [digestType 1] = true := by decide +kernel

/-- The receipt's body at the tree's commitment and the pair, two handles of two openings. -/
abbrev receipt : Body := receiveBody (digest 1) (openedType 1 .nat 1) 2 2 pair

/-- A root of one byte, as a typed commitment. -/
def rootOf (byte : Fin 256) : El L.carrier (digestType 1) := fun _ => byte

/-- The state of no handle. -/
abbrev started : State := stateStart

/-- The state after a receipt of the root 7. -/
abbrev afterOne : State := stateReceived started (rootOf 7)

/-- The state after a second receipt, of the root 9. -/
abbrev afterTwo : State := stateReceived afterOne (rootOf 9)

/-- The law at the body: the root heard, and then what a receipt gives of it. -/
theorem body_receives (env : Environment L) (state : State) :
    evalBody L env [] receipt [] [encode L.carrier _ state] =
      hearAt L (digestType 1) fun heard => received pair.key state heard :=
  receiveBody_receives env [] [] (digest 1) (digest_eval 1) _ pair state

-- In the library the node is admitted at the type of a digest, so the hearing is the node
-- performed.
example (env : Environment L) (state : State) :
    evalBody L env [] receipt [] [encode L.carrier _ state] =
      perform (receiveAt L (digestType 1) admitted) >>= fun heard =>
        received pair.key state (heardOf L admitted heard) :=
  (body_receives env state).trans (hearAt_admitted admitted _)

-- Control: at a type that the node is not admitted at, a handle, the hearing is a fault.
example (next : El L.carrier (.handle pair.key [] []) → Process L Nat) :
    hearAt L (.handle pair.key [] []) next = exit .fault :=
  hearAt_refused (by decide +kernel) next

-- From no handle: the handle 0, and the state with the root heard at the count.
example (env : Environment L) :
    evalBody L env [] receipt [] [encode L.carrier _ started] =
      hearAt L (digestType 1) fun heard =>
        pure (.tuple [encode L.carrier _ (stateReceived started heard),
          .handle pair.key [] [] 0]) :=
  body_receives env started

-- From one handle: the handle 1.
example (env : Environment L) :
    evalBody L env [] receipt [] [encode L.carrier _ afterOne] =
      hearAt L (digestType 1) fun heard =>
        pure (.tuple [encode L.carrier _ (stateReceived afterOne heard),
          .handle pair.key [] [] 1]) :=
  body_receives env afterOne

-- Refused past the bound: at two handles made the receipt hears a root and rejects.
example (env : Environment L) :
    evalBody L env [] receipt [] [encode L.carrier _ afterTwo] =
      hearAt L (digestType 1) fun _ => exit .reject :=
  body_receives env afterTwo

-- The state of no handle is the value that the hearing starts from.
example : encode L.carrier _ started =
    .tuple [.nat 0, .sequence #[.inject 0 (.tuple []), .inject 0 (.tuple [])],
      .sequence #[.inject 0 (.tuple []), .inject 0 (.tuple [])]] :=
  encode_stateStart

-- The states after one receipt and after two, as values: the count, the roots heard at their
-- handles, and no openings.
example : encode L.carrier _ afterOne =
    .tuple [.nat 1, .sequence #[.inject 1 (digestValue 7), .inject 0 (.tuple [])],
      .sequence #[.inject 0 (.tuple []), .inject 0 (.tuple [])]] := rfl
example : encode L.carrier _ afterTwo =
    .tuple [.nat 2, .sequence #[.inject 1 (digestValue 7), .inject 1 (digestValue 9)],
      .sequence #[.inject 0 (.tuple []), .inject 0 (.tuple [])]] := rfl

-- The handle that a receipt names holds the root heard, and the earlier handle its own.
example : readOption (itemAt (firstOf (restOf (itemsOf afterTwo))) 1) = some (rootOf 9) :=
  storedAt_at _ 1 (rootOf 9)
example : readOption (itemAt (firstOf (restOf (itemsOf afterTwo))) 0) = some (rootOf 7) :=
  (congrArg readOption (storedAt_other _ 1 (rootOf 9) 0 (by decide))).trans
    (storedAt_at _ 0 (rootOf 7))

-- The states count their handles.
example : Counted started := counted_start
example : Counted afterOne := counted_start.received (by decide) _
example : Counted afterTwo := (counted_start.received (by decide) _).received (by decide) _

-- The control of the count: a state whose count is one and that holds no commitment does not
-- count its handles.
example : ¬ Counted (((1 : Nat), (fun _ => writeOption none),
    (fun _ => writeOption none), ()) : State) := fun counted =>
  Bool.false_ne_true ((counted.2 0).mpr (by decide))

-- The law at the tree's share, at every typed state.
example (env : Environment L)
    (state : El L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 2 2)) :
    evalBody L env [] receipt [] [encode L.carrier _ state] =
      hearAt L pairShare.comG fun heard => received pair.key state heard :=
  pairShare.receiveBody_receives env [] [] 2 2 pair state

end

end QuodLibraryTests.Provider.Receipt
