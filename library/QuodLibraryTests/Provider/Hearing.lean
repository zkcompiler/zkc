module

public import QuodLibraryTests.Provider.Handlers
public import QuodLibraryTests.Provider.Line
public import QuodLibraryTests.Provider.Verdict
public import QuodLibrary.Provider.Hearing

/-!
# The hearing under the receipt on typed states, at the tree

The instances of the hearing on typed states (`QuodLibrary.Provider.typedHearing`) and of the
law of the hearing's code at a share (`QuodLibrary.Provider.CommitmentShare.hearing_meaning`),
at the library of the tree's test (`L`), the tree's commitment of one byte and the pair.

The openings heard, filed: two openings heard where one handle was made, filed for two handles,
are the first handle's two openings and none for the second; with the state after one receipt
that is the state of one handle that the answers of the tree's test were run at, and it is
filled. The control: the state after one receipt with no opening filed is not filled.

The hearing on typed states: of a hearer that hears nothing, it hears nothing and gives the
state of no handle, where every slot is none; of a hearer that makes one handle, it hears the
commitment and then two openings, and gives the handle 0 and the state of that handle with the
two openings. The control: where the receipt keeps no handle, of a hearer that asks a receipt
it rejects after the commitment and before any opening is heard.

The names of the transcript (`QuodLibrary.Provider.typedHearing_named`): the hearing of the
hearer that makes one handle names only handles that its state counts, at every reply. The
control of the hearer's condition: a hearer that returns a handle that it was never answered
gives a transcript that names a handle past the count.

At the tree's share the hearing under the receipt of the tree's test, the one that its
verifier in hand gives the line's reader, is the hearing on typed states of the test's hearer,
written. The control of the count of naturals: at one natural, where the stage has none, the
hearing under the receipt is a fault.
-/

namespace QuodLibraryTests.Provider.Hearing

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Line
open QuodLibraryTests.Provider.Answers QuodLibraryTests.Provider.Receipt
open QuodLibraryTests.Provider.Handlers OracleSpec OracleComp

public section

/-- Two openings heard where one handle was made: the position 0 with the items 10 and 11. -/
@[expose] def twoOpenings : Fin (1 * 2) → El L.carrier (openedG .nat siblings) :=
  fun place => if place.val = 0 then opened 0 10 else opened 0 11

/-- The state after one receipt, of the root 7. -/
@[expose] def oneMade : State := stateReceived started (root 7)

/-- It counts its handles. -/
theorem oneMade_counted : Counted oneMade := counted_start.received (by decide) _

-- Filed for two handles with the state after one receipt of the root 7, they are the state of
-- one handle that the answers of the tree's test were run at.
example : encode L.carrier _ (stateFilled oneMade twoOpenings) =
    encode L.carrier _ Answers.oneHandle := rfl

-- That state is filled.
example : Filled (stateFilled oneMade twoOpenings) := oneMade_counted.filled twoOpenings

-- Control: the state after one receipt with no opening filed is not filled.
example : ¬ Filled oneMade := fun filled =>
  Bool.false_ne_true ((filled.2 0).mpr (by decide))

-- A hearer that hears nothing: nothing is heard, and the state is the state of no handle,
-- where every slot is none.
example (said : Val L.carrier) :
    typedHearing (comG := digestType 1) (itemG := .nat) (more := siblings) (handles := 2)
        (openings := 2) pair.key (pure said) =
      pure (said, ⟨stateFilled started fun place => place.elim0, counted_start.filled _⟩) :=
  rfl

example : encode L.carrier _ (stateFilled started fun place => place.elim0) =
    encode L.carrier _ started := rfl

/-- A hearer that asks as many receipts as a count and gives the last handle. -/
def asking : Nat → Process L (Val L.carrier)
  | 0 => pure (.tuple [])
  | 1 => perform receiveNode >>= fun handle => pure (encode L.carrier _ handle)
  | count + 2 => perform receiveNode >>= fun _ => asking (count + 1)

-- Two receipts and then the handle 1, under the typed receipt of two handles.
example : (simulateQ (typedReceipt (itemG := .nat) (more := siblings) (handles := 2)
      (openings := 2) pair.key) (asking 2)).run atStart =
    hearAt L (digestType 1) fun first =>
      hearAt L (digestType 1) fun second =>
        pure (.handle pair.key [] [] 1,
          ⟨stateReceived (stateReceived started first) second,
            (counted_start.received (by decide) first).received
              (show (0 + 1 : Nat) < 2 by decide) second⟩) := by
  have admitted : admits joint Core.receive [] [digestType 1] = true := Receipt.admitted
  simp only [hearAt_admitted admitted]
  rfl

/-- A hearer that makes one handle: the commitment is heard, then two openings, and the hearing
gives the handle 0 and the state of that handle with the two openings. -/
theorem asking_one :
    typedHearing (comG := digestType 1) (itemG := .nat) (more := siblings) (handles := 2)
        (openings := 2) pair.key (asking 1) =
      hearAt L (digestType 1) fun commitment =>
        hearAt L (openedG .nat siblings) fun first =>
          hearAt L (openedG .nat siblings) fun second =>
            pure (.handle pair.key [] [] 0,
              ⟨stateFilled (stateReceived started commitment)
                  (Fin.cases first (Fin.cases second fun place => place.elim0)),
                (counted_start.received (by decide) commitment).filled _⟩) := by
  have admitted : admits joint Core.receive [] [digestType 1] = true := Receipt.admitted
  have opens : admits joint Core.receive [] [openedG .nat siblings] = true := by decide +kernel
  simp only [hearAt_admitted admitted, hearAt_admitted opens]
  rfl

-- That hearing names only handles that its state counts, at every reply: the hearer returns the
-- handle that it was answered, and the hearing asks only to hear in public.
example : ∀ heard ∈ support (typedHearing (comG := digestType 1) (itemG := .nat)
    (more := siblings) (handles := 2) (openings := 2) pair.key (asking 1)), Named heard :=
  typedHearing_named pair.key (asking 1) (fun _ => ⟨True.intro, fun _ known => known⟩) (by
    rw [asking_one]
    have admitted : admits joint Core.receive [] [digestType 1] = true := Receipt.admitted
    have opens : admits joint Core.receive [] [openedG .nat siblings] = true := by decide +kernel
    simp only [hearAt_admitted admitted, hearAt_admitted opens]
    exact ⟨.tail _ (.head _), fun _ => ⟨.tail _ (.head _), fun _ =>
      ⟨.tail _ (.head _), fun _ => True.intro⟩⟩⟩)

-- Control of the hearer's condition: a hearer that returns a handle that it was never answered
-- gives a transcript that names a handle past the count, which is zero.
example : ¬ ∀ heard ∈ support (typedHearing (comG := digestType 1) (itemG := .nat)
    (more := siblings) (handles := 2) (openings := 2) pair.key
    (pure (.handle pair.key [] [] 0) : Process L (Val L.carrier))), Named heard := fun named =>
  Bool.false_ne_true (named
    (.handle pair.key [] [] 0, ⟨stateFilled started fun place => place.elim0,
      counted_start.filled _⟩)
    ((mem_support_pure_iff _ _).mpr rfl))

-- Control: where the receipt keeps no handle, a hearer that asks a receipt is rejected after
-- the commitment, and no opening is heard.
example :
    typedHearing (comG := digestType 1) (itemG := .nat) (more := siblings) (handles := 0)
        (openings := 2) pair.key (asking 1) =
      hearAt L (digestType 1) fun _ => exit .reject := by
  unfold typedHearing
  rw [show asking 1 = liftM ((signature L).query (.inl receiveNode)) >>= fun handle =>
      pure (encode L.carrier _ handle) from rfl, simulateQ_run_query_bind,
    show (typedReceipt (itemG := .nat) (more := siblings) (handles := 0) (openings := 2)
        pair.key (.inl receiveNode)).run ⟨stateStart, counted_start⟩ =
      hearAt L (digestType 1) fun _ => exit .reject from rfl,
    hearAt_bind, hearAt_bind]
  refine congrArg (hearAt L (digestType 1)) (funext fun _ => ?_)
  rw [exit_bind, exit_bind]

-- The hearing under the receipt of the tree's test, the one that its verifier in hand gives
-- the line's reader, is the hearing on typed states of the test's hearer, written.
example (claim : Val L.carrier) :
    meaning L under [] [claim] =
      heardWritten <$> typedHearing (comG := pairShare.comG) (itemG := pairShare.itemG)
        (more := pairShare.more) (handles := 1) (openings := 2) pair.key
        (meaning L hearer [] [claim]) := by
  obtain ⟨handler, installed⟩ := receiptOf_installed L pairCode joint 1 2 pair
    (by decide +kernel)
  exact pairShare.hearing_meaning joint stage hearer 1 2 Verdict.held [] rfl installed claim

-- Control of the count of naturals: at one natural, where the stage has none, the hearing
-- under the receipt is a fault.
example (values : List (Val L.carrier)) : meaning L under [3] values = exit .fault :=
  meaning_miscounted L values _ (by decide +kernel)

end

end QuodLibraryTests.Provider.Hearing
