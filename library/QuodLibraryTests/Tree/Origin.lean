module

import QuodLibraryTests.Tree.Provider

/-! The origin of the handles of a stage's transcript at the tree provider.

The law of the provider's code is stated where the stage's hearer is checked and makes no handle
itself. A hearer that makes its handle through a package of its own passes the ordinary check,
and the reader gives a checked verifier of it that cannot stop and that accepts the empty proof;
its compiled hearing ends with a handle that no commitment gave and the hearing of wire messages
rejects, so no law holds at it, and the hole's condition on the hearer excludes it.

From a table that already holds a commitment, the stage's hearing gives the handle of the next
name, issued on the path, by the theorem at a hearer that makes no handle; the handle that the
table held before is below the count and is not issued on the path. -/

namespace QuodLibraryTests.Tree.Origin

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider

attribute [local instance] lawCoins statedEquality

/-- A package that provides the kind's receipt itself: it hears nothing and replies the handle
of the name zero. -/
def forgingReceipt : Package where
  vocabulary := joint
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := Core.unit
  uses := ⟨[], []⟩
  operations := [(.ofKind pair.key .receive, .mk [
    .compute .nat (.natural (.literal 0)),
    .compute pairHandle (.namedHandle pair.key ⟨[], []⟩ 0),
    .compute (.tuple [Core.unit, pairHandle]) (.tuple [2, 0])] 0)]

/-- A hearer that makes its handle itself, through that package, and hears nothing. -/
def forgingHearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := [forgingReceipt.signature]
        signature := ⟨0, [Core.unit], pairHandle, ⟨[], []⟩⟩
        body := .mk [
          .compute Core.unit (.tuple []),
          .run (.tuple [pairHandle, Core.unit])
            (.mk [.op pairHandle (.ofKind pair.key .receive) ⟨[], []⟩ []] 0) 0 [] [] 0,
          .compute pairHandle (.project 0 0)] 0 }
    0 [] [] [] [(.mk forgingReceipt 0 [] [] [] [], [])]

/-- A decision that asks nothing of the handle. -/
def ignoringDecision : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, pairHandle], Core.unit, ⟨[], []⟩⟩
        body := .mk [.compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The stage of that hearer and that decision: its transcript is the handle. -/
def forgingStage : DescriptionSignature :=
  { stage with transcript := pairHandle, decisionInterface := ⟨[], []⟩ }

/-- The hearing of that hearer under the reader's receipt. -/
def forgingHearing : Resolved :=
  hearingUnder pairCode joint forgingStage forgingHearer (receiptOf pairCode joint 1 2 pair) 1 2

/-- The verdict of code after it. -/
def forgingVerdict : Resolved :=
  verdictUnder pairCode joint forgingStage
    (decidingUnder pairCode joint forgingStage ignoringDecision (answersOf pairCode joint 1 2 pair
        .nat 2) 1 2) 1 2

-- The hearer passes the ordinary check, and it makes a handle; the stage's own hearer makes
-- none. The reader gives a verifier of the forging stage that is checked and cannot stop, so
-- nothing but the hearer's condition keeps the hole from it.
example : forgingHearer.checked joint = true := by decide +kernel
example : forgingHearer.makesNoHandle = false := by decide +kernel
example : hearer.checked joint = true ∧ hearer.makesNoHandle = true := by decide +kernel
example : (providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 forgingStage forgingHearer
    ignoringDecision pair .nat 2).map (fun code => code.checked joint && code.stopFree) = some true
    := by
  decide +kernel

-- The compiled hearing of the forging stage ends at once, with a transcript that names a handle
-- where no commitment was heard; the hearing of wire messages rejects, since the transcript
-- names a handle that the receipt did not make.
example : rootNode (compiledHearing lawTable lawProvider lawMost 0 forgingHearer ignoringDecision []
    (stage.claim.eval [] [] []) ()) = 0 := by
  decide +kernel
example : rootNode (wireHearing lawTable lawProvider lawBack 0 forgingHearing
    forgingVerdict [] (stage.claim.eval [] [] []) ()) = 1 := by
  decide +kernel

-- The verifier in hand of the forging stage, run on the empty tag, the claim and the empty
-- proof, ends with a verdict and asks nothing: the code itself does not look at the names of
-- the transcript, so the rejection above is the read-back's and not the verifier's.
example : ((providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 forgingStage forgingHearer
    ignoringDecision pair .nat 2).map fun code =>
      match endOf (meaning L code [] [.bytes ⟨#[]⟩, .tuple [], .bytes ⟨#[]⟩]) with
      | some (.ok _) => true
      | _ => false) = some true := by
  decide +kernel

/-- **The control of the hearer's condition**: the reader's verifier obeys no law at a hearer
that makes its handle itself, since the hearing of wire messages rejects where the compiled
hearing ends. The hole is stated at a hearer that makes no handle, so it says nothing of this
stage. -/
theorem forging_fails
    (law : ProviderCodeLaw lawTable lawProvider lawBack lawMost 0 forgingHearer
      ignoringDecision forgingHearing forgingVerdict inHand [] stated lawLine) : False := by
  have same := rootNode_reads (law.reading.reads ())
  exact absurd same (by decide +kernel)

/-- A table that holds one commitment of the kind before the stage hears. -/
def tableBefore : Handles OracleLabel fun _ => Digest 1 := [⟨pairLabel, fun _ => 3⟩]

/-- What the stage hears after it: a commitment of the kind, and the position drawn. -/
def heardAfter : Path (Heard (List UInt8) OracleLabel fun _ => Digest 1) (CoinTypeOf joint)
    (CoinOf L) :=
  [.heard (.oracle pairLabel fun _ => 7), .coin positionCoin (0 : Fin 2)]

-- From that table, the stage's hearing ends on that path at a table of two commitments, with a
-- transcript that names a handle below two and none below one: the handle of the name one.
example :
    (match (Hearing.positioned tableBefore
        ((namesOf L 0 hearer decision [] stated).hearing ())).advance heardAfter with
      | some (.done (view, table)) =>
        namesBelow 2 view && !namesBelow 1 view && decide (table.length = 2)
      | _ => false) = true := by
  decide +kernel

-- What the stage's hearing gives on that path holds only handles issued on the path, from the
-- theorem at a hearer that is checked and makes no handle.
example (view : Val L.carrier) (table : Handles OracleLabel fun _ => Digest 1)
    (reached : (Hearing.positioned tableBefore
      ((namesOf L 0 hearer decision [] stated).hearing ())).advance heardAfter =
        some (.done (view, table))) :
    Provenance.Known (Provenance.Issued tableBefore.length table) view :=
  (namesOf_recorded rfl (by decide +kernel) (by decide +kernel) reached).2.1

-- The handle of the name zero, which the table held before, is below the count of that table
-- and is not issued on the path; the handle of the name one is. A count alone does not tell the
-- two apart.
example :
    namesBelow 2 (.handle pair.key [] [] 0 : Val L.carrier) = true ∧
      ¬ Provenance.Known
        (Provenance.Issued tableBefore.length (tableBefore ++ [⟨pairLabel, fun _ => 7⟩]))
        (.handle pair.key [] [] 0 : Val L.carrier) ∧
      Provenance.Known
        (Provenance.Issued tableBefore.length (tableBefore ++ [⟨pairLabel, fun _ => 7⟩]))
        (.handle pair.key [] [] 1 : Val L.carrier) :=
  ⟨rfl, fun issued => absurd issued.1 (by decide), Nat.le_refl 1, fun _ => 7, rfl⟩

end QuodLibraryTests.Tree.Origin
