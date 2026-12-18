module

import QuodLibraryTests.Tree.Provider

/-! A hearer that draws before it hears, at the tree provider.

The law of the provider's code gives a reading of the hearing of wire messages as the compiled
hearing, by position. A hearer that draws its position before it hears the handle is a control:
the hearing of wire messages of the reader's verifier hears first and the compiled hearing of
that hearer draws first, so no law of the verifier holds at it. -/

namespace QuodLibraryTests.Tree.DrawsFirst

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider

attribute [local instance] lawCoins statedEquality

/-- A hearer that draws its position before it hears the handle. -/
def coinFirst : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcript,
          ⟨[Core.coin.key, .ofKind pair.key .receive], []⟩⟩
        body := .mk [
          .op (.bounded (.literal 2)) Core.coin.key ⟨[], [.bounded (.literal 2)]⟩ [],
          .op pairHandle (.ofKind pair.key .receive) ⟨[], []⟩ [],
          .compute transcript (.tuple [0, 1])] 0 } 0 [] [] [] []

-- The hearing of wire messages of the reader's verifier hears first; the compiled hearing of
-- the hearer that draws first draws first.
example : rootNode (wireHearing lawTable lawProvider lawBack 0
    (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2)
    lawVerdict [] (stage.claim.eval [] [] []) ()) = 2 := by
  decide +kernel
example : rootNode (compiledHearing lawTable lawProvider lawMost 0 coinFirst decision []
    (stage.claim.eval [] [] []) ()) = 3 := by
  decide +kernel

/-- **The control**: the reader's verifier obeys no law at a hearer that draws before it hears,
since its hearing of wire messages reads as no hearing that draws first. -/
theorem coinFirst_fails
    (law : ProviderCodeLaw lawTable lawProvider lawBack lawMost 0 coinFirst decision
      (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2)
      lawVerdict inHand [] stated lawLine) : False := by
  have same := rootNode_reads (law.reading.reads ())
  exact absurd same (by decide +kernel)

end QuodLibraryTests.Tree.DrawsFirst
