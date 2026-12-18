module

import QuodLibraryTests.Tree.Provider

/-! A verifier that can stop, at the tree provider.

The law of the provider's code compares acceptance: the verifier in hand accepts at most as
often as the compiled interaction is accepted. A stop is no acceptance, so the law asks nothing
of whether the verifier's code can stop, and it is stated at a hearer that stops as at one that
cannot.

At a hearer that stops before it hears, the reader gives a verifier in hand that can stop, and
its run on the empty tag, the claim and the empty proof ends with a stop: no acceptance, and no
rejection either. The hearing of wire messages of that hearer under the receipt and the hearing
compiled from it both reject at once, the stop read as a rejection on both sides, so the
compiled interaction is accepted nowhere. The comparison at acceptance holds on this run, both
sides accepting nowhere; a comparison of the runs that do not reject would fail on it, which is
why the law is stated at acceptance. -/

namespace QuodLibraryTests.Tree.Stops

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider

attribute [local instance] lawCoins statedEquality

/-- A hearer that stops before it hears. -/
def stoppingHearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcript,
          ⟨[Core.coin.key, .ofKind pair.key .receive], []⟩⟩
        body := .mk [
          .exit .stop,
          .op pairHandle (.ofKind pair.key .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 2)) Core.coin.key ⟨[], [.bounded (.literal 2)]⟩ [],
          .compute transcript (.tuple [1, 0])] 0 } 0 [] [] [] []

-- The verifier in hand at the stage's hearer cannot stop, and the one at the hearer that stops
-- can.
example : inHand.stopFree = true := by decide +kernel
example : (providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage stoppingHearer decision pair
    .nat 2).map Resolved.stopFree = some false := by
  decide +kernel

-- The run of that verifier on the empty tag, the claim and the empty proof ends with a stop
-- and asks nothing: it does not accept, and it does not reject.
example : ((providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage stoppingHearer decision pair
    .nat 2).map fun code =>
      match endOf (meaning L code [] [.bytes ⟨#[]⟩, .tuple [], .bytes ⟨#[]⟩]) with
      | some (.error .stop) => true
      | _ => false) = some true := by
  decide +kernel

-- The hearing of wire messages of the hearer that stops, under the reader's receipt, and the
-- hearing compiled from that hearer both reject at once: the stop is read as a rejection on
-- both sides, and the first reads the second there.
example : rootNode (wireHearing lawTable lawProvider lawBack 0
    (hearingUnder pairCode joint stage stoppingHearer (receiptOf pairCode joint 1 2 pair) 1 2)
    lawVerdict [] (stage.claim.eval [] [] []) ()) = 1 := by
  decide +kernel
example : rootNode (compiledHearing lawTable lawProvider lawMost 0 stoppingHearer decision []
    (stage.claim.eval [] [] []) ()) = 1 := by
  decide +kernel

end QuodLibraryTests.Tree.Stops
