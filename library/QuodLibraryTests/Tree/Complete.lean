module

public import QuodLibraryTests.Tree.Provider
public import QuodLibraryTests.Tree.Prover
public import QuodLibrary.Tree.Speaks

/-! The law of the prover's code at the stage of the pair.

The law of the prover's code at the prover and the verifier that the reader gives
(`treeProverLaw`), at the view of the line's hash and the tree's hash and at the stage of the pair
with a speaking group that says the witness and hears the coin; and beside it, the prover in hand
run on a vector under fixed functions, whose proof the verifier in hand accepts. The controls of
the law are the evaluated attacks of `QuodLibraryTests.Tree.Speaks`, the cells of the runs of
`QuodLibraryTests.Tree.Cells`, the format of an item that the chunk of an opening does not
read back (`QuodLibraryTests.Tree.OpeningFormat`) and the prover in hand that is not checked code
(`QuodLibraryTests.Tree.UncheckedProver`). The goal of completeness from the law, with
every hypothesis discharged, is at the scheme of the opened entry
(`QuodSchemes.OpenedEntry.Prover`). -/

namespace QuodLibraryTests.Tree.Complete

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider

attribute [local instance] lawCoins statedEquality

@[expose] public section

/-- The witness of the stage: a pair of naturals. -/
def pairWitness : Ty := .sequence .nat (.literal 2)

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def spoken : Ty := .tuple [transcript, Core.unit, .tuple []]

/-- The speaking group's program: of the claim and a pair, it says the pair as the kind's oracle
message, hears the coin, and gives the transcript. -/
def pairSpeaker : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, pairWitness], spoken,
          ⟨[.ofKind pair.key .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op pairHandle (.ofKind pair.key .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal 2)) Core.getCoin.key ⟨[], [.bounded (.literal 2)]⟩ [],
          .compute transcript (.tuple [1, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute spoken (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

/-- The prover in hand at the kind, as the reader gives it. -/
def proveInHand : Resolved :=
  (proverInHand [] 0 1 1 1 1 2 stage hearer decision pairSpeaker pair .nat 2).get
    (by decide +kernel)

theorem proveInHand_some :
    proverInHand [] 0 1 1 1 1 2 stage hearer decision pairSpeaker pair .nat 2 =
      some proveInHand :=
  (Option.some_get _).symm

example : pairSpeaker.checked joint = true := by decide +kernel
example : proveInHand.checked joint = true := by decide +kernel

-- **The accepted run**: under the fixed functions, the prover in hand gives a proof of the pair
-- of 5 and 9 at the offset 0 of the line's hash, and the verifier in hand accepts it.
example :
    (match QuodLibraryTests.Tree.Prover.proofOf L (some proveInHand) 0 [5, 9] with
      | some proof => QuodLibraryTests.Tree.Prover.verdictOn L (some inHand) 0 proof
      | none => none) = some true := by
  decide +kernel

/-- The witness's type at the stage. -/
abbrev witnessType : GroundTy := pairWitness.eval [] [] []

/-- The prover's function is installed at the library of the law: it holds the tree's unit. -/
theorem lawProverInstalled : TreeProverInstallation L 1 :=
  TreeProverInstallation.ofLibrary installedLibrary (by decide +kernel)
    (List.Mem.tail _ (List.Mem.head _))

/-- **The law of the prover's code at the stage of the pair**, from `treeProverLaw` at the
installations of the tree's unit and of the prover's function. -/
theorem pairProverLaw :
    ProverAccepts lawTable (chunkChecking L 0 1) (chunkOpener L 0 1) ⟨pair.key, [], []⟩
      (vectorLeaves L 0 2 ⟨pair.key, [], []⟩) (digestChunk L 0 1)
      (providerRoot (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage hearer decision pair .nat 2) 0
      (openingsAt ⟨pair.key, [], []⟩ 2) 0 hearer decision pairSpeaker inHand proveInHand []
      stated witnessType :=
  treeProverLaw lawTable lawTableValid lawHash rfl (List.Mem.head _) lawInstalled
    lawProverInstalled lawLeaf lawNode rfl [] 0 1 2 stage hearer decision pairSpeaker pair .nat 2
    (by decide) inHand proveInHand
    inHand_some proveInHand_some (by decide +kernel) (by decide +kernel) [] rfl _ rfl rfl _ rfl
    hearer_handlesAtMost unwritten_canonical nat_readsBack
    (opened_readsBack L.formats 0 1 .nat _ Quod.Datum.Bytes.readNatural_writeNatural)
    (by decide +kernel)

end

end QuodLibraryTests.Tree.Complete
