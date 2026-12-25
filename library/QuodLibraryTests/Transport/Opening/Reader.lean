module

public import QuodLibraryTests.Commitment.Setups
public import QuodLibraryTests.Transport.Opening.InHand
public import QuodLibrary.Transport.Opening.Wrapper

/-! The reader of deployments over the line with commitments (`commitmentReader`), at the stage of
the tests.

One reader serves three units: the tree at digests of one byte, the payload in the clear, and a
unit whose code takes a key as its setup. The deployment names the unit of the kind, and nothing
else of the stage changes: the prover that the reader gives at the tree writes the bytes that the
wrappers write at the tree in `Run`, the one at the payload in the clear those at the payload in the
clear, and the verifier at each accepts its own bytes and refuses the other's.

**Refused.** The reader reads no deployment at other sizes of the line, none that names no
provider, and none that names a unit or a hash that it does not serve. It gives no program where the
stage has a context, where the kind has no provider, and at the unit that takes a key, since a
deployment names no part of the claim (`plainSetups`). It serves the kind that a deployment names at
the unit named, and no other kind. -/

namespace QuodLibraryTests.Transport.Opening.Reader

open Quod.Datum Demonstrandum QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt transcriptAt)
open QuodLibraryTests.Commitment.Premises (proofOf verdictOf)

@[expose] public section

/-- A unit whose code takes a key as its setup, at any kind. -/
def keyedUnit : CommitmentUnit where
  name := key% "keyed"
  code? _ _ _ _ _ kind := some (Commitment.Setups.keyed .nat kind)

/-- The units served: the tree at digests of one byte with a hash named `nodes`, the payload in the
clear and the unit that takes a key, both with no hash. -/
def served : List ServedUnit :=
  [⟨HashTree.commitmentUnit, key% "nodes", [1]⟩, ⟨Clear.commitmentUnit, key% "none", []⟩,
    ⟨keyedUnit, key% "none", []⟩]

/-- The reader of the line at one slot of one byte with the units served. -/
def reader : DeploymentReader := commitmentReader 1 1 served

/-- The deployment over the line at the purpose of one byte with one provider for the kind. -/
def over (provider hash : Key) : Deployment :=
  commitmentDeployment [7] 0 1 1 [⟨key% "vector", provider, hash⟩]

/-- The deployment at the tree. -/
def tree : Deployment := over (key% "tree") (key% "nodes")
/-- The deployment at the payload in the clear. -/
def clear : Deployment := over (key% "clear") (key% "none")
/-- The deployment at the unit that takes a key. -/
def keyed : Deployment := over (key% "keyed") (key% "none")

/-- The signature of the stage as the reader reads it: the claim, the output and the transcript. It
lists no role, since the stage's speaking group is written by hand and takes no natural of a
role. -/
def signature : DescriptionSignature where
  naturals := 0
  roles := []
  claim := Core.unit
  output := Core.unit
  transcript := transcriptAt 3
  decisionInterface := ⟨[.ofKind (key% "vector") .query], []⟩

/-- The verifier that the reader gives of the stage at a deployment. -/
def verifier (deployment : Deployment) (context : List Ty := []) : Option Resolved :=
  reader.verifier deployment context signature (hearerAt 3) (decisionAt 3 2)

/-- The prover that the reader gives of the stage at a deployment. -/
def prover (deployment : Deployment) (context : List Ty := []) : Option Resolved :=
  reader.prover deployment context signature (decisionAt 3 2) (speakerAt 3)

/-! ## The deployment names the commitment -/

/-- The bytes of the vector 5, 9, 4 at the offset 2, at the tree and at the payload in the clear. -/
def treeBytes : List UInt8 := [2, 135, 1, 3, 4, 1, 35, 3, 4, 1, 35]
/-- The bytes at the payload in the clear. -/
def clearBytes : List UInt8 := [3, 5, 9, 4, 1, 5, 1, 5]

-- Each deployment's prover writes the bytes of its commitment.
example : [tree, clear].map (fun deployment => (prover deployment).bind (proofOf · 2 [5, 9, 4])) =
    [some treeBytes, some clearBytes] := by decide +kernel
-- Each deployment's verifier accepts its own bytes and refuses the other's.
example : [tree, clear].map (fun deployment => [treeBytes, clearBytes].map fun bytes =>
    (verifier deployment).bind (verdictOf · 2 bytes)) =
      [[some true, some false], [some false, some true]] := by decide +kernel
-- The programs are checked code in the vocabulary of the stage.
example : [verifier tree, prover tree, verifier clear, prover clear].map
    (·.any (·.checked (jointAt 3))) = List.replicate 4 true := by decide +kernel

/-! ## Refused -/

-- Read: the three deployments. Not read: other sizes of the line; no provider; a unit that is not
-- served; the tree under another name of its hash.
example : [tree, clear, keyed].map reader.reads = [true, true, true] := by decide +kernel
example : [commitmentDeployment [7] 0 2 1 [⟨key% "vector", key% "tree", key% "nodes"⟩],
    commitmentDeployment [7] 0 1 2 [⟨key% "vector", key% "tree", key% "nodes"⟩],
    commitmentDeployment [7] 0 1 1 [], over (key% "flat") (key% "nodes"),
    over (key% "tree") (key% "none")].map reader.reads = List.replicate 5 false := by
  decide +kernel

-- No program: a stage with a context; a kind of the stage with no provider; a use whose setup is
-- a key.
example : [verifier tree [.nat], prover tree [.nat],
    verifier (commitmentDeployment [7] 0 1 1 [⟨key% "other", key% "tree", key% "nodes"⟩]),
    verifier keyed, prover keyed].map Option.isSome = List.replicate 5 false := by decide +kernel
-- The unit that takes a key is refused for its setup: the deployment has its use.
example : (usesOf served (jointAt 3) 0 keyed.providers).isSome = true := by decide +kernel

-- The kind that the deployment names is served, at the unit named; not another kind, and not the
-- kind of another payload at the tree.
example : (reader.serves tree Run.kind, reader.serves clear Run.kind,
    reader.serves tree { Run.kind with key := key% "other" },
    reader.serves tree { Run.kind with payload := .nat },
    reader.serves clear { Run.kind with payload := .nat }) = (true, true, false, false, true) := by
  decide +kernel

-- A coin is decoded as the line decodes it: from one byte, of a primitive type with sixteen
-- values, and not of one with no number of values.
example : (reader.decodes tree (fun _ => some 16) (.primitive (key% "scalar")),
    reader.decodes tree (fun _ => none) (.primitive (key% "scalar"))) = (true, false) := by
  decide +kernel

end

end QuodLibraryTests.Transport.Opening.Reader
