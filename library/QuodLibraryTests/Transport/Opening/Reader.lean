module

public import QuodLibraryTests.Commitment.Setups
public import QuodLibraryTests.Transport.Opening.InHand
public import QuodLibrary.Transport.Opening.Header
public import QuodLibrary.Transport.Opening.Wrapper
import QuodLibrary.Transport.Opening.Generated

/-! The reader of deployments over the line with commitments (`commitmentReader`), at the stage of
the tests.

One reader serves three units: the tree at digests of one byte, the payload in the clear, and a
unit whose code takes a key as its setup. The deployment names the unit of the kind, and nothing
else of the stage changes: the prover that the reader gives at the tree writes the bytes that the
wrappers write at the tree in `Run`, the one at the payload in the clear those at the payload in the
clear, and the verifier at each accepts its own bytes and refuses the other's.

**The headers.** What the vocabulary of a scheme declares and nothing of its deployment, its kinds
or its verifier mentions leaves the two programs as they are: a function, an operation, a kind. At
the tree a wrapper declares the hash of the line and the two of the tree, and at the payload in the
clear the hash of the line alone; the operations that the sender leaves to its caller are declared
with these.

**Refused.** The reader reads no deployment at other sizes of the line, none that names no
provider, and none that names a unit or a hash that it does not serve. It gives no program where the
stage has a context, where a provider is of a kind that the vocabulary does not declare, and at the
unit that takes a key, since a deployment names no part of the claim (`plainSetups`). Where a kind
of the stage has no provider and another has one, what it gives is no checked code. It serves the
kind that a deployment names at the unit named, and no other kind.

Last, the deployment that an author's choices ask for (`commitmentDeployment?`). The reader reads
it and takes each unit at the arguments of its use, also where one unit is served under two hashes.
Which unit the line is and the version of a commitment are not compared: with the transport of the
library, whose own reader reads no commitment, and with a tree of another version the choices give a
deployment that the reader reads. -/

namespace QuodLibraryTests.Transport.Opening.Reader

open Quod.Datum Demonstrandum QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt transcriptAt)
open QuodLibraryTests.Commitment.Premises (proofOf verdictOf)

@[expose] public section

/-- A unit whose code takes a key as its setup, at any kind. -/
def keyedUnit : CommitmentUnit where
  name := key% "keyed"
  code? _ _ _ _ _ kind := some (Commitment.Setups.keyed .nat kind)
  committing? _ _ _ _ _ kind := some (Commitment.Setups.keyedCommitting .nat kind)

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
  reader.verifier (jointAt 3) deployment context signature (hearerAt 3) (decisionAt 3 2)

/-- The prover that the reader gives of the stage at a deployment. -/
def prover (deployment : Deployment) (context : List Ty := []) : Option Resolved :=
  reader.prover (jointAt 3) deployment context signature (decisionAt 3 2) (speakerAt 3)

/-! ## The deployment names the commitment -/

/-- The bytes of the vector 5, 9, 4 at the offset 2, at the tree and at the payload in the clear. -/
def treeBytes : List UInt8 := [1, 135, 3, 9, 6, 23, 3, 9, 6, 23]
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

/-! ## The headers of the wrappers -/

/-- A function that nothing of the stage mentions. -/
def other : FunctionDecl := ⟨key% "note", ⟨0, []⟩, [], .bool, false, false⟩
/-- An operation that nothing of the stage mentions. Its key is the longest and so the last. -/
def ask : OperationDecl := ⟨.declared key% "a.question.to.the.caller", ⟨0, []⟩, [], .bool⟩
/-- A kind that nothing of the stage mentions. -/
def otherKind : KindDecl := { Run.kind with key := key% "another.vector" }

/-- The vocabulary of the stage with the three. -/
def wider : Vocabulary :=
  { jointAt 3 with
    functions := other :: (jointAt 3).functions
    operations := (jointAt 3).operations ++ [ask]
    kinds := (jointAt 3).kinds ++ [otherKind] }

-- The programs in that vocabulary are those in the vocabulary of the stage.
example : wider.check = .ok () := by decide +kernel
example : [tree, clear].map (fun deployment =>
      (reader.verifier wider deployment [] signature (hearerAt 3) (decisionAt 3 2),
        reader.prover wider deployment [] signature (decisionAt 3 2) (speakerAt 3))) =
    [tree, clear].map fun deployment => (verifier deployment, prover deployment) := by
  decide +kernel

/-- The keys of the operations in the header of a sender around the uses of a deployment, where it
leaves some operations to its caller. -/
def operations (deployment : Deployment) (left : List OperationKey) :
    Option (List OperationKey) := do
  let uses ← committingUsesOf served wider 0 deployment.providers
  let reader ← plainSetups 0 Core.unit (checkedUses uses)
  return (wrapperVocabulary wider 1 1 (checkedUses uses)
    (senderMentions uses left (lineRoot [7]) 0 1 1 reader)).operations.map (·.key)

-- The deployment and the operations that are left say which are declared, and the order is that of
-- the vocabulary.
example : [operations tree [], operations clear [], operations clear [ask.key]] =
    [some ((jointAt 3).operations.map (·.key)), some [(hash 1 1).key],
      some [(hash 1 1).key, ask.key]] := by decide +kernel

-- The verifier and the prover at the tree with the header that is chosen are checked code by the
-- laws, since those with the whole vocabulary in the header are.
example : ∀ verifier ∈ committedVerifier wider Run.uses [7] 0 1 1
    (.ofStage signature (hearerAt 3) (decisionAt 3 2)), verifier.checked wider = true :=
  fun _ given =>
  committedVerifier_checked (Option.some_get (by decide +kernel)).symm (by decide +kernel) given
example : ∀ prover ∈ committedProver wider (committingUses Run.runs Run.uses) [7] 0 1 1 signature
    (decisionAt 3 2) (speakerAt 3), prover.checked wider = true := fun _ given =>
  committedProver_checked (Option.some_get (by decide +kernel)).symm
    (Option.some_get (by decide +kernel)).symm (by decide +kernel) given

/-! ## Refused -/

-- Read: the three deployments. Not read: other sizes of the line; no provider; a unit that is not
-- served; the tree under another name of its hash.
example : [tree, clear, keyed].map reader.reads = [true, true, true] := by decide +kernel
example : [commitmentDeployment [7] 0 2 1 [⟨key% "vector", key% "tree", key% "nodes"⟩],
    commitmentDeployment [7] 0 1 2 [⟨key% "vector", key% "tree", key% "nodes"⟩],
    commitmentDeployment [7] 0 1 1 [], over (key% "flat") (key% "nodes"),
    over (key% "tree") (key% "none")].map reader.reads = List.replicate 5 false := by
  decide +kernel

/-- A deployment with one provider, which is for the other kind. -/
def elsewhere : Deployment :=
  commitmentDeployment [7] 0 1 1 [⟨otherKind.key, key% "clear", key% "none"⟩]

-- No program: a stage with a context; a provider of a kind that the vocabulary does not declare; a
-- use whose setup is a key.
example : [verifier tree [.nat], prover tree [.nat], verifier elsewhere, prover elsewhere,
    verifier keyed, prover keyed].map Option.isSome = List.replicate 6 false := by decide +kernel
-- Where the vocabulary declares that kind too, the kind of the stage has no provider: the wrappers
-- open the other kind alone, and are no checked code.
example : [reader.verifier wider elsewhere [] signature (hearerAt 3) (decisionAt 3 2),
    reader.prover wider elsewhere [] signature (decisionAt 3 2) (speakerAt 3)].map
      (fun program => (program.isSome, program.any (·.checked wider))) =
    List.replicate 2 (true, false) := by decide +kernel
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

/-! ## The deployment that choices ask for -/

/-- A commitment of a unit to a kind. -/
def committed (unit : Key) (arguments : List Nat) (kind : KindDecl := Run.kind) : CommitmentUse :=
  ⟨kind, ⟨unit, 1⟩, arguments, []⟩

/-- Choices of the line in the format 3, with slots of two bytes and with these commitments. -/
def asking (commitments : List CommitmentUse) : DeploymentChoices :=
  ⟨3, .line [7] ⟨key% "line", record.name, [2], []⟩, commitments, []⟩

-- The purpose, the format, the bytes of a slot and the capacity, each in its place, and for each
-- commitment the unit that is served, with the name of its hash, under the key of its kind.
example : commitmentDeployment? served (asking [committed (key% "tree") [1],
      committed (key% "clear") [] otherKind]) 5 =
    some (commitmentDeployment [7] 3 2 5 [⟨Run.kind.key, key% "tree", key% "nodes"⟩,
      ⟨otherKind.key, key% "clear", key% "none"⟩]) := by decide +kernel

-- A unit is served at its arguments: the tree at digests of one byte, and at no other number.
example : [[], [2], [1, 1]].map (fun arguments =>
    commitmentDeployment? served (asking [committed (key% "tree") arguments]) 5) =
      [none, none, none] := by decide +kernel

/-- What the choices of a tree at some arguments give at the units served: the name of the hash and
the arguments at which the reader takes the unit under this name; none where they give no
deployment. -/
def taken (served : List ServedUnit) (arguments : List Nat) : List (Key × List Nat) :=
  match commitmentDeployment? served (asking [committed (key% "tree") arguments]) 5 with
  | some deployment => deployment.providers.flatMap fun choice =>
    (servedBy served choice).toList.map fun entry => (choice.hash, entry.arguments)
  | none => []

/-- The tree served at digests of one byte, and at digests of two under the name of a hash. -/
def twice (hash : Key) : List ServedUnit :=
  [⟨HashTree.commitmentUnit, key% "nodes", [1]⟩, ⟨HashTree.commitmentUnit, hash, [2]⟩]

-- The tree served under two hashes at two arguments: the choices give the hash at which the reader
-- finds the tree at the arguments of the use.
example : [[1], [2], [3]].map (taken (twice (key% "wide"))) =
    [[(key% "nodes", [1])], [(key% "wide", [2])], []] := by decide +kernel
-- Under one hash the reader finds the first alone, so the choices give nothing at the arguments of
-- the second, and by the law there is no name of a hash at which it finds the tree there.
example : [[1], [2]].map (taken (twice (key% "nodes"))) = [[(key% "nodes", [1])], []] := by
  decide +kernel
example : ¬ ∃ hash entry, servedBy (twice (key% "nodes")) ⟨Run.kind.key, key% "tree", hash⟩ =
    some entry ∧ entry.arguments = [2] := fun found =>
  absurd (providerOf?_isSome (use := (committed (key% "tree") [2]).use).mpr found)
    (by decide +kernel)
-- The reader reads what the choices give, whatever they commit to.
example {commitments : List CommitmentUse} {deployment : Deployment}
    (asked : commitmentDeployment? served (asking commitments) 5 = some deployment) :
    (commitmentReader 2 5 served).reads deployment = true := by
  obtain ⟨_, ⟨⟩, reads, -⟩ := commitmentDeployment?_reads asked
  exact reads

-- Not compared: which unit the line is, here the transport of the library, whose own reader does
-- not read the deployment; and the version of a unit, here one that no record has.
example : (commitmentDeployment? served (asking [committed (key% "tree") [1]]) 5).map
    (fun deployment => [lineReader 2 5, commitmentReader 2 5 served].map (·.reads deployment)) =
      some [false, true] := by decide +kernel
example : commitmentDeployment? served (asking [⟨Run.kind, ⟨key% "tree", 2⟩, [1], []⟩]) 5 =
    commitmentDeployment? served (asking [committed (key% "tree") [1]]) 5 := by decide +kernel

-- A unit that is not served, alone and beside one that is; no commitment; and another carrier.
example : [asking [committed (key% "flat") []],
    asking [committed (key% "tree") [1], committed (key% "flat") [] otherKind], asking [],
    { asking [committed (key% "tree") [1]] with carrier := .channel },
    { asking [committed (key% "tree") [1]] with carrier := .transcript },
    { asking [committed (key% "tree") [1]] with
      carrier := .line [7] ⟨key% "line", record.name, [], []⟩ }].map
        (commitmentDeployment? served · 5) = List.replicate 6 none := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.Reader
