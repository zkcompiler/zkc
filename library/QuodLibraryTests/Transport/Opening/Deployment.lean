module

public import QuodLibraryTests.Commitment.Setups
public import QuodLibraryTests.Transport.Opening.InHand
public import QuodLibrary.Transport.Opening.Header
public import QuodLibrary.Transport.Opening.Wrapper
public import QuodLibrary.Catalogue
public import QuodLibrary.Provers
import Quod.Datum.Equality
import QuodLibrary.Transport.Chosen
import QuodLibrary.Transport.Opening.Generated

/-! The deployment over the line with commitments (`committedDeployment`), at the stage of the
tests.

One stage is deployed with three commitments to its kind: the tree at digests of one byte, the
payload in the clear, and a code that takes a key as its setup. The uses of the deployment say the
commitment, and nothing else of the stage changes: the prover that is made at the tree writes the
bytes that the wrappers write at the tree in `Run`, the one at the payload in the clear those at the
payload in the clear, and the verifier at each accepts its own bytes and refuses the other's.

**The headers.** What the vocabulary of a scheme declares and nothing of its deployment, its kinds
or its verifier mentions leaves the two programs as they are: a function, an operation, a kind. At
the tree a wrapper declares the hash of the line and the two of the tree, and at the payload in the
clear the hash of the line alone; the operations that the sender leaves to its caller are declared
with these.

**Refused.** The deployment makes no program where the stage has a context, at no use, where the
vocabulary does not declare the kind of a use as the use has it, and at the code that takes a key,
since a deployment names no part of the claim (`plainSetups`). It makes a verifier and no prover
where what a prover runs of a use does not go with the code of the use. Where a kind of the stage
has no use and another has one, what it makes is no checked code.

What it says of itself is said here too: that it commits to the kinds of its uses, and that a coin
is drawn as the line draws it.

Last, the deployment that the library's catalogue makes of an author's choices over the line which
commit to the kind of the stage (`deployment_of_commitments`): the tree and the payload in the
clear, each by the name of its unit. Where the choices name a unit that is not there, a version that
is not there or a wrong number of arguments, no program is made. -/

namespace QuodLibraryTests.Transport.Opening.Deployment

open Quod.Datum Demonstrandum QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt transcriptAt)
open QuodLibraryTests.Commitment.Premises (proofOf verdictOf)
open QuodLibraryTests.Commitment.Setups (keyedCommitted)

@[expose] public section

/-- The deployment over the line at the purpose of one byte, one slot of one byte and some uses, in
a vocabulary, where a primitive type has as many values as `sizes` says. -/
def over (uses : List CommittingUse) (whole : Vocabulary := jointAt 3)
    (sizes : Key → Option Nat := fun _ => none) : Deployment :=
  committedDeployment whole uses [7] 0 1 1 sizes

/-- The deployment at the tree. -/
def tree : Deployment := over Run.committed
/-- The deployment at the payload in the clear. -/
def clear : Deployment := over Run.clearCommitted
/-- The deployment at the code that takes a key. -/
def keyed : Deployment := over keyedCommitted

/-- The signature of the stage as a deployment reads it: the claim, the output and the transcript.
It lists no role, since the stage's speaking group is written by hand and takes no natural of a
role. -/
def signature : DescriptionSignature where
  naturals := 0
  roles := []
  claim := Core.unit
  output := Core.unit
  transcript := transcriptAt 3
  decisionInterface := ⟨[.ofKind (key% "vector") .query], []⟩

/-- The verifier that a deployment makes of the stage. -/
def verifier (deployment : Deployment) (context : List Ty := []) : Option Resolved :=
  deployment.verifier context (.ofStage signature (hearerAt 3) (decisionAt 3 2))

/-- The prover that a deployment makes of the stage. -/
def prover (deployment : Deployment) (context : List Ty := []) : Option Resolved :=
  deployment.prover context signature (decisionAt 3 2) (speakerAt 3)

/-! ## The uses name the commitment -/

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
example : [Run.committed, Run.clearCommitted].map (fun uses =>
      (verifier (over uses wider), prover (over uses wider))) =
    [tree, clear].map fun deployment => (verifier deployment, prover deployment) := by
  decide +kernel

/-- The keys of the operations in the header of a sender around some uses, where it leaves some
operations to its caller. -/
def operations (uses : List CommittingUse) (left : List OperationKey) :
    Option (List OperationKey) := do
  let reader ← plainSetups 0 Core.unit (checkedUses uses)
  return (wrapperVocabulary wider 1 1 (checkedUses uses)
    (senderMentions uses left (lineRoot [7]) 0 1 1 reader)).operations.map (·.key)

-- The uses and the operations that are left say which are declared, and the order is that of the
-- vocabulary.
example : [operations Run.committed [], operations Run.clearCommitted [],
      operations Run.clearCommitted [ask.key]] =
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

/-- The other kind committed to in the clear. -/
def elsewhere : List CommittingUse :=
  [⟨⟨otherKind, Clear.code [] [] otherKind⟩, Clear.committing [] [] otherKind⟩]

/-- The tree for the kind of the stage at another payload. -/
def misfit : List CommittingUse :=
  Run.committed.map fun use => { use with kind := { use.kind with payload := .nat } }

-- No program: a stage with a context; no use; a use of a kind that the vocabulary does not declare,
-- or declares at another payload; a use whose setup is a key, though its code serves the kind.
example : [verifier tree [.nat], prover tree [.nat], verifier (over []), prover (over []),
    verifier (over elsewhere), prover (over elsewhere), verifier (over misfit),
    prover (over misfit), verifier keyed, prover keyed].map Option.isSome =
      List.replicate 10 false := by decide +kernel
example : keyedCommitted.all (fun use => use.code.serves (jointAt 3) use.kind) = true := by
  decide +kernel
-- A verifier and no prover: what a prover runs of the payload in the clear, beside the code of the
-- tree.
example : let mixed := over (Run.committed.map fun use =>
      { use with committing := Clear.committing [] [] Run.kind })
    ((verifier mixed).isSome, (prover mixed).isSome) = (true, false) := by decide +kernel
-- Where the vocabulary declares the other kind too, the kind of the stage has no use: the wrappers
-- open the other kind alone, and are no checked code.
example : [verifier (over elsewhere wider), prover (over elsewhere wider)].map
      (fun program => (program.isSome, program.any (·.checked wider))) =
    List.replicate 2 (true, false) := by decide +kernel

/-! ## What the deployment says of itself -/

-- It commits to the kinds of its uses, in their order.
example : [tree, over elsewhere, over (Run.committed ++ elsewhere) wider, over []].map (·.kinds) =
    [[Run.kind.key], [otherKind.key], [Run.kind.key, otherKind.key], []] := by decide +kernel
-- A coin is drawn as the line draws it: from one byte, of a primitive type with sixteen values, and
-- not of one with no number of values.
example : [fun _ => some 16, fun _ => none].map (fun sizes =>
    (over Run.committed (sizes := sizes)).decodes (.primitive (key% "scalar"))) =
      [true, false] := by decide +kernel

/-! ## The deployment that choices ask for -/

/-- Choices of the line in the format 3, with slots of two bytes, and with a unit at some arguments
as the commitment to the kind of the stage. -/
def asking (unit : UnitName) (arguments : List Nat) : DeploymentChoices :=
  ⟨3, .line [7] ⟨key% "line", record.name, [2], [.named key% "shake128"]⟩,
    [⟨Run.kind, unit, arguments, []⟩], []⟩

/-- The kind of the stage by a tree in the format 3, at digests of 32 bytes. -/
def wideTree : List CommittingUse := (HashTree.shape? Run.kind).toList.map fun layout =>
  ⟨⟨Run.kind, HashTree.code Run.kind.key 3 32 [] Run.kind layout⟩,
    HashTree.committing Run.kind.key 3 32 [] Run.kind layout⟩

/-- What the library's units declare together for choices, at blocks of five coins. -/
def declared (choices : DeploymentChoices) : Vocabulary :=
  PlacedUnit.vocabulary choices.kinds ((choices.all.mapM (catalogue.place 5)).getD [])

-- The purpose, the format, the bytes of a slot and the capacity, each in its place, and the uses
-- that the two units give, in what they declare together with the line.
example (sizes : Key → Option Nat) :
    catalogue.deployment provers (asking HashTree.record.name [32]) 5 sizes =
      committedDeployment (declared (asking HashTree.record.name [32])) wideTree [7] 3 2 5 sizes :=
  deployment_of_commitments rfl rfl rfl rfl rfl rfl rfl (List.cons_ne_nil _ _) sizes
example (sizes : Key → Option Nat) :
    catalogue.deployment provers (asking Clear.record.name []) 5 sizes =
      committedDeployment (declared (asking Clear.record.name [])) Run.clearCommitted [7] 3 2 5
        sizes :=
  deployment_of_commitments rfl rfl rfl rfl rfl rfl rfl (List.cons_ne_nil _ _) sizes

/-- Whether the library's catalogue makes of choices a verifier and a prover of the stage. -/
def makes (choices : DeploymentChoices) : Bool × Bool :=
  let deployment := catalogue.deployment provers choices 5 fun _ => none
  ((verifier deployment).isSome, (prover deployment).isSome)

-- By the name of a unit: the tree, and the payload in the clear.
example : [asking HashTree.record.name [32], asking Clear.record.name []].map makes =
    [(true, true), (true, true)] := by decide +kernel
-- No program: the tree at no number, and at two; the payload in the clear at a number; a unit that
-- is not there; and a version that is not there.
example : [asking HashTree.record.name [], asking HashTree.record.name [32, 32],
    asking Clear.record.name [32], asking ⟨key% "absent", 1⟩ [],
    asking { HashTree.record.name with version := 2 } [32]].map makes =
      List.replicate 5 (false, false) := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.Deployment
