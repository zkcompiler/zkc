module

public import QuodLibraryTests.Transport.Opening.InHand

/-! Programs that serve the kind of the stage from packages of their own, in the two wrappers in
hand.

A package of a wrapper in hand holds the kinds of the uses, and the handles of a kind are the
places in what it keeps. A program that fills a slot of the wrapper may run bodies under packages of
its own, and a package that serves a kind may make a handle of it from any name. Such a program
would have a handle that the wrapper's package did not make, or answers to a query that no
evidence was checked for.

**Refused** (`refused`). A hearer and a speaking group that make the handle of the transcript
themselves, a decision that asks a handle that it made, and a decision that answers the kind's query
itself are each checked code in the stage's vocabulary (`alone`), and their interfaces show nothing
of what they serve themselves. Around each of them the wrapper in hand is not checked code, by the
rule that no filler of a definition with a package that holds a kind reaches a package that serves
the kind and does not hold it (`Quod.Datum.Header.fillersApart`).

**The control** (`kept`). Around two decisions with the interfaces of the two refused that have no
package, the wrapper is checked code. -/

namespace QuodLibraryTests.Transport.Opening.OwnHandles

open Quod.Datum
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage
open QuodLibraryTests.Transport.Opening QuodLibraryTests.Commitment.Premises

@[expose] public section

/-! ## Programs with a package of their own -/

/-- The type of a position of the stage. -/
def position : Ty := .bounded (.literal 3)

/-- A package of one operation of the stage's kind, with its body: it has no state, and it holds no
kind. -/
def serving (action : KindOperation) (body : Body) : Package where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := Core.unit
  uses := ⟨[], []⟩
  operations := [(.ofKind vectorUse action, body)]

/-- The package that makes the handle of a name at the `receive` of the kind. -/
def naming (name : Nat) : Package := serving .receive (.mk [
  .compute .nat (.natural (.literal name)),
  .compute vectorHandle (.namedHandle vectorUse ⟨[], []⟩ 0),
  .compute (.tuple [Core.unit, vectorHandle]) (.tuple [2, 0])] 0)

/-- The package that makes the handle of the name zero at the `send` of the kind. -/
def sending : Package := serving .send (.mk [
  .compute .nat (.natural (.literal 0)),
  .compute vectorHandle (.namedHandle vectorUse ⟨[], []⟩ 0),
  .compute (.tuple [Core.unit, vectorHandle]) (.tuple [3, 0])] 0)

/-- The package that answers zero at every query of the kind. -/
def answering : Package := serving .query (.mk [
  .compute .nat (.natural (.literal 0)),
  .compute (.tuple [Core.unit, .nat]) (.tuple [3, 0])] 0)

/-- A program in hand of the stage's vocabulary, with packages of its own. -/
def program (packages : List Package) (parameters : List Ty) (result : Ty)
    (keys : List OperationKey) (statements : List Statement) : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := packages.map (·.signature)
        signature := ⟨0, parameters, result, ⟨keys, []⟩⟩
        body := .mk statements 0 } 0 [] [] []
    (packages.map fun package => (.mk package 0 [] [] [] [], []))

/-- A handle that an operation of the program's own package gives, as the last of the statements. -/
def made (action : KindOperation) (arguments : List Nat) : List Statement := [
  .compute Core.unit (.tuple []),
  .run (.tuple [vectorHandle, Core.unit])
    (.mk [.op vectorHandle (.ofKind vectorUse action) ⟨[], []⟩ arguments] 0) 0 [] [] 0,
  .compute vectorHandle (.project 0 0)]

/-- A hearer that hears no commitment: it makes the handle of its transcript itself. -/
def hearer : Resolved := program [naming 0] [Core.unit] (transcriptAt 3) [Core.coin.key]
  (made .receive [] ++ [
    .op position Core.coin.key ⟨[], [position]⟩ [],
    .compute (transcriptAt 3) (.tuple [1, 0])])

/-- A decision that asks, at the position drawn, the handle of a name that it makes itself. -/
def asking (name : Nat) : Resolved :=
  program [naming name] [Core.unit, transcriptAt 3] Core.unit [.ofKind vectorUse .query]
    (made .receive [] ++ [
      .compute position (.project 3 1),
      .op .nat (.ofKind vectorUse .query) ⟨[], []⟩ [1, 0],
      .compute Core.unit (.tuple [])])

/-- A decision that asks the handle heard, and answers the query itself. -/
def deciding : Resolved :=
  program [answering] [Core.unit, transcriptAt 3] Core.unit [] [
    .compute vectorHandle (.project 0 0),
    .compute position (.project 1 1),
    .compute Core.unit (.tuple []),
    .run (.tuple [.nat, Core.unit])
      (.mk [.op .nat (.ofKind vectorUse .query) ⟨[], []⟩ [2, 1]] 0) 0 [] [] 0,
    .compute Core.unit (.tuple [])]

/-- A speaking group that sends no vector: it makes the handle of its transcript itself. -/
def speaker : Resolved :=
  program [sending] [Core.unit, vectorAt 3] (spokenAt 3) [Core.getCoin.key]
    (made .send [1] ++ [
      .op position Core.getCoin.key ⟨[], [position]⟩ [],
      .compute (transcriptAt 3) (.tuple [1, 0]),
      .compute Core.unit (.tuple []),
      .compute (.tuple []) (.tuple []),
      .compute (spokenAt 3) (.tuple [2, 1, 0])])

/-! ## In the wrappers in hand -/

/-- The verifier in hand at the tree, around a hearer and a decision. -/
def verifierOf (hearer decision : Resolved) : Resolved :=
  verifierInHand (jointAt 3) Run.uses Run.root 0 1 1 hearer decision Tree.reader 0 verifierTypes

/-- The sender in hand at the tree, around a speaking group. -/
def senderOf (speaker : Resolved) : Resolved :=
  senderInHand (jointAt 3) Run.committed [] Run.root 0 1 1 speaker (decisionAt 3 2) Tree.reader 0 []
    senderTypes

/-- Whether no filler of code in hand reaches a package that serves a kind that a package of the
code holds, and does not hold it. -/
def apart : Resolved → Bool
  | .mk code _ _ _ slots packages => code.toHeader.fillersApart slots packages

/-- **Each of the programs alone is checked code.** -/
theorem alone : [hearer, asking 0, asking 1, deciding, speaker].map (·.checked (jointAt 3)) =
    List.replicate 5 true := by decide +kernel

/-- The wrappers in hand around the programs: the verifier around the hearer and around each of the
decisions, and the sender around the speaking group. -/
def wrapped : List Resolved :=
  [verifierOf hearer (decisionAt 3 2), verifierOf (hearerAt 3) (asking 0),
    verifierOf (hearerAt 3) (asking 1), verifierOf (hearerAt 3) deciding, senderOf speaker]

/-- **Around none of them is the wrapper in hand checked code**, and each breaks the rule on
packages that serve a kind that another holds. -/
theorem refused : wrapped.map (·.checked (jointAt 3)) = List.replicate 5 false ∧
    wrapped.map apart = List.replicate 5 false := by decide +kernel

/-! ## The control: the same interfaces without a package -/

/-- A decision that asks nothing, with the empty interface of `deciding`. -/
def idle : Resolved :=
  program [] [Core.unit, transcriptAt 3] Core.unit [] [.compute Core.unit (.tuple [])]

example : idle.signature = deciding.signature ∧
    (decisionAt 3 2).signature = (asking 0).signature := by decide +kernel

/-- **Around decisions of the same signatures that have no package the wrapper is checked code.** -/
theorem kept : [verifierOf (hearerAt 3) idle, verifierOf (hearerAt 3) (decisionAt 3 2)].map
    (·.checked (jointAt 3)) = [true, true] := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.OwnHandles
