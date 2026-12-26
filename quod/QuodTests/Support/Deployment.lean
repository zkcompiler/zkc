module

public import Quod.Description.Packing
public import Quod.Description.Linked
public import QuodTests.Description.Calls
public import QuodTests.Description.Thread

/-!
# One pair of byte wrappers for different groups

Exercise the check of code in hand and the interpreter. This example supplies ordinary
public messages and coin draws. It leaves the hash operation to the test and
assumes unit inputs at the designated verifiers.
-/

namespace QuodTests.Deployment

@[expose] public section

open Quod.Datum
open QuodTests.Description.Calls (quiet)

def unit := Core.unit
def emptyArgs : StaticArgs := ⟨[], []⟩
def call2 (k : Key) (a b : Nat) : Expression := .function k emptyArgs [a, b]

def hashOperation : OperationDecl := ⟨.declared key% "hash", ⟨0, []⟩, [.bytes], .bytes⟩
def byteVocabulary : Vocabulary where
  types := []
  functions := []
  operations := [hashOperation]
  kinds := []

def payload : Ty := .parameter 0 []
def stateType : Ty := .tuple [.bytes, .bytes]
def replyType : Ty := .tuple [stateType, payload]
def profile : Size := .parameter 0
def byteHeader : Header := ⟨byteVocabulary, [], [], [], []⟩

def receiveBody : Body := .mk [
  .compute .bytes (.project 0 0),
  .compute .bytes (.project 1 1),
  .compute (.variant [unit, .tuple [payload, .bytes]])
    (.function Core.formatRead.key ⟨[profile], [payload]⟩ [1]),
  .branch replyType .variant 0 [ending .reject replyType, .mk [
    .compute payload (.project 0 0),
    .compute .bytes (.project 1 1),
    .compute .bytes (.function Core.formatWrite.key ⟨[profile], [payload]⟩ [1]),
    .compute .bytes (call2 Core.bytesConcat.key 5 0),
    .compute stateType (.tuple [2, 0]),
    .compute replyType (.tuple [0, 4])] 0]] 0

def coinBody (onNone : Exit) : Body := .mk [
  .compute .bytes (.project 0 0),
  .compute .bytes (.project 1 1),
  .op .bytes hashOperation.key emptyArgs [0],
  .compute (.variant [unit, payload]) (.function Core.coinDecode.key ⟨[], [payload]⟩ [0]),
  .branch replyType .variant 0 [ending onNone replyType, .mk [
    .compute .bytes (.function Core.formatWrite.key ⟨[profile], [payload]⟩ [0]),
    .compute .bytes (call2 Core.bytesConcat.key 4 0),
    .compute stateType (.tuple [6, 0]),
    .compute replyType (.tuple [0, 3])] 0]] 0

/-- The verifier keeps the unconsumed proof and the bytes absorbed so far. -/
def receiver : Package :=
  { byteHeader with
    naturals := 1, parameters := [], state := stateType, uses := [hashOperation.key]
    operations := [(Core.receive.key, receiveBody), (Core.coin.key, coinBody .reject)] }

def sendBody : Body := .mk [
  .compute .bytes (.project 1 0),
  .compute .bytes (.project 2 1),
  .compute .bytes (.function Core.formatWrite.key ⟨[profile], [payload]⟩ [2]),
  .compute .bytes (call2 Core.bytesConcat.key 2 0),
  .compute .bytes (call2 Core.bytesConcat.key 2 1),
  .compute stateType (.tuple [1, 0]),
  .compute unit (.tuple []),
  .compute (.tuple [stateType, unit]) (.tuple [1, 0])] 0

/-- The prover builds the proof and the bytes absorbed so far. -/
def sender : Package :=
  { byteHeader with
    naturals := 1, parameters := [], state := stateType, uses := [hashOperation.key]
    operations := [(Core.send.key, sendBody), (Core.getCoin.key, coinBody .stop)] }

namespace Verifier

def claim : Ty := .parameter 0 []
def transcript : Ty := .parameter 1 []
def output : Ty := .parameter 2 []
def kept : Ty := .parameter 3 []
def witnesses : Ty := .parameter 4 []
def result : Ty := .tuple [transcript, output, kept]

def liveSlot : Signature := ⟨0, [claim, witnesses], result, [Core.coin.key, Core.receive.key]⟩

def decisionSlot : Signature := ⟨0, [claim, transcript], output, ⟨[], [.direct 0]⟩⟩

def wrapper : Def where
  vocabulary := byteVocabulary
  families := [⟨0, .data⟩, ⟨0, .any⟩, ⟨0, .any⟩, ⟨0, .any⟩, ⟨0, .any⟩]
  interfaces := [.queries]
  slots := [liveSlot, decisionSlot, ⟨0, [], witnesses, ⟨[], []⟩⟩]
  packages := [receiver.signature]
  signature := ⟨1, [.bytes, claim, .bytes], output, ⟨[hashOperation.key], [.direct 0]⟩⟩
  body := .mk [
    .compute .bytes (.function Core.formatWrite.key ⟨[profile], [.bytes]⟩ [2]),
    .compute .bytes (.function Core.formatWrite.key ⟨[profile], [claim]⟩ [2]),
    .compute .bytes (call2 Core.bytesConcat.key 1 0),
    .compute stateType (.tuple [3, 0]),
    .call witnesses 2 [] [],
    .run (.tuple [result, stateType]) (.mk [.call result 0 [] [6, 0]] 0) 0 [profile] [] 1,
    .compute result (.project 0 0),
    .compute transcript (.project 0 0),
    .compute stateType (.project 2 1),
    .compute .bytes (.project 0 0),
    .compute .bytes (.bytes ByteArray.empty),
    .compute .bool (.function Core.dataEq.key ⟨[], [.bytes]⟩ [1, 0]),
    -- Reject trailing bytes before the decision can stop or perform any operation.
    .branch output .boolean 0 [ending .reject output, .mk [.call output 1 [] [13, 4]] 0]] 0

end Verifier

namespace Prover

def claim : Ty := .parameter 0 []
def witnesses : Ty := .parameter 1 []
def result : Ty := .tuple [.parameter 2 [], .parameter 3 [], .parameter 4 []]

def liveSlot : Signature :=
  ⟨0, [claim, witnesses], result, ⟨[Core.send.key, Core.getCoin.key], [.direct 0]⟩⟩

def wrapper : Def where
  vocabulary := byteVocabulary
  families := [⟨0, .data⟩, ⟨0, .any⟩, ⟨0, .any⟩, ⟨0, .any⟩, ⟨0, .any⟩]
  interfaces := [.localOnly]
  slots := [liveSlot]
  packages := [sender.signature]
  signature := ⟨1, [.bytes, claim, witnesses], .bytes, ⟨[hashOperation.key], [.direct 0]⟩⟩
  body := .mk [
    .compute .bytes (.function Core.formatWrite.key ⟨[profile], [.bytes]⟩ [2]),
    .compute .bytes (.function Core.formatWrite.key ⟨[profile], [claim]⟩ [2]),
    .compute .bytes (call2 Core.bytesConcat.key 1 0),
    .compute .bytes (.bytes ByteArray.empty),
    .compute stateType (.tuple [0, 1]),
    .run (.tuple [result, stateType]) (.mk [.call result 0 [] [6, 5]] 0) 0 [profile] [] 0,
    .compute stateType (.project 0 1),
    .compute .bytes (.project 0 0)] 0

end Prover

/-- A list in increasing order of a number, with one item more at its place. The kernel computes
it. -/
def placed {Item : Type} (number : Item → Nat) (item : Item) : List Item → List Item
  | [] => [item]
  | next :: rest =>
    if number item ≤ number next then item :: next :: rest else next :: placed number item rest

def extend (v : Vocabulary) : Vocabulary :=
  { v with
    functions := byteVocabulary.functions.foldr (placed (·.key.code)) v.functions
    operations := byteVocabulary.operations.foldr
      (placed fun operation => (operation.key.listed?.map (·.code)).getD 0) v.operations }

/-- A verifier initializer for any number of unit witnesses. -/
def unitWitnesses (count : Nat) : Resolved :=
  let ty := Ty.tuple (List.replicate count unit)
  let init : Def := {
    vocabulary := byteVocabulary, families := [], interfaces := [], slots := [], packages := []
    signature := ⟨0, [], ty, quiet⟩
    body := .mk [.compute unit (.tuple []), .compute ty (.tuple (List.replicate count 0))] 0 }
  .mk init 0 [] [] [] []

def verifierPackage : ResolvedPackage := .mk receiver 0 [] [] [] []
def proverPackage : ResolvedPackage := .mk sender 0 [] [] [] []

structure Pair where
  prover : Resolved
  verifier : Resolved

def Pair.checked (v : Vocabulary) (pair : Pair) :=
  pair.prover.checked v && pair.verifier.checked v

/-- The count of numerals in the decision is the count before role addresses. -/
def install (roleCount verifierCount : Nat) (p v decision : Resolved) : Option Pair := do
  let .tuple [proverTranscript, proverOutput, proverResults] := p.signature.result | none
  let .tuple [transcript, output, verifierResults] := v.signature.result | none
  let [claim, inputs] := p.signature.parameters | none
  let [_, units] := v.signature.parameters | none
  let count := decision.signature.naturals
  let decisionArgs := (List.range count).map Size.parameter
  let liveArgs := decisionArgs ++ (List.range roleCount).map Size.literal
  let extras := p.signature.interface.keys.filter (fun k => !Core.isInteraction k)
  let prove := Resolved.mk Prover.wrapper count
    [claim, inputs, proverTranscript, proverOutput, proverResults] [extras]
    [(p, liveArgs)] [(proverPackage, [])]
  let begin := unitWitnesses verifierCount
  let verify := Resolved.mk Verifier.wrapper count
    [claim, transcript, output, verifierResults, units] [decision.signature.interface.keys]
    [(v, liveArgs), (decision, decisionArgs), (begin, [])] [(verifierPackage, [])]
  return ⟨prove, verify⟩

/-- A description in hand with at most one ordinary helper. -/
def small (d : Description) (helper : Option Def := none) : ResolvedDescription :=
  .mk d 0 [] [] (helper.toList.map fun code => (.mk code 0 [] [] [] [], [])) [] []

/-- The programs of both sides and the decision, of a description in hand that passes its check. -/
def sides (v : Vocabulary) (root : ResolvedDescription) : Option (List Resolved) := do
  guard (root.checked v)
  root.source.sides.mapM (root.program? v)

/-- Derive both groups and the public reading from one description in hand, and check
the installation, including the supplied packages and initializer. -/
def deploy (v : Vocabulary) (root : ResolvedDescription) : Option Pair := do
  let some [p, judges, decision] := sides v root | none
  guard root.source.publicCoin
  let signature := root.source.signature
  let pair ← install signature.roles.length signature.verifiers.length
    (← p.packWitnesses v) (← judges.packWitnesses v) decision
  guard (pair.checked v)
  return pair

end

end QuodTests.Deployment
