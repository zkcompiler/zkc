module

meta import Demonstrandum.Semantics.Spec.Eval
meta import DemonstrandumTests.Support.Unwritten
meta import QuodTests.Support.Deployment
meta import QuodTests.Support.ProtocolStore

/-!
# Execution through one pair of byte wrappers

The sender proposes a bit. Every verifier draws a bit. The decision requires
agreement with each draw. Feed the hash operation a list of answers, recording
the actual preimages. This tests execution and gives no law about hashing.
-/

namespace DemonstrandumTests.Semantics.Packing

open Quod.Datum QuodTests.Deployment QuodTests.ProtocolStore Demonstrandum
open QuodTests.Description.Calls (words quiet)

meta section

def equal : Def where
  vocabulary := words
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], .bool, quiet⟩
  body := .mk [.branch .bool .boolean 1 [
    .mk [.branch .bool .boolean 0 [
      .mk [.compute .bool (.boolean true)] 0,
      .mk [.compute .bool (.boolean false)] 0]] 0,
    .mk [] 0]] 0

def judge (input : Ty := unit) : Role := ⟨true, input, unit, quiet, [Core.coin.key], []⟩

def play (two : Bool) (extra : Ty := unit) : Description :=
  let roles := [⟨false, .bool, unit, quiet, [Core.send.key], []⟩, judge] ++
    (if two then [judge extra] else [])
  let last := if two then 2 else 1
  let checks : List Step := if two then
      [.coin 2 .bool, .tell 0 [] [2, 1], .tell 0 [] [2, 0]]
    else [.tell 0 [] [1, 0]]
  { vocabulary := words, families := [], interfaces := [], slots := [equal.signature]
    packages := [], protocols := []
    signature := ⟨0, roles, unit, unit, .tuple (List.replicate roles.length .bool), quiet⟩
    body := .mk ([.send 0 .bool last, .coin 1 .bool] ++ checks ++
      [.shared (.compute unit (.tuple []))]) (List.replicate (roles.length + 1) 0) }

-- The protocol accepts a non-unit designated input. The initializer cannot supply it.
#guard (play true .bool).publicCoin &&
  ((small (play true .bool) equal).programsFor byteVocabulary entry Description.sides).isSome &&
  (deploy byteVocabulary (small (play true .bool) equal) entry).isNone

def carrier : Carriers := fun _ => Unit
def model : Interpretation byteVocabulary where
  checked := rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  functions := (
    (FunctionMeaning.total fun _ args =>
      decide ((show ByteArray from args.1).data = (show ByteArray from args.2.1).data)),
    (FunctionMeaning.total fun _ args =>
      (show ByteArray from args.1) ++ (show ByteArray from args.2.1)), ())

abbrev Value := Val model.carrier

abbrev Trace := Except Ending Value × List ByteArray

/-- Treat any unsupplied or unexpected operation as a test failure. -/
def execute (answers : List ByteArray) : Process model Value → Trace
  | .pure a => (.ok a, [])
  | .liftBind (.inl op) next =>
    if op.declaration.key = hashOperation.key then
      match encodeAll model.carrier _ op.arguments, answers with
      | [.bytes input], digest :: more =>
        match decode model.carrier op.reply (.bytes digest) with
        | some value =>
          let (out, lines) := execute more (next value)
          (out, input :: lines)
        | none => (.error .fault, [])
      | _, _ => (.error .fault, [])
    else (.error .fault, [])
  | .liftBind (.inr why) _ => (.error why, [])

def tag := "demo".toUTF8

def data (b : Bool) : ByteArray := ⟨#[if b then 1 else 0]⟩

def prove (pair : Pair) (answers : List ByteArray) (inputs : List Value) : Trace :=
  execute answers (meaning model pair.prover [0] [.bytes tag, .tuple [], .tuple inputs])

def verify (pair : Pair) (answers : List ByteArray) (proof : ByteArray)
    (label : ByteArray := tag) : Trace :=
  execute answers (meaning model pair.verifier [0] [.bytes label, .tuple [], .bytes proof])

def agrees (result : Except Ending Value) (accept : Bool) : Bool :=
  match result with
  | .ok (.tuple []) => accept
  | .error .reject => !accept
  | _ => false

def stopped (result : Except Ending Value) : Bool :=
  match result with
  | .error .stop => true
  | _ => false

def roundTrip (pair : Pair) (proposal : Bool) (coins : List Bool) : Bool := Id.run do
  let answers := coins.map data
  let (.ok (.bytes proof), lines) := prove pair answers [.bool proposal] | return false
  let (out, seen) := verify pair answers proof
  let other := "demo-2".toUTF8
  let (changed, otherLines) := verify pair answers proof other
  -- A framed tag, the empty unit claim and the proposal precede the first draw.
  let first : ByteArray := ⟨#[4]⟩ ++ tag ++ proof
  let another : ByteArray := ⟨#[6]⟩ ++ other ++ proof
  let expected := fun (start : ByteArray) => match answers with
    | [a, _] => [start, start ++ a]
    | _ => [start]
  let accept := coins.all (· == proposal)
  return proof == data proposal && agrees out accept && agrees changed accept &&
    lines == seen && lines == expected first && otherLines == expected another

def attempts (two : Bool) (test : Def := equal) :=
  deploy byteVocabulary (small (play two) test) entry

#guard [false, true].all fun two => Id.run do
  let some pair := attempts two | return false
  let draws := if two then [[false, false], [false, true], [true, false], [true, true]]
    else [[false], [true]]
  return [false, true].all fun proposal => draws.all (roundTrip pair proposal)

-- An empty or ill-formed proof fails before any draws. A trailing byte fails after
-- the draws and before a deferred decision that would otherwise stop.
def badInputs (two : Bool) : Bool := Id.run do
  let some pair := attempts two | return false
  let some veto := attempts two { equal with body := ending .stop .bool } | return false
  let answers := List.replicate (if two then 2 else 1) (data false)
  for target in [pair, veto] do
    for proof in [ByteArray.empty, ⟨#[2]⟩] do
      let (.error .reject, []) := verify target answers proof | return false
    let (.error .reject, lines) := verify target answers ⟨#[0, 1]⟩ | return false
    unless lines.length == answers.length do return false
  for i in List.range answers.length do
    let short := answers.take i ++ [ByteArray.empty]
    let (.error .stop, sent) := prove pair short [.bool false] | return false
    let (.error .reject, seen) := verify pair short (data false) | return false
    unless sent == seen && sent.length == i + 1 do return false
  return stopped (verify veto answers (data false)).1

#guard badInputs false && badInputs true

-- A side with zero roles still has a tuple of inputs and hears the public draw.
def alone : Description := {
  play false with
    slots := []
    signature := ⟨0, [judge], unit, unit, .tuple [.bool], quiet⟩
    body := .mk [.coin 0 .bool] [2, 1] }

#guard Id.run do
  let some pair := deploy byteVocabulary (small alone) entry | return false
  let answers := [data true]
  let (.ok (.bytes proof), [input]) := prove pair answers [] | return false
  let (.ok (.tuple []), [other]) := verify pair answers proof | return false
  return proof == ByteArray.empty && input == other

-- Two static calls of the same child in a round share code on both sides.
-- Each occurrence must still send, draw, and check its own bit.
def repeated : Store :=
  let child := play false
  let base := play true
  let wire := child.signature.transcript
  let rounds := Size.parameter 0
  let parent : Description := { base with
    slots := []
    protocols := [child.signature]
    signature := { base.signature with
      naturals := 1, transcript := .tuple [.sequence (.tuple [wire, wire]) rounds] }
    body := .mk [
      .loop rounds [] [] (.mk [
        .invoke 0 [] [0, 1] 3 [2, 1] unit [unit, unit] wire,
        .invoke 0 [] [0, 2] 7 [6, 4] unit [unit, unit] wire] [])] [4, 4, 4, 4] }
  ⟨[instanceOf "main" [] [edge "draw"], (raw "main", .description parent),
    instanceOf "draw" [edge "match"], (raw "draw", .description child)] ++ item "match" equal⟩

def repeatedRound (pair : Pair) (rounds : Nat) : Bool := Id.run do
  let count := 2 * rounds
  let draws := List.replicate count (data true)
  let runProver := meaning model pair.prover [rounds, 0]
    [.bytes tag, .tuple [], .tuple [.bool true]]
  let (.ok (.bytes proof), sent) := execute draws runProver | return false
  unless proof.data.toList == List.replicate count 1 && sent.length == count do return false
  let runVerifier := meaning model pair.verifier [rounds, 0]
    [.bytes tag, .tuple [], .bytes proof]
  let (.ok (.tuple []), seen) := execute draws runVerifier | return false
  unless sent == seen do return false
  for i in List.range count do
    let (.error .reject, changed) := execute (draws.set i (data false)) runVerifier | return false
    unless changed.length == count do return false
  return true

#guard match deploy byteVocabulary repeated entry with
  | some pair => [0, 1, 3].all (repeatedRound pair)
  | none => false

/-! ## A nonempty public input

The tag, claim and message have the same type. Check each segment of the preimage
against independently framed inputs, including both sides of the change in length
encoding at 128. A unit claim alone could not detect its omission. -/

def equalBytes : Def := { equal with
  vocabulary := byteVocabulary
  signature := ⟨0, [.bytes, .bytes], .bool, quiet⟩
  body := .mk [.compute .bool (call2 key% "bytes.eq" 1 0)] 0 }

def echo : Description := { play false with
  vocabulary := byteVocabulary
  slots := [equalBytes.signature]
  signature := ⟨0, [⟨false, .bytes, unit, quiet, [Core.send.key], []⟩, judge],
    .bytes, .bytes, .tuple [.bytes, .bool], quiet⟩
  body := .mk [
    .send 0 .bytes 1,
    .coin 1 .bool,
    .tell 0 [] [4, 1],
    .shared (.compute unit (.tuple []))] [5, 0, 0] }

def frames : List (ByteArray × ByteArray) :=
  let short := ByteArray.mk (Array.replicate 127 42)
  let long := ByteArray.mk (Array.replicate 128 42)
  [(ByteArray.empty, ⟨#[0]⟩), ("a".toUTF8, ⟨#[1, 97]⟩), ("b".toUTF8, ⟨#[1, 98]⟩),
    ("ab".toUTF8, ⟨#[2, 97, 98]⟩), (short, ⟨#[127]⟩ ++ short), (long, ⟨#[128, 1]⟩ ++ long)]

#guard Id.run do
  let some pair := deploy byteVocabulary (small echo equalBytes) entry | return false
  for (label, first) in frames do
    for (claim, second) in frames do
      let read := fun proof => execute [data false]
        (meaning model pair.verifier [0] [.bytes label, .bytes claim, .bytes proof])
      for (witness, third) in frames do
        let (.ok (.bytes proof), [sent]) := execute [data false]
            (meaning model pair.prover [0] [.bytes label, .bytes claim, .tuple [.bytes witness]]) |
          return false
        unless proof == third && sent == first ++ second ++ third do return false
        let (out, [seen]) := read proof | return false
        unless sent == seen do return false
        match out with
        | .ok (.bytes value) => unless witness == claim && value == claim do return false
        | .error .reject => unless witness != claim do return false
        | _ => return false
        let (.error .reject, [also]) := read (proof ++ ⟨#[0]⟩) | return false
        unless also == sent do return false
      for proof in [ByteArray.empty, ⟨#[128, 0]⟩, ⟨#[1]⟩, ⟨#[128, 1, 0]⟩] do
        let (.error .reject, []) := read proof | return false
  return true

end

end DemonstrandumTests.Semantics.Packing
