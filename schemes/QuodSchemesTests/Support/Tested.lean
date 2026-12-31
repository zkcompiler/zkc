module

public meta import Demonstrandum.Statement.Published.Verdict
public meta import QuodLibrary.Catalogue
public meta import QuodLibrary.Provers
public meta import QuodSchemes.Record
public meta import QuodSchemesTests.Support.RunCases

/-!
# An instance with what is tried there

What the modules share that say claims and proofs at instances, for the cases of the native command
(`QuodSchemesTests.Support.ReleaseCases`): the instance of a text at static naturals with its
prover, a claim with the proof that the prover gives of it, whether the relation holds of a claim
and a witness, the ways in which bytes are changed, and what of all this is an example
(`Tested.examples`).
-/

namespace QuodSchemesTests.Support.ReleaseCases

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.RunCases

public meta section

/-- An instance that something is tried at: the record of a text at static naturals, the instance
and the prover that are made of the two, and the name of the scheme in the names of its theorems. -/
structure Released where
  name : String
  text : Scheme
  naturals : List Nat
  whole : Quod.Datum.Instance
  prover : Resolved

/-- The instance of a text at static naturals and its prover, at the catalogue of the library. An
error where there is none. -/
def Released.of (name : String) (text : Scheme) (naturals : List Nat) :
    Except String Released := do
  let some (whole, prover) := text.made naturals QuodLibrary.catalogue QuodLibrary.provers
    | throw s!"{name}: the text has no instance at the naturals {naturals}"
  return ⟨name, text, naturals, whole, prover⟩

/-- The verdict at the instance, at the catalogue of the library. -/
def Released.verdict (released : Released) (claim proof : List UInt8) : Option Bool :=
  released.whole.verdict QuodLibrary.catalogue claim proof

/-- The uses of units in the deployment of the instance, with what each unit declares there. -/
def Released.uses (released : Released) : Except String Deployed :=
  let { capacity, choices, .. } := released.whole.deployment
  closed QuodLibrary.records capacity choices

/-- A claim at an instance with a witness, whether the prover samples there, the proof that it
gives, and whether the verifier accepts the proof. -/
structure Proved where
  claim : List UInt8
  witness : List UInt8
  samples : Bool
  proof : List UInt8
  accepted : Bool

/-- A claim at an instance, with a witness of which the prover gives a proof. An error where it
gives none, and where the claim has no verdict. -/
def proved {v : Vocabulary} (I : Interpretation v) (released : Released)
    (claim witness : Val I.carrier) : Except String Proved := do
  let { whole, prover, .. } := released
  let tag := runTag whole.digest []
  let program : Program := ⟨"", prover⟩
  let (some (.bytes proof), asked) ← runLines I (← released.uses) program "" whole.naturals
    [.bytes ⟨tag.write.toArray⟩, claim, witness] | throw "the prover gives no proof"
  let proof := proof.data.toList
  let ([_, claimType, witnessType], _) := groundTypes program whole.naturals
    | throw "a prover of another shape"
  let format := fun (type : GroundTy) (value : Val I.carrier) =>
    match decode I.carrier type value with
    | some typed => .ok (writeValue I.formats 0 _ typed)
    | none => .error "no value of its type"
  let claim ← format claimType claim
  let witness ← format witnessType witness
  let some accepted := released.verdict claim proof | throw "a claim has no verdict"
  return ⟨claim, witness, asked.any (·.startsWith "asked "), proof, accepted⟩

/-- Whether the relation of the scheme holds of a claim and a witness. An error where it gives no
Boolean. -/
def relates {v : Vocabulary} (I : Interpretation v) (released : Released)
    (claim witness : Val I.carrier) : Except String Bool := do
  let program : Program := ⟨"", released.text.relation⟩
  let (some (.bool holds), _) ← runLines I (← released.uses) program "" released.naturals
    [claim, witness] | throw "the relation gives no Boolean"
  return holds

/-- Bytes that are given to a verifier as a claim and as a proof, by a name that says what they are,
with the verdicts that they may have: the one that is none is of bytes that are no claim. -/
structure Example where
  name : String
  claim : List UInt8
  proof : List UInt8
  verdicts : List (Option Bool) := [some false]

/-- What is tried at an instance: claims with the proofs that its prover gives, each with a name;
bytes that are wrong for this scheme alone; and strings of bytes that are given to its verifier in
the place of a claim and of a proof. -/
structure Tested where
  released : Released
  proofs : List (String × Proved)
  refused : List Example
  pairs : List (List UInt8 × List UInt8)

/-- Bytes with the number that so many of them write at a place, the low byte first, changed to
another one. -/
def renumbered (bytes : List UInt8) (place width : Nat) (change : Nat → Nat) : List UInt8 :=
  let number := bytesNatural ((bytes.drop place).take width)
  bytes.take place ++ QuodLibrary.Arithmetic.naturalBytes width (change number) ++
    bytes.drop (place + width)

/-- Bytes with the lowest bit of the one at a place turned. -/
def turned (bytes : List UInt8) (place : Nat) : List UInt8 := bytes.modify place (· ^^^ 1)

/-- Bytes with a byte more, with a byte less, and none. -/
def lengths (bytes : List UInt8) : List (List UInt8) := [bytes ++ [0], bytes.dropLast, []]

/-- The bytes of a natural in a form that is longer than the one that is read: a digit of zero
after the others. -/
def longer (natural : List UInt8) : List UInt8 :=
  natural.dropLast ++ [natural.getLastD 0 + 128, 0]

/-! ## The examples at an instance -/

/-- The chunks at the front of bytes, up to a number of them. -/
def chunks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | more + 1, bytes => match Bytes.bytes.run bytes with
    | .ok (chunk, rest) => chunk :: chunks more rest
    | .error _ => []

/-- A proof with a bit of its first message turned, the lowest of the first byte. Where this is a
message too, the line is another one, and so are the coins. -/
def messageTurned (proof : List UInt8) : List UInt8 :=
  let chunks := chunks proof.length proof
  Bytes.writeBytes (turned (chunks.headD []) 0) ++ (chunks.drop 1).flatMap Bytes.writeBytes

/-- **A proof with its form damaged**, by what is done to it:

* `chunk-added`: a chunk of no bytes at the end;
* `chunk-cut`: the last chunk left out;
* `no-chunk`: no byte at all;
* `value-byte-added`: a byte of zero after the value in the last chunk;
* `value-byte-cut`: the last byte of the value in the last chunk left out;
* `byte-cut`: the last byte left out, and the length of its chunk as it was;
* `length-too-large`: the length of the last chunk one more than its bytes;
* `length-past-a-word`: the length of the first chunk with 2^64 added to it, so that 64 bits hold
  the right one;
* `length-in-long-form`: the length of the first chunk with a digit of zero after its own. -/
def damaged (proof : List UInt8) : List (String × List UInt8) :=
  let chunks := chunks proof.length proof
  let first := chunks.headD []
  let last := chunks.getLastD []
  let before := chunks.dropLast.flatMap Bytes.writeBytes
  let after := first ++ (chunks.drop 1).flatMap Bytes.writeBytes
  [("chunk-added", proof ++ [0]), ("chunk-cut", before), ("no-chunk", []),
    ("value-byte-added", before ++ Bytes.writeBytes (last ++ [0])),
    ("value-byte-cut", before ++ Bytes.writeBytes last.dropLast), ("byte-cut", proof.dropLast),
    ("length-too-large", before ++ Bytes.writeNatural (last.length + 1) ++ last),
    ("length-past-a-word", Bytes.writeNatural (first.length + 2 ^ 64) ++ after),
    ("length-in-long-form", longer (Bytes.writeNatural first.length) ++ after)]

/-- **The examples at an instance** of a scheme: the claims that its prover gives a proof of, each
with it; the first claim with this proof and a bit of its first message turned; bytes that are wrong
for this scheme alone; the first claim with this proof damaged; and the first proof with bytes that
are no claim, the first one with a byte after it and without its last byte. Where the proof has no
byte, a cut leaves it as it is, and that is no example. An error where there is no proof, and where
the first one is not accepted. -/
def Tested.examples (tested : Tested) : Except String (List Example) := do
  let (_, first) :: _ := tested.proofs | throw "an instance has no proof"
  unless first.accepted do throw "the first proof of an instance is not accepted"
  let broken := (damaged first.proof).filter fun (_, proof) =>
    !(first.proof.isEmpty && proof.isEmpty)
  return tested.proofs.map (fun (name, one) => ⟨name, one.claim, one.proof, [some one.accepted]⟩) ++
    [⟨"bit-turned", first.claim, messageTurned first.proof, [some true, some false]⟩] ++
    tested.refused ++
    broken.map (fun (name, proof) => { name, claim := first.claim, proof }) ++
    [⟨"claim-byte-added", first.claim ++ [0], first.proof, [none]⟩,
      ⟨"claim-byte-cut", first.claim.dropLast, first.proof, [none]⟩]

end

end QuodSchemesTests.Support.ReleaseCases
