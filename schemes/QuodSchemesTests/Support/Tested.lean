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
prover, a claim with the proof that the prover gives of it, and the ways in which bytes are changed.
-/

namespace QuodSchemesTests.Support.ReleaseCases

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.RunCases

public meta section

def digestText (digest : DigestNumber) : String := "0x" ++ hex digest.write

/-- An instance of the release: the record of a text at static naturals, the instance and the prover
that are made of the two, and the name of the scheme in the names of its theorems. -/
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

/-- The verdict at an instance of the release, at the catalogue of the library. -/
def Released.verdict (released : Released) (claim proof : List UInt8) : Option Bool :=
  released.whole.verdict QuodLibrary.catalogue claim proof

/-- A claim at an instance with the proof that the prover gives of it, whether the verifier accepts
the proof, and the lines of the case. -/
structure Proved where
  claim : List UInt8
  proof : List UInt8
  accepted : Bool
  lines : List String

/-- A claim at an instance, with a witness of which the prover gives a proof. An error where it
gives none, and where the claim has no verdict. -/
def proved {v : Vocabulary} (I : Interpretation v) (released : Released)
    (claim witness : Val I.carrier) : Except String Proved := do
  let { whole, prover, .. } := released
  let choices := whole.deployment.choices
  let deployment ← deployed QuodLibrary.records whole.deployment.capacity choices.kinds choices.all
  let tag := runTag whole.digest []
  let program : Program := ⟨"", prover⟩
  let (some (.bytes proof), asked) ← runLines I deployment program "" whole.naturals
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
  return ⟨claim, proof, accepted, [s!"instance {digestText whole.digest}", s!"tag {digestText tag}",
    s!"prover {digestText prover.number}", s!"claim {hex claim}", s!"witness {hex witness}",
    s!"samples {asked.any (·.startsWith "asked ")}", s!"proof {hex proof}",
    s!"accepted {accepted}"]⟩

/-- Bytes of a claim and of a proof that are wrong for one scheme alone, by the name of what is
wrong with them, and their verdict: none where the bytes are no claim. -/
structure Refused where
  name : String
  claim : List UInt8
  proof : List UInt8
  verdict : Option Bool := some false

/-- What is tried at an instance: claims with the proofs that its prover gives, each with a name;
bytes that are wrong for this scheme alone; and strings of bytes that are given to its verifier in
the place of a claim and of a proof. -/
structure Tested where
  released : Released
  proofs : List (String × Proved)
  refused : List Refused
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

end

end QuodSchemesTests.Support.ReleaseCases
