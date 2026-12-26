module

public import QuodSchemes.EqualRatioLine.Installation
public import QuodLibraryTests.Support.FixedRun
public import QuodLibraryTests.Support.Primes
public import Demonstrandum.Bridge.Line.Address

/-! Both programs of equal ratio over the line, run at bytes with no probability.

The premises of the scheme are decided here at the two widths of the tests: 8 bytes, the least slot
that reduces to a number of elements of 31 bits, and 64 bytes, the least for 255 bits.

In a run a fixed function of the line, the bytes of the one slot, is in place of the line's hash
(`QuodLibraryTests.FixedRun.lineHash`), a given nonce is the prover's sample (`sampleHandler`), and
each line that is asked is noted (`prove`, `verify`).

The line that is asked, the coin and the bytes of a proof are also computed beside the programs,
from the frames of the line and arithmetic on naturals (`Residues`). The claims are of the two bases
3 and 5. -/

namespace QuodSchemesTests.EqualRatioLine

open Demonstrandum Quod.Datum QuodLibrary.Transport QuodSchemes.EqualRatioLine
open QuodLibrary.Arithmetic (Presented carrier)
open QuodLibraryTests.FixedRun (Handler lineHash lineSeed linesOf)

@[expose] public section

/-! ## The premises at the two widths -/

/-- What is decided at a slot of 8 bytes. -/
theorem narrow : Decided 8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- What is decided at a slot of 64 bytes. -/
theorem wide : Decided 64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## A run with no probability -/

/-- A hash of the runs: of a line, the bytes of the one slot of its seed. -/
abbrev Hash (width : Nat) := List UInt8 → Fin width → Fin 256

/-- The hash whose slot is the one that the fixed function of the tests gives a line at the offset
zero. -/
def mixed {width : Nat} : Hash width := fun line => (lineSeed 0 line : Seed width 1) 0

/-- The hash whose every byte is 255, so that its natural is one below the number of values of the
slot at every line. -/
def full {width : Nat} : Hash width := fun _ _ => 255

/-- The hash whose every byte is zero, so that the coin is zero at every line. -/
def zero {width : Nat} : Hash width := fun _ _ => 0

section

variable {width : Nat} (decided : Decided width) {F : Type} [Field F] [DecidableEq F]
  (presented : Presented F)

/-- The interpretation of the scheme's library at a width and a presented field. -/
abbrev At : Interpretation (vocabulary width) := interpretation width decided.checked F presented

/-- A field element as a value of code. -/
def element (value : F) : Val (carrier F) := .primitive key% "field" value

/-- The handler that replies a nonce where a field element is sampled. -/
def sampleHandler (nonce : F) : Handler (At decided presented) := fun operation =>
  if operation.declaration.key = Core.sample.key then
    (decode (carrier F) operation.reply (element nonce)).map (.named "sample", ·)
  else none

/-- What code in hand gives at arguments in a run at a hash and a nonce: its outcome, and the lines
that it asked, in order. -/
def ran (hashed : Hash width) (nonce : F) (code : Resolved) (arguments : List (Val (carrier F))) :
    Except Ending (Val (carrier F)) × List (List UInt8) :=
  let (outcome, asked) := (QuodLibraryTests.FixedRun.run
    ((lineHash (At decided presented) width 1 fun line _ => hashed line).or
      (sampleHandler decided presented nonce))
    (meaning (At decided presented) code [] arguments)).run []
  (outcome, linesOf asked)

/-- A claim, the four elements of `(g, h, u, v)`. -/
abbrev Claim (F : Type) := F × F × F × F

/-- A claim as a value of code. -/
def claimValue (claim : Claim F) : Val (carrier F) :=
  .tuple [element claim.1, element claim.2.1, element claim.2.2.1, element claim.2.2.2]

/-- The bytes that the prover's program gives, none where it gives none, and the lines it asks. -/
def prove (hashed : Hash width) (nonce : F) (tag : List UInt8) (claim : Claim F) (witness : F) :
    Option (List UInt8) × List (List UInt8) :=
  let (outcome, lines) := ran decided presented hashed nonce (proverCode width)
    [.bytes ⟨tag.toArray⟩, claimValue claim, element witness]
  (match outcome with
    | .ok (.bytes proof) => some proof.data.toList
    | _ => none, lines)

/-- What the verifier's program says to bytes, and the lines it asks: true where it accepts, false
where it rejects, and none at any other end. It samples nothing, so the nonce of its run is not
read. -/
def verify (hashed : Hash width) (tag : List UInt8) (claim : Claim F) (proof : List UInt8) :
    Option Bool × List (List UInt8) :=
  let (outcome, lines) := ran decided presented hashed 0 (verifierCode width)
    [.bytes ⟨tag.toArray⟩, claimValue claim, .bytes ⟨proof.toArray⟩]
  (verdict outcome, lines)

end

/-! ## The bytes, computed beside the programs -/

/-- A proof: each of the two chunks after its length, which is one byte at the sizes of the runs. -/
def framed (committed response : List UInt8) : List UInt8 :=
  committed.length.toUInt8 :: committed ++ response.length.toUInt8 :: response

/-- The numbers that the bytes of a run are computed from: the modulus of the field, and the number
of bytes of an element. -/
structure Residues where
  modulus : Nat
  bytes : Nat

namespace Residues

variable (field : Residues)

/-- The bytes of a natural, the low byte first. -/
def element (value : Nat) : List UInt8 :=
  (List.range field.bytes).map fun place => (value / 256 ^ place % 256).toUInt8

/-- The bytes of the claim `(3, 5, u, v)`. -/
def claim (u v : Nat) : List UInt8 :=
  field.element 3 ++ field.element 5 ++ field.element u ++ field.element v

/-- The bytes of the commitment to a nonce: `(3 * r, 5 * r)`. -/
def commitment (nonce : Nat) : List UInt8 :=
  field.element (3 * nonce % field.modulus) ++ field.element (5 * nonce % field.modulus)

/-- The line that is asked for the coin: the frame of the scheme's purpose, the frame of the input,
which is the tag, no natural and the bytes of a claim, and the frame of the commitment. It does not
name the width of the slot. -/
def line (tag claimed : List UInt8) (nonce : Nat) : List UInt8 :=
  addressCell purpose (taggedInput tag [] claimed) [field.commitment nonce]

/-- The coin of a line: the natural that the bytes of its slot are, the low byte first, modulo the
modulus. -/
def coin {width : Nat} (hashed : Hash width) (line : List UInt8) : Nat :=
  ((List.finRange width).foldr (fun byte sum => (hashed line byte).val + 256 * sum) 0) %
    field.modulus

/-- The response to the coin of a line, with a witness at a nonce. -/
def response {width : Nat} (hashed : Hash width) (line : List UInt8) (witness nonce : Nat) : Nat :=
  (nonce + witness * field.coin hashed line) % field.modulus

/-- The proof of a claim with a witness at a nonce. -/
def proof {width : Nat} (hashed : Hash width) (tag claimed : List UInt8)
    (witness nonce : Nat) : List UInt8 :=
  framed (field.commitment nonce)
    (field.element (field.response hashed (field.line tag claimed nonce) witness nonce))

end Residues

end

end QuodSchemesTests.EqualRatioLine
