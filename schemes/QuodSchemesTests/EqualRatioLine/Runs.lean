module

public import QuodSchemes.EqualRatioLine.Installation
public import QuodLibraryTests.Support.Line
public import QuodLibraryTests.Support.Primes
public import Demonstrandum.Bridge.Line.Address

/-! Both programs of equal ratio over the line, run at bytes with no probability.

The premises of the scheme are decided here at the two widths of the tests: 8 bytes, the least slot
that reduces to a number of elements of 31 bits, and 64 bytes, the least for 255 bits.

In a run a handler answers the line's hash by a fixed function of the line, the bytes of the one
slot, answers the prover's sample by a given nonce, and notes each line that is asked; an exit ends
the run (`prove`, `verify`).

The line that is asked, the coin and the bytes of a proof are also computed beside the programs,
from the frames of the line and arithmetic on naturals (`Residues`). The claims are of the two bases
3 and 5. -/

namespace QuodSchemesTests.EqualRatioLine

open Demonstrandum Quod.Datum QuodLibrary.Transport QuodSchemes.EqualRatioLine
open OracleSpec OracleComp
open QuodLibrary.Arithmetic (Presented carrier)
open QuodLibraryTests (cellByte)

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

/-- The hash whose byte at each place of the seed is that which the fixed function of the tests
gives the line at that place as the offset. -/
def mixed {width : Nat} : Hash width := fun line byte =>
  ⟨cellByte byte.val line % 256, Nat.mod_lt _ (by decide)⟩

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

/-- The reply of an operation in a run at a hash and a nonce: the seed of a line, the nonce where a
field element is sampled, and none for any other operation. -/
def answer (hashed : Hash width) (nonce : F) (operation : Operation (At decided presented)) :
    Option (El (carrier F) operation.reply) :=
  if operation.declaration.key = (hash width 1).key then
    match encodeAll (carrier F) _ operation.arguments with
    | [.bytes line] => decode (carrier F) operation.reply
        (.sequence #[.sequence (Array.ofFn fun byte => .nat (hashed line.data.toList byte).val)])
    | _ => none
  else if operation.declaration.key = Core.sample.key then
    decode (carrier F) operation.reply (element nonce)
  else none

/-- The line that an operation asks the hash at, if it is the hash. -/
def asked (operation : Operation (At decided presented)) : List (List UInt8) :=
  if operation.declaration.key = (hash width 1).key then
    match encodeAll (carrier F) _ operation.arguments with
    | [.bytes line] => [line.data.toList]
    | _ => []
  else []

/-- A process run at a hash and a nonce, with the lines asked in order. An exit ends the run as its
outcome, and an operation with no reply is a fault. -/
def run (hashed : Hash width) (nonce : F) {α : Type}
    (process : Process (At decided presented) α) :
    StateM (List (List UInt8)) (Except Ending α) :=
  OracleComp.construct (C := fun _ => StateM (List (List UInt8)) (Except Ending α))
    (fun value => pure (.ok value))
    (fun node _ after =>
      match node, after with
      | .inl operation, after =>
        match answer decided presented hashed nonce operation with
        | some reply => modify (· ++ asked decided presented operation) *> after reply
        | none => pure (.error .fault)
      | .inr which, _ => pure (.error which)) process

/-- A claim, the four elements of `(g, h, u, v)`. -/
abbrev Claim (F : Type) := F × F × F × F

/-- A claim as a value of code. -/
def claimValue (claim : Claim F) : Val (carrier F) :=
  .tuple [element claim.1, element claim.2.1, element claim.2.2.1, element claim.2.2.2]

/-- The bytes that the prover's program gives, none where it gives none, and the lines it asks. -/
def prove (hashed : Hash width) (nonce : F) (tag : List UInt8) (claim : Claim F) (witness : F) :
    Option (List UInt8) × List (List UInt8) :=
  let (outcome, lines) := (run decided presented hashed nonce
    (meaning (At decided presented) (proverCode width) []
      [.bytes ⟨tag.toArray⟩, claimValue claim, element witness])).run []
  (match outcome with
    | .ok (.bytes proof) => some proof.data.toList
    | _ => none, lines)

/-- What the verifier's program says to bytes, and the lines it asks: true where it accepts, false
where it rejects, and none at any other end. It samples nothing, so the nonce of its run is not
read. -/
def verify (hashed : Hash width) (tag : List UInt8) (claim : Claim F) (proof : List UInt8) :
    Option Bool × List (List UInt8) :=
  let (outcome, lines) := (run decided presented hashed 0
    (meaning (At decided presented) (verifierCode width) []
      [.bytes ⟨tag.toArray⟩, claimValue claim, .bytes ⟨proof.toArray⟩])).run []
  (match outcome with
    | .ok _ => some true
    | .error .reject => some false
    | _ => none, lines)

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
