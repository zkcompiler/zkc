module

public import QuodSchemes.EqualRatioLine.Instance
meta import QuodSchemes.EqualRatioLine.Instance
import Demonstrandum.Statement.Published.Scheme
import DemonstrandumTests.Support.KernelRfl
import QuodLibrary.Provers
import QuodSchemesTests.EqualRatioLine.Runs

/-!
# Equal ratio over the line as an instance

The deployment of the scheme at a slot of 8 bytes and the integers modulo `2 ^ 31 - 1`, each in four
bytes, with the pin of each of its two uses. It closes where the arithmetic unit takes the two
numbers of its use, and a number that is no prime is among those.

Two uses of the field at two moduli do not close and mean nothing: each declares the type under one
key.

Compiled code prints the digests of the instances at this field and at the field of `2 ^ 255 - 19`,
at a slot of 64 bytes. This module imports nothing that names one, so where a program, a declaration
or a meaning changes, its build says the new digests.
-/

namespace QuodSchemesTests.EqualRatioLine.Instance

open Demonstrandum Quod.Datum QuodSchemes.EqualRatioLine
open QuodLibraryTests.Primes (large small)

/-- The digests of the closed deployment: of the transport at the slot of 8 bytes, and of the
arithmetic of a field. -/
theorem pins : (closed 8 small 4).pins.map (·.declarations) = [
    0x3eb8d6d61c8e76d32ee1cf0a53acd417a1726f72b2e5aa5941c8e124c21741f5,
    0xb1de66790702338f699214f86d342c68a69c2a7e3b381e3d6fe33ab270a0d372] := by
  decide +kernel

example : (choices 8 small 4).close QuodLibrary.catalogue.records 1 = some (closed 8 small 4) :=
  closes narrow (by decide) ⟨by decide +kernel, by decide +kernel⟩

/-- Whether choices close at the library's catalogue. -/
def closable (choices : DeploymentChoices) : Bool :=
  (choices.close QuodLibrary.catalogue.records 1).isSome

example : closable (choices 8 small 4) = true := by decide +kernel
-- Three bytes hold no residue of 31 bits, and there is none modulo zero.
example : closable (choices 8 small 3) = false ∧ closable (choices 8 0 4) = false := by
  decide +kernel
-- The field without the bytes of an element, and with an implementation, which it leaves nothing
-- open for.
example : closable { choices 8 small 4 with
    uses := [{ fieldUse small 4 with arguments := [small] }] } = false := by decide +kernel
example : closable { choices 8 small 4 with
    uses := [{ fieldUse small 4 with implementations := [.named key% "small"] }] } = false := by
  decide +kernel
-- The field as the transport of the line, and as a commitment to a pair of Booleans.
example : closable { choices 8 small 4 with
    carrier := .line purpose { fieldUse small 4 with key := key% "line" } } = false := by
  decide +kernel
example : closable { choices 8 small 4 with
    commitments := [{
      kind := ⟨key% "pair", ⟨0, []⟩, .sequence .bool (.literal 2), .bounded (.literal 2), .bool,
        Core.sequenceItem.key, ⟨[.literal 2], [.bool]⟩⟩
      unit := QuodLibrary.Arithmetic.record.name
      arguments := [small, 4]
      implementations := [] }]
    uses := [] } = false := by decide +kernel

/-! ## What is asked of the instance -/

/-- The unit takes the prime of 31 bits in four bytes. -/
theorem takes : QuodLibrary.Arithmetic.Takes small 4 := by decide +kernel

example : (deployed 8 small 4).wellFormed QuodLibrary.catalogue = true :=
  formed narrow (by decide) (by decide) takes

/-! ## The instance of the scheme -/

-- What the scheme's code and its choices give, at each of the two fields, is the instance and the
-- prover that the statements at the field are about.
example : (scheme 8 small).deployed QuodLibrary.catalogue QuodLibrary.provers (choices 8 small 4) =
    some (deployed 8 small 4, proverCode 8) := by kernel_rfl
example : (scheme 64 large).deployed QuodLibrary.catalogue QuodLibrary.provers
    (choices 64 large 32) = some (deployed 64 large 32, proverCode 64) := by kernel_rfl
-- The scheme at a slot of 64 bytes, and choices with one of 8.
example : ((scheme 64 large).deployed QuodLibrary.catalogue QuodLibrary.provers
    (choices 8 large 32)).isSome = false := by decide +kernel

/-! ## A modulus that is no prime -/

/-- The instance over the integers modulo four, at a slot of 8 bytes. -/
abbrev four : Quod.Datum.Instance := deployed 8 4 1

-- It is well formed, and its deployment means an assembly. No unit asks for a prime: what is
-- published asks for one, or proves it.
example : four.wellFormed QuodLibrary.catalogue = true :=
  formed narrow (by decide) (by decide) (by decide)
example : (QuodLibrary.catalogue.assembly four.deployment.choices 1).isSome = true := by
  change (QuodLibrary.catalogue.assembly (closed 8 4 1).choices (closed 8 4 1).capacity).isSome = _
  rw [meant (modulus := 4) (by decide) narrow (by decide)]
  rfl

/-! ## Two fields -/

/-- The deployment with a second use of the field, at another modulus. -/
def twice : DeploymentChoices := { choices 8 small 4 with
  uses := [{ fieldUse 5 1 with key := key% "second" }, fieldUse small 4] }

example : closable twice = false := by decide +kernel
example : (QuodLibrary.catalogue.assembly twice 1).isNone = true := by decide +kernel
-- No slot of the line has no bytes.
example : closable (choices 0 small 4) = false := by decide +kernel

/-! ## The digests -/

/--
info: declared 0x3eb8d6d61c8e76d32ee1cf0a53acd417a1726f72b2e5aa5941c8e124c21741f5
declared 0xb1de66790702338f699214f86d342c68a69c2a7e3b381e3d6fe33ab270a0d372
8 2147483647 4 0xe7b81bfb4cde0255deee63a540616ed8c0e9f3a0e7e6af8b282d4c4b6b755303
declared 0x2a6ff4c259f7c71896edd6fb6a202b77241a92485a81c2e404ad95c9526aab0d
declared 0xb1de66790702338f699214f86d342c68a69c2a7e3b381e3d6fe33ab270a0d372
64 57896044618658097711785492504343953926634992332820282019728792003956564819949 32 0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
-/
#guard_msgs in
#eval show IO Unit from do
  let shown (digest : DigestNumber) := "0x" ++ Bytes.hex ⟨digest.write.toArray⟩
  for (width, modulus, bytes) in [(8, 2 ^ 31 - 1, 4), (64, 2 ^ 255 - 19, 32)] do
    for pin in (closed width modulus bytes).pins do IO.println s!"declared {shown pin.declarations}"
    IO.println s!"{width} {modulus} {bytes} {shown (deployed width modulus bytes).digest}"

end QuodSchemesTests.EqualRatioLine.Instance
