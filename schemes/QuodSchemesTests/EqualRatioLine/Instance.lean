module

public import QuodSchemes.EqualRatioLine.Instance
import QuodSchemesTests.EqualRatioLine.Runs

/-!
# Equal ratio over the line as an instance

The deployment of the scheme at a slot of 8 bytes and the integers modulo `2 ^ 31 - 1`, each in four
bytes, with the pin of each of its two uses. It closes where the arithmetic unit takes the two
numbers of its use, and a number that is no prime is among those.

Two uses of the field at two moduli close, and mean nothing: each supplies the type under one key.
-/

namespace QuodSchemesTests.EqualRatioLine.Instance

open Demonstrandum Quod.Datum QuodSchemes.EqualRatioLine
open QuodLibraryTests.Primes (small)

/-- The digests of the closed deployment: of the transport at the slot of 8 bytes, and of the
arithmetic of a field. -/
theorem pins : (closed 8 small 4).pins.map (·.declarations) = [
    0x3eb8d6d61c8e76d32ee1cf0a53acd417a1726f72b2e5aa5941c8e124c21741f5,
    0xb1de66790702338f699214f86d342c68a69c2a7e3b381e3d6fe33ab270a0d372] := by
  decide +kernel

example : (choices 8 small 4).close QuodLibrary.catalogue.records 1 = some (closed 8 small 4) :=
  closes ⟨by decide +kernel, by decide +kernel⟩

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
-- The field as the transport of the line, and as a commitment.
example : closable { choices 8 small 4 with
    carrier := .line purpose { fieldUse small 4 with key := key% "line" } } = false := by
  decide +kernel
example : closable { choices 8 small 4 with
    commitments := [{ fieldUse small 4 with key := key% "field" }] } = false := by decide +kernel

/-! ## What is asked of the instance -/

/-- The unit takes the prime of 31 bits in four bytes. -/
theorem takes : QuodLibrary.Arithmetic.Takes small 4 := by decide +kernel

example : (deployed 8 small 4).RunsAt QuodLibrary.catalogue claimG
    (deployedAssembly takes narrow) := runsAt takes narrow

/-! ## A modulus that is no prime -/

/-- The instance over the integers modulo four, at a slot of 8 bytes. -/
abbrev four : Quod.Datum.Instance := deployed 8 4 1

-- It is well formed, and its deployment means an assembly. No unit asks for a prime: what is
-- published asks for one, or proves it.
example : four.wellFormed QuodLibrary.catalogue = true := formed (by decide)
example : (QuodLibrary.catalogue.assembly four.deployment.choices 1).isSome = true := by
  change (QuodLibrary.catalogue.assembly (closed 8 4 1).choices (closed 8 4 1).capacity).isSome = _
  rw [meant (modulus := 4) (by decide) narrow]
  rfl

/-! ## Two fields -/

/-- The deployment with a second use of the field, at another modulus. -/
def twice : DeploymentChoices := { choices 8 small 4 with
  uses := [{ fieldUse 5 1 with key := key% "second" }, fieldUse small 4] }

example : closable twice = true := by decide +kernel
example : (QuodLibrary.catalogue.assembly twice 1).isNone = true := by decide +kernel

end QuodSchemesTests.EqualRatioLine.Instance
