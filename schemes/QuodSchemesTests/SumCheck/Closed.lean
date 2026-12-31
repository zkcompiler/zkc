module

import DemonstrandumTests.Support.KernelRfl
import QuodLibraryTests.Provers
import QuodSchemesTests.SumCheck.Programs

/-!
# The deployment of sum-check, closed

Closing the deployment that the text chooses for sum-check of a table writes out a pin for each of
its two units, the line and the field: the digest of what the unit declares and that of its meaning.

A deployment that the library's catalogue does not close is refused: another pin, the pins of
another number, another capacity with the same pins, and choices that a unit does not take. The
field is asked for a modulus that its bytes hold, and not for a prime.

An instance needs more than choices that close. The catalogue has to mean them, the scheme has to be
admitted at what they mean, and something has to make the provers of the transport.
-/

namespace QuodSchemesTests.SumCheck.Closed

open Quod.Datum Demonstrandum QuodSchemesTests.SumCheck.Programs
open QuodLibrary (catalogue provers)
open QuodSchemes.SumCheck (Table.choices)

/-- The deployment at blocks of one coin, with its pins. -/
def closed : ClosedDeployment := (Table.choices.close catalogue.records 1).get (by decide +kernel)

/-- The pins are of what the line and the field declare. -/
theorem pinned : closed.pins.map (·.declarations) =
    [(QuodLibrary.Transport.declarations 64 1).digest,
      QuodLibrary.Arithmetic.declarations.digest] := by
  kernel_rfl

-- So what bears the digest of the field is what the field declares, or what was hashed for the two
-- collides.
example (other : UnitData) (same : other.digest = QuodLibrary.Arithmetic.declarations.digest) :
    (other.owned = QuodLibrary.Arithmetic.declarations.owned ∧
      other.fragment = QuodLibrary.Arithmetic.declarations.fragment) ∨
      Sha256.Collide (partInput 5 other.writeDeclarations)
        (partInput 5 QuodLibrary.Arithmetic.declarations.writeDeclarations) :=
  UnitData.eq_or_collide same

/-! ## The pins -/

/-- Whether a deployment is closed at the library's catalogue. -/
def taken (deployment : ClosedDeployment) : Bool := deployment.closed catalogue.records

example : taken closed = true := by decide +kernel

/-- The deployment with each pin changed. -/
def repinned (change : Pin → Pin) : ClosedDeployment :=
  { closed with pins := closed.pins.map change }

-- Another digest of the declarations and another of the meaning.
example : taken (repinned ({ · with declarations := 0 })) = false := by decide +kernel
example : taken (repinned ({ · with meaning := 0 })) = false := by decide +kernel
-- No pin, a pin too few and a pin too many.
example : [[], closed.pins.take 1, closed.pins ++ closed.pins.take 1].map (fun pins =>
    taken { closed with pins }) = [false, false, false] := by decide +kernel
-- Another capacity is another pin, since the line declares other blocks there.
example : taken { closed with capacity := 2 } = false ∧
    (Table.choices.close catalogue.records 2).isSome = true := by decide +kernel

/-! ## Choices that do not close -/

/-- Whether choices close at the library's catalogue, at blocks of one coin. -/
def closable (choices : DeploymentChoices) : Bool := (choices.close catalogue.records 1).isSome

/-- The line as the text names it, at slots of a number of bytes. -/
def line (width : Nat) : UnitUse :=
  ⟨key% "line", ⟨key% "transport", 1⟩, [width], [.named key% "sha2-256.mgf1"]⟩

/-- The field as the text names it, at a modulus and a number of bytes. -/
def field (modulus bytes : Nat) : UnitUse :=
  ⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩, [modulus, bytes], []⟩

/-- The choices of the text with another line. -/
def over (transport : UnitUse) : DeploymentChoices :=
  { Table.choices with carrier := .line [6] transport }

/-- The choices of the text with other units beside the line. -/
def beside (uses : List UnitUse) : DeploymentChoices := { Table.choices with uses }

/-- The modulus of the text. -/
def modulus : Nat := 2 ^ 255 - 19

example : over (line 64) = Table.choices ∧ beside [field modulus 32] = Table.choices := by
  decide +kernel
example : closable Table.choices = true := by decide +kernel

-- The line with an argument more, with nothing named for its hash, at a version that is not in the
-- catalogue, and at slots of no bytes.
example : [{ line 64 with arguments := [64, 1] }, { line 64 with implementations := [] },
      { line 64 with unit := ⟨key% "transport", 2⟩ }, line 0].map (closable <| over ·) =
    [false, false, false, false] := by decide +kernel
-- The line beside the line, under its key and under another.
example : [line 64, { line 64 with key := key% "second" }].map
    (fun use => closable (beside [field modulus 32, use])) = [false, false] := by decide +kernel
-- A field whose elements 31 bytes do not hold, and one modulo zero.
example : [field modulus 31, field 0 32].map (closable <| beside [·]) = [false, false] := by
  decide +kernel
-- The field without the bytes of an element, and with an implementation, for which it leaves
-- nothing open.
example : [{ field modulus 32 with arguments := [modulus] },
      { field modulus 32 with implementations := [.named key% "small"] }].map
    (closable <| beside [·]) = [false, false] := by decide +kernel
-- The field as the transport of the line.
example : closable (over { field modulus 32 with key := key% "line" }) = false := by decide +kernel
-- The field as a commitment to a pair of Booleans.
example : closable { Table.choices with
    commitments := [{
      kind := ⟨key% "pair", ⟨0, []⟩, .sequence .bool (.literal 2), .bounded (.literal 2), .bool,
        Core.sequenceItem.key, ⟨[.literal 2], [.bool]⟩⟩
      unit := QuodLibrary.Arithmetic.record.name
      arguments := [modulus, 32]
      implementations := [] }]
    uses := [] } = false := by decide +kernel
-- Two fields.
example : closable (beside [{ field 5 1 with key := key% "second" }, field modulus 32]) = false ∧
    (catalogue.assembly (beside [{ field 5 1 with key := key% "second" }, field modulus 32])
      1).isNone = true := by decide +kernel
-- The integers modulo four close and have a meaning: no unit asks for a prime. What is published
-- asks for one, or proves it.
example : closable (beside [field 4 1]) = true ∧
    (catalogue.assembly (beside [field 4 1]) 1).isSome = true := by decide +kernel

/-! ## The instance -/

/-- The verifier that sum-check has at choices, where it has an instance there, beside the one at
the choices of the text. -/
def published (choices : DeploymentChoices) : Option Bool :=
  (Table.scheme.deployed catalogue provers choices).map (·.1.verifier == Table.verifier)

-- At another purpose it has another verifier.
example : [Table.choices, { Table.choices with carrier := .line [3] (line 64) }].map published =
    [some true, some false] := by decide +kernel
-- Choices that close and at which there is no instance: a transcript, slots of one byte fewer than
-- those of the text, which do not reduce to the modulus, and a function that is not known.
example : [{ Table.choices with carrier := .transcript }, over (line 63),
      over { line 64 with implementations := [.named key% "sha3"] }].map
    (fun choices => (closable choices, published choices)) =
      [(true, none), (true, none), (true, none)] := by decide +kernel
-- Choices that do not close.
example : published { Table.choices with format := 1 } = none := by decide +kernel

-- **Where nothing makes the provers of its transport a scheme has no instance**: with no list of
-- provers, and with one that has another version of the transport.
example : [[], [QuodLibraryTests.Provers.second], provers].map (fun provers =>
    (Table.scheme.deployed catalogue provers Table.choices).isSome) =
      [false, false, true] := by decide +kernel

/-- **The instance and the prover are of the units that the choices name**: without either of the
two, and with every other unit of the library, the scheme has none. -/
example : [line 64, field modulus 32].map (fun use =>
    (Table.scheme.deployed (catalogue.filter (·.record.name != use.unit)) provers
      Table.choices).isSome) = [false, false] := by decide +kernel

end QuodSchemesTests.SumCheck.Closed
