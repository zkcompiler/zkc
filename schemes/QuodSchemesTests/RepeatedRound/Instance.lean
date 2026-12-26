module

import Demonstrandum.Statement.Published.Scheme
import DemonstrandumTests.Support.KernelRfl
import QuodSchemes.RepeatedRound.Instance
meta import QuodSchemes.RepeatedRound.Instance

/-!
# The deployment of the repeated round, closed

The pin that closing writes out for the transport is here in full (`pinned`): the digest of what the
unit declares at slots of one byte and blocks of one coin, and the digest of the unit's meaning.

A deployment that a catalogue does not close is refused: another pin, another capacity with the
same pin, an argument too many, nothing named for the hash of the line, a version of the transport
that is not there, a second use under the key of the transport, and the transport as a use beside
the line.

Compiled code prints the digest in the pin and those of the scheme's instances. This module imports
nothing that names one, so where a program, a declaration or a meaning changes, its build says the
new digests. The kernel computes them again where a theorem names them
(`QuodSchemes.RepeatedRound.Published`, `QuodSchemesTests.RepeatedRound.Published`).
-/

namespace QuodSchemesTests.RepeatedRound.Instance

open Quod.Datum Demonstrandum QuodSchemes.RepeatedRound

/-- The pin of the transport at slots of one byte and blocks of one coin. -/
def pin : Pin where
  declarations := 0xff1201ced24af9591bf3acb4afc6d40f79885ebb4f73a6171dd450da427d096c
  meaning := QuodLibrary.Transport.record.meaning

theorem pinned : deployment = ⟨Rounds.choices, 1, [pin]⟩ := by decide +kernel

-- The bytes are read back, and nothing is left.
example : (ClosedDeployment.read.run deployment.write).toOption = some (deployment, []) := by
  have := ClosedDeployment.read_write deployment []
  rw [List.append_nil] at this
  rw [this]
  rfl

/-- Whether a deployment is closed at the library's catalogue. -/
def taken (deployment : ClosedDeployment) : Bool :=
  deployment.closed QuodLibrary.catalogue.records

example : taken deployment = true := by decide +kernel
-- Another digest of the declarations, another of the meaning, no pin and a pin too many.
example : taken { deployment with pins := [{ pin with declarations := 0 }] } = false := by
  decide +kernel
example : taken { deployment with pins := [{ pin with meaning := pin.meaning + 1 }] } = false := by
  decide +kernel
example : taken { deployment with pins := [] } = false := by decide +kernel
example : taken { deployment with pins := [pin, pin] } = false := by decide +kernel
-- Another capacity is another pin: the unit declares other blocks there.
example : taken { deployment with capacity := 2 } = false := by decide +kernel
example : (Rounds.choices.close QuodLibrary.catalogue.records 2).isSome = true := by decide +kernel

/-- The scheme's deployment over a line drawn by another transport. -/
def over (transport : UnitUse) : DeploymentChoices :=
  { Rounds.choices with carrier := .line purpose transport }

/-- Whether choices close at the library's catalogue, at blocks of one coin. -/
def closable (choices : DeploymentChoices) : Bool :=
  (choices.close QuodLibrary.catalogue.records 1).isSome

example : closable (over lineUse) = true := by decide +kernel
-- An argument more, nothing named for the hash, and a version that is not in the catalogue.
example : closable (over { lineUse with arguments := [1, 1] }) = false := by decide +kernel
example : closable (over { lineUse with implementations := [] }) = false := by decide +kernel
example : closable (over { lineUse with unit := ⟨key% "transport", 2⟩ }) = false := by
  decide +kernel
-- The transport as a use beside the line, under its key and under another.
example : closable { Rounds.choices with uses := [lineUse] } = false := by decide +kernel
example : closable { Rounds.choices with uses := [{ lineUse with key := key% "second" }] } =
    false := by decide +kernel

/-! ## The instance of the scheme -/

/-- What the scheme's code and its choices give is the instance and the prover that the published
statements are about: the capacity is the one coin of a round. -/
theorem deployed_two : (scheme 2 255).deployed QuodLibrary.catalogue Rounds.choices =
    some (deployed 2 255, proverCode) := by kernel_rfl

-- So a statement can be about the instance, and it is at the choices of the text.
example : (deployed 2 255).wellFormed QuodLibrary.catalogue = true ∧
    (deployed 2 255).deployment.choices = Rounds.choices :=
  CheckedScheme.deployed_formed deployed_two

/-- Whether the scheme has an instance at choices of its deployment, at one round and challenges
below four. -/
def made (choices : DeploymentChoices) : Bool :=
  ((scheme 1 3).deployed QuodLibrary.catalogue choices).isSome

example : made Rounds.choices = true := by decide +kernel
-- Choices that close and mean a model, at which the scheme is admitted, and which are not those of
-- the scheme's verifier: it is over the line at another purpose.
example : closable { Rounds.choices with carrier := .line [3] lineUse } = true ∧
    made { Rounds.choices with carrier := .line [3] lineUse } = false := by decide +kernel
-- Choices at which no verifier is generated: a slot of two bytes.
example : closable (over { lineUse with arguments := [2] }) = true ∧
    made (over { lineUse with arguments := [2] }) = false := by decide +kernel
-- Choices that name a function that is not known, and close.
example : closable (over { lineUse with implementations := [.named key% "sha3"] }) = true ∧
    made (over { lineUse with implementations := [.named key% "sha3"] }) = false := by
  decide +kernel
-- Choices that do not close.
example : made { Rounds.choices with format := 1 } = false := by decide +kernel

/-- The scheme with the decision of its verifier in the place of its relation. -/
def unrelated : CheckedScheme := { scheme 1 3 with relation := Generated.decision }

-- Both programs are generated from it, and it is not admitted: its relation gives no Boolean.
example : unrelated.verifier vocabulary assembly.deployments = some verifierCode ∧
    unrelated.prover vocabulary assembly.deployments = some proverCode ∧
    unrelated.deployed QuodLibrary.catalogue Rounds.choices = none :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-! ## The digests -/

/--
info: declared 0xff1201ced24af9591bf3acb4afc6d40f79885ebb4f73a6171dd450da427d096c
1 2 0xc4a48e9ba3e6539ffc29da8ce424acaf36e09e674f738ddb3d4e0f81a185cb27
1 3 0xac30eda52c40c2ad8251fdd74c91bade924151381b9e475a8c1a3d83e93f1ab3
2 3 0x155571660026457d55361343343ddb5df741c8b116e4e39c0e6cb1f32d74b18c
2 255 0xb6c07a6b7e8df8926a57338f676faea775afd157e5b0ea7c5f5800f31f6b3018
-/
#guard_msgs in
#eval show IO Unit from do
  let shown (digest : DigestNumber) := "0x" ++ Bytes.hex ⟨digest.write.toArray⟩
  for pin in deployment.pins do IO.println s!"declared {shown pin.declarations}"
  for (count, top) in [(1, 2), (1, 3), (2, 3), (2, 255)] do
    IO.println s!"{count} {top} {shown (deployed count top).digest}"

end QuodSchemesTests.RepeatedRound.Instance
