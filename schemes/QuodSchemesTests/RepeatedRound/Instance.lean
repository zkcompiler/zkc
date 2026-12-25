module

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

theorem pinned : deployment = ⟨choices, 1, [pin]⟩ := by decide +kernel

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
example : (choices.close QuodLibrary.catalogue.records 2).isSome = true := by decide +kernel

/-- The scheme's deployment over a line drawn by another transport. -/
def over (transport : UnitUse) : DeploymentChoices :=
  { choices with carrier := .line purpose transport }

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
example : closable { choices with uses := [lineUse] } = false := by decide +kernel
example : closable { choices with uses := [{ lineUse with key := key% "second" }] } = false := by
  decide +kernel

/--
info: declared 0xff1201ced24af9591bf3acb4afc6d40f79885ebb4f73a6171dd450da427d096c
1 2 0x78488e56932f9768dc2c44bd3fb1279419dcd14a690764d60cfcffcac5443b8f
1 3 0xa22c69268a7d8076f6ec822c86f8da134c343747cbf1ac3e5c29b55c55a090d0
2 3 0xc177b847b1058b81b6279d0cf4c4c08dc458c69a135c8f93de97bd437d5326c9
2 255 0x3692fd8d42529251f01b8c9720ed3f3f9328637df8e53c11e19438b080a70f21
-/
#guard_msgs in
#eval show IO Unit from do
  let shown (digest : DigestNumber) := "0x" ++ Bytes.hex ⟨digest.write.toArray⟩
  for pin in deployment.pins do IO.println s!"declared {shown pin.declarations}"
  for (count, top) in [(1, 2), (1, 3), (2, 3), (2, 255)] do
    IO.println s!"{count} {top} {shown (deployed count top).digest}"

end QuodSchemesTests.RepeatedRound.Instance
