module

import QuodSchemesTests.RepeatedRound.Programs
import QuodLibrary.Catalogue
import Quod.Codec.Instance

/-!
# The repeated round as an instance

The deployment that the scheme names as data (`QuodSchemes.RepeatedRound.choices`): a line at the
scheme's purpose, drawn by the transport of the library at slots of one byte, here with blocks of
one coin. The library's catalogue gives the scheme's vocabulary and assembly at it, by computation
in the kernel (`meant`), and closing it writes out the pin of the transport (`closes`). With the
naturals and the generated verifier it is an instance, whose digest the kernel computes from the
digest of the verifier (`digest_met`, `digest_wide`).

A deployment that a catalogue does not close is refused: another pin, another capacity with the
same pin, an argument too many, nothing named for the hash of the line, a version of the transport
that is not there, a second use under the key of the transport, and the transport as a use beside
the line. Another purpose is another instance with another digest.
-/

namespace QuodSchemesTests.RepeatedRound.Instance

open Quod.Datum Demonstrandum QuodSchemes.RepeatedRound

/-- The deployment over a line at a purpose. -/
def over (purpose : List UInt8) (transport : UnitUse) : DeploymentChoices :=
  { choices with carrier := .line purpose transport }

/-- **The catalogue gives the scheme's model**: its vocabulary, and its assembly. -/
theorem meant : QuodLibrary.catalogue.assembly choices 1 = some ⟨vocabulary, assembly⟩ := rfl

/-! ## Closing -/

/-- The pin of the transport at slots of one byte and blocks of one coin. -/
def pin : Pin where
  declarations := 0xff1201ced24af9591bf3acb4afc6d40f79885ebb4f73a6171dd450da427d096c
  meaning := QuodLibrary.Transport.record.meaning

/-- The closed deployment. -/
def deployment : ClosedDeployment := ⟨choices, 1, [pin]⟩

theorem closes : choices.close QuodLibrary.catalogue.records 1 = some deployment := by
  decide +kernel

theorem closed : deployment.closed QuodLibrary.catalogue.records = true :=
  DeploymentChoices.closed_of_close closes

-- The bytes are read back, and nothing is left.
example : (ClosedDeployment.read.run deployment.write).toOption = some (deployment, []) := by
  have := ClosedDeployment.read_write deployment []
  rw [List.append_nil] at this
  rw [this]
  rfl

/-- Whether a deployment is closed at the library's catalogue. -/
def taken (deployment : ClosedDeployment) : Bool :=
  deployment.closed QuodLibrary.catalogue.records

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

/-- Whether choices close at the library's catalogue, at blocks of one coin. -/
def closable (choices : DeploymentChoices) : Bool :=
  (choices.close QuodLibrary.catalogue.records 1).isSome

example : closable choices = true := by decide +kernel
-- An argument more, nothing named for the hash, and a version that is not in the catalogue.
example : closable (over purpose { lineUse with arguments := [1, 1] }) = false := by decide +kernel
example : closable (over purpose { lineUse with implementations := [] }) = false := by
  decide +kernel
example : closable (over purpose { lineUse with unit := ⟨key% "transport", 2⟩ }) = false := by
  decide +kernel
-- The transport as a use beside the line, under its key and under another.
example : closable { choices with uses := [lineUse] } = false := by decide +kernel
example : closable { choices with uses := [{ lineUse with key := key% "second" }] } = false := by
  decide +kernel

/-! ## The instance -/

/-- The repeated round at a deployment, a count of rounds and a top value. -/
def placed (deployment : ClosedDeployment) (count top : Nat) : Quod.Datum.Instance :=
  ⟨languageVersion, deployment, [count, top], Programs.verifier⟩

/-- **The instance is made from the choices that the scheme names.** -/
theorem chosen (count top : Nat) :
    (placed deployment count top).deployment.choices = QuodSchemes.RepeatedRound.choices := rfl

/-- The digest of the verifier, as `QuodSchemesTests.RepeatedRound.Digest` pins it. -/
theorem verifier_number : Programs.verifier.number =
    ⟨0xacf5f9c375057e1cbfd7ea7a9c1b160ff4fd2d1d4a062e3e6fbaaf26eb3b2e99, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The instance at one round and challenges below four. -/
theorem digest_met : (placed deployment 1 3).digest =
    0x3ac96afbb02bc84c3060a4fa9aec21c79f79e230bc9643d2313c14b58111706b := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, placed, verifier_number]
  decide +kernel

/-- The instance at two rounds and challenges of a whole byte. -/
theorem digest_wide : (placed deployment 2 255).digest =
    0xc9ef6ef2a6b993f870441944cc684fcfddcbe800959ee3913c85b7b338a0b013 := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, placed, verifier_number]
  decide +kernel

/-- The deployment at another purpose, with the pin that it has there. -/
def elsewhere : ClosedDeployment := ⟨over [3] lineUse, 1, [pin]⟩

-- It is closed, and its instance has another digest.
example : taken elsewhere = true := by decide +kernel
example : (placed elsewhere 1 3).digest ≠ (placed deployment 1 3).digest := by
  rw [digest_met, Quod.Datum.Instance.digest, Quod.Datum.Instance.record, placed,
    verifier_number]
  decide +kernel

end QuodSchemesTests.RepeatedRound.Instance
