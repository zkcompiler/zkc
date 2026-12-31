module

import QuodLibrary.Transport.Wrapper
import QuodSchemes.Schnorr.Spec

/-!
# The sender of the line around a program with operations of its own

The prover of a signature draws a nonce and asks the hash of the message. The sender of the line
around its program sends what the program says to the verifier, and leaves the other operations to
its caller. It is checked code where the units of the text and the hash of the line are declared,
and not where the line's are alone.
-/

namespace QuodSchemesTests.Schnorr.Sender

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes.Schnorr

/-- The program of the prover of a signature. -/
def speaker : Resolved := ((scheme 0).speaker vocabulary).get (by decide +kernel)

/-- The line's sender around it, at one slot of 64 bytes. -/
def sender : Option Resolved :=
  Transport.lineProver [1] 0 64 1 Signing.linked.source.signature speaker

/-- Whether the sender leaves an operation to its caller. -/
def leaves (key : OperationKey) : Option Bool :=
  sender.map (·.signature.interface.keys.contains key)

/-- **It leaves the sample and the hash of the message.** -/
example : [Core.sample.key, MessageHash.challenge.key].map leaves = [some true, some true] := by
  decide +kernel

/-- **It leaves no message.** The program around which it is says one. -/
example : speaker.signature.interface.keys.contains Core.send.key = true ∧
    leaves Core.send.key = some false := by decide +kernel

/-- What the units of the text declare. -/
def units : List UnitData :=
  [Arithmetic.declarations, Group.declarations, MessageHash.declarations]

/-- What the line declares at one slot of 64 bytes. -/
def line : UnitData := Transport.declarations 64 1

/-- **It is checked code where the units of the text and the line are declared**, and not where the
line is alone. -/
example : [units ++ [line], [line]].map (fun declared =>
    let vocabulary := UnitData.vocabulary [] declared
    (vocabulary.check == .ok (), sender.map (·.checked vocabulary))) =
      [(true, some true), (true, some false)] := by decide +kernel

end QuodSchemesTests.Schnorr.Sender
