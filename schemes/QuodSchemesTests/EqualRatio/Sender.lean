module

import QuodSchemes.EqualRatio.Generated
import QuodLibrary.Transport.Wrapper

/-! The sender of the line around a speaking group's program that has operations of its own: the
equal-ratio scheme's, which samples a nonce and asks a hash. The sender takes the program's sends
and leaves the other operations to its caller. -/

namespace QuodSchemesTests.EqualRatio.Sender

open Quod.Datum QuodLibrary QuodSchemes.EqualRatio

/-- The line's sender around the scheme's speaking group, at one slot of 64 bytes. -/
def sender : Option Resolved :=
  Transport.lineProver [1] 0 64 1 stage.source.signature linkedSpeaker

/-- Whether the sender leaves an operation to its caller. -/
def leaves (key : OperationKey) : Option Bool :=
  sender.map (·.signature.interface.keys.contains key)

example : leaves Core.sample.key = some true := by decide +kernel
example : leaves QuodLibrary.Hash.challenge.key = some true := by decide +kernel
-- The speaking group sends, and its sender does not.
example : linkedSpeaker.signature.interface.keys.contains Core.send.key = true := by
  decide +kernel
example : leaves Core.send.key = some false := by decide +kernel

/-- The declarations of the scheme with those of a program. -/
def joined (program : Resolved) : Vocabulary :=
  ⟨vocabulary.types ++ program.source.vocabulary.types,
    vocabulary.functions ++ program.source.vocabulary.functions,
    vocabulary.operations ++ program.source.vocabulary.operations,
    vocabulary.kinds ++ program.source.vocabulary.kinds⟩

-- The sender is checked code in a vocabulary that holds the scheme's declarations and the
-- line's, and not in the line's alone.
example : (sender.map fun program => (joined program).check == .ok ()) = some true := by
  decide +kernel
example : (sender.map fun program => program.checked (joined program)) = some true := by
  decide +kernel
example : (sender.map fun program => program.checked program.source.vocabulary) = some false := by
  decide +kernel

end QuodSchemesTests.EqualRatio.Sender
