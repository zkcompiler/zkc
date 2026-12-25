module

import QuodLibrary.Transport.Unit
import QuodLibraryTests.Transport.Programs
import Quod.Datum.Check.Total

/-!
# Which code the transport makes as its verifier

`isLine` takes the wrapper of the line around two programs, at the purpose, the format, the slot and
the capacity that it was made at and at no other. It refuses the sender, a program alone, and
checked code around the same two programs that accepts at once and hashes nothing.
-/

namespace QuodLibraryTests.Transport.Unit

open Quod.Datum QuodLibrary.Transport
open QuodLibraryTests.Transport.Programs (heardType hearing decision accept)

/-- Whether the unit makes a verifier, as a transport at slots of one byte and blocks of two coins,
at the purpose of one byte 7 and the first format. -/
def taken (verifier : Resolved) : Bool := isLine 1 2 [7] 0 verifier

/-- The line around the two programs of the tests. -/
def made (purpose : List UInt8) (format width capacity : Nat) : Resolved :=
  lineEntry purpose format width capacity (.mk hearing 0 [] [] [] []) (.mk decision 0 [] [] [] []) 0
    [.bool, heardType, Core.unit] []

example : taken (made [7] 0 1 2) = true := by decide +kernel
example (purpose : List UInt8) (format width capacity : Nat) :
    isLine width capacity purpose format (made purpose format width capacity) = true :=
  isLine_lineEntry ..
-- Another purpose, format, slot and capacity.
example : taken (made [8] 0 1 2) = false := by decide +kernel
example : taken (made [7] 1 1 2) = false := by decide +kernel
example : taken (made [7] 0 2 2) = false := by decide +kernel
example : taken (made [7] 0 1 3) = false := by decide +kernel

/-- Code that takes what a verifier of the line takes, has the same two programs in its first two
slots, and accepts at once. -/
def idle : Resolved :=
  .mk {
    vocabulary := ⟨[], [], [], []⟩
    families := []
    interfaces := [.queries]
    slots := [hearing.signature, decision.signature]
    packages := []
    signature := ⟨0, [.bytes, .bool, .bytes], Core.unit, ⟨[], [.direct 0]⟩⟩
    body := accept } 0 [] [[]]
    [(.mk hearing 0 [] [] [] [], []), (.mk decision 0 [] [] [] [], [])] []

-- It is checked code that cannot stop, and no line.
example : idle.checked (vocabulary 1 2) = true ∧ idle.stopFree = true := by decide +kernel
example : taken idle = false := by decide +kernel

-- The sender at the same root, and a decision alone.
example : taken (senderInstance (lineRoot [7]) 0 1 2 (.mk hearing 0 [] [] [] []) 0 1
    [.bool, heardType, Core.unit] []) = false := by decide +kernel
example : taken (.mk decision 0 [] [] [] []) = false := by decide +kernel

end QuodLibraryTests.Transport.Unit
