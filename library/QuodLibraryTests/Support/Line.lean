module

public import Demonstrandum.Bridge.Line.Address

/-! The fixed function that the tests put in place of the line's hash.

A line is the frame of a root, the frame of the input (the tag, the naturals and the bytes of the
claim) and the frames of the chunks heard. The root is a digest of the verifier's code, so a
function of the whole line gives other coins whenever that code changes. The function of the tests
(`cellByte`) reads what comes after the frame of the root, so its coins depend on the tag, the
naturals, the claim and the chunks heard and on nothing else (`cellByte_root`).

A test about the root itself still sees it in two ways: a run notes the whole line that it asks,
and `wholeLineByte` is the same function of the whole line, the root with it. -/

namespace QuodLibraryTests

open Demonstrandum

@[expose] public section

/-- Bytes mixed in order into one below 256, each step 31 times what came before and the byte, and
then an offset added. Two lists of the same sum in another order are told apart, and since 31 is
odd the result has the parity of the offset and the sum of the bytes. -/
def mixedByte (offset : Nat) (bytes : List UInt8) : Nat :=
  (bytes.foldl (fun mixed byte => (31 * mixed + byte.toNat) % 256) 0 + offset) % 256

/-- What a line holds after its first frame, the root's; a line that starts with no frame is left
whole. -/
def afterRoot (line : List UInt8) : List UInt8 :=
  match chunkFrames.next line with
  | some (_, rest) => rest
  | none => line

/-- The byte that the hash of the tests gives a line at an offset: a function of what the line
holds after the frame of its root. -/
def cellByte (offset : Nat) (line : List UInt8) : Nat := mixedByte offset (afterRoot line)

/-- The same function of the whole line, for a test whose outcome turns on the root. -/
def wholeLineByte (offset : Nat) (line : List UInt8) : Nat := mixedByte offset line

end

public section

/-- The byte of a line is the same at every root. -/
theorem cellByte_root (offset : Nat) (root other input : List UInt8) (heard : List (List UInt8)) :
    cellByte offset (addressCell root input heard) =
      cellByte offset (addressCell other input heard) := by
  simp only [cellByte, afterRoot, addressCell, framedLine, chunkFrames.readsBack]

-- Two lines whose bytes have the same sum in another order have other bytes.
example : cellByte 0 (addressCell [7] [1, 2] []) ≠ cellByte 0 (addressCell [7] [2, 1] []) := by
  decide
-- The function of the whole line tells two roots apart.
example : wholeLineByte 0 (addressCell [7] [1, 2] []) ≠
    wholeLineByte 0 (addressCell [8] [1, 2] []) := by
  decide

end

end QuodLibraryTests
