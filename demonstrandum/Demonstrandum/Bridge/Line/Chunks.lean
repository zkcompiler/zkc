module

public import Demonstrandum.Theory.Transport.Frames
public import Quod.Bytes.Natural
import Quod.Bytes.Natural.Laws

/-!
# Chunks: frames by length

The frames of chunks of bytes: a chunk is written as its length, in the datum's writing of
a natural, and then its bytes. A frame says where a chunk ends and nothing of what it is a
value of; a chunk is read as a value where the hearing hears it.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum.Bytes

public section

/-- Chunks of bytes, each written as its length and then its bytes. -/
@[expose] def chunkFrames : Frames (List UInt8) where
  frame chunk := writeNatural chunk.length ++ chunk
  next bytes :=
    match readNatural bytes with
    | some (length, rest) =>
      if length ≤ rest.length then some (rest.take length, rest.drop length) else none
    | none => none
  nonempty chunk := by
    simp only [writeNatural, ne_eq, List.append_eq_nil_iff, not_and]
    intro empty
    simp [writeNaturalWithin] at empty
    split at empty <;> simp at empty
  readsBack chunk rest := by
    simp [List.append_assoc, readNatural_writeNatural]
  canonical bytes chunk rest found := by
    split at found
    · rename_i length after read
      split at found
      · rename_i fits
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
        rw [readNatural_canonical bytes length after read]
        simp [List.length_take, Nat.min_eq_left fits]
      · cases found
    · cases found

end

end Demonstrandum
