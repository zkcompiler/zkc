module

public import QuodLibrary.Digest.Spec

/-!
# The laws of the format of a digest

What is written of a digest reads back, whatever follows it (`read_write`), and what reads was
written so (`write_of_read`). A digest is written in as many bytes as its width (`write_length`), so
no byte of it takes two.
-/

namespace QuodLibrary.Digest

public section

variable {width : Nat}

/-- A digest is written in as many bytes as its width. -/
theorem write_length (value : Digest width) : (write value).length = width := List.length_ofFn

/-- What is written reads back, with the bytes after it. -/
theorem read_write (value : Digest width) (rest : List UInt8) :
    read width (write value ++ rest) = some (value, rest) := by
  have long := write_length value
  unfold read
  rw [dite_eq_left_of_eq_true (eq_true (by rw [List.length_append]; omega))]
  refine congrArg some (Prod.ext (funext fun place => ?_) (List.drop_left' long))
  dsimp only
  rw [List.getElem_append_left (by rw [long]; exact place.isLt)]
  simp [write]

/-- What reads was written so: the bytes are those of the digest, followed by the bytes left. -/
theorem write_of_read {bytes : List UInt8} {value : Digest width} {rest : List UInt8}
    (reads : read width bytes = some (value, rest)) : bytes = write value ++ rest := by
  unfold read at reads
  split at reads
  · next enough =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj reads)
    refine (List.take_append_drop width bytes).symm.trans (congrArg (· ++ bytes.drop width) ?_)
    refine List.ext_getElem ?_ fun place inside _ => ?_
    · rw [write_length, List.length_take_of_le enough]
    · simp [write]
  · cases reads

end

end QuodLibrary.Digest
