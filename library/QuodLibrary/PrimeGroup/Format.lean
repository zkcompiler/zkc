module

public import QuodLibrary.PrimeGroup.Spec
import QuodLibrary.Arithmetic.Format

/-!
# The laws of the format of an element

What is written of an element reads back, whatever follows it (`Element.read_write`), and what reads
was written so (`Element.write_of_read`), where the bytes of an element hold every residue. So an
element has one sequence of bytes, and no bytes read as a residue that is not of the group.
-/

namespace QuodLibrary.PrimeGroup.Element

open Demonstrandum (bytesNatural)
open QuodLibrary.Arithmetic

public section

variable {modulus order width : Nat}

/-- What is written reads back, with the bytes after it. -/
theorem read_write (fits : modulus ≤ 256 ^ width) (x : Element modulus order)
    (rest : List UInt8) : read width (x.write width ++ rest) = some (x, rest) := by
  have length : (x.write width).length = width := naturalBytes_length _ _
  have natural : bytesNatural (x.write width) = x.residue :=
    bytesNatural_naturalBytes _ _ (x.below.trans_le fits)
  unfold read
  rw [ite_eq_left (by simp [length])]
  simp only [List.take_left' length, List.drop_left' length, natural]
  rw [dite_eq_left ⟨x.below, by rw [power_eq]; exact x.member⟩]

/-- What reads was written so: the bytes are those of the element, followed by the bytes left. -/
theorem write_of_read {bytes : List UInt8} {x : Element modulus order} {rest : List UInt8}
    (reads : read width bytes = some (x, rest)) : bytes = x.write width ++ rest := by
  unfold read at reads
  split at reads
  · next enough =>
    split at reads
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj reads)
      have whole := naturalBytes_bytesNatural (bytes.take width)
      rw [List.length_take_of_le enough] at whole
      rw [write, whole, List.take_append_drop]
    · cases reads
  · cases reads

end

end QuodLibrary.PrimeGroup.Element
