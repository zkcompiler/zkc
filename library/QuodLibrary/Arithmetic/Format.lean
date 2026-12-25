module

public import QuodLibrary.Arithmetic.Spec.Presented

/-!
# The laws of a presented field: its format and its coin

The formats of the arithmetic unit's carriers, at a field presented, read back what they write,
whatever follows it (`formats_readsBack`), and accept nothing but what they write
(`formats_canonical`), at every profile. So a field element has exactly one sequence of bytes, and
two elements are not written alike.

A coin of the field is reduced from bytes at the field's ranks (`rankedCoin_field`), so the bytes
that a coin needs are those that reduce to the number of elements (`coinReduces_field`).
-/

namespace QuodLibrary.Arithmetic

open Demonstrandum Quod.Datum

public section

/-! ## A natural in a number of bytes -/

/-- A natural is written in as many bytes as asked. -/
theorem naturalBytes_length (width value : Nat) : (naturalBytes width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [naturalBytes, ih]

/-- The bytes of a natural that they hold are that natural. -/
theorem bytesNatural_naturalBytes (width value : Nat) (fits : value < 256 ^ width) :
    bytesNatural (naturalBytes width value) = value := by
  induction width generalizing value with
  | zero =>
    simp only [Nat.pow_zero, Nat.lt_one_iff] at fits
    simp [naturalBytes, bytesNatural, fits]
  | succ width ih =>
    have after : value / 256 < 256 ^ width :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at fits)
    simp only [naturalBytes, bytesNatural, ih _ after, Nat.toUInt8, UInt8.toNat_ofNat']
    omega

/-- Bytes are the bytes of the natural that they are, in their number. -/
theorem naturalBytes_bytesNatural (bytes : List UInt8) :
    naturalBytes bytes.length (bytesNatural bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    have bound := byte.toNat_lt
    have low : (byte.toNat + 256 * bytesNatural rest) % 256 = byte.toNat := by omega
    have high : (byte.toNat + 256 * bytesNatural rest) / 256 = bytesNatural rest := by omega
    simp only [List.length_cons, naturalBytes, bytesNatural, low, high, ih]
    simp [Nat.toUInt8]

/-! ## A value of a presented type -/

namespace Presented

variable {F : Type} (presented : Presented F)

/-- A value is written in its number of bytes. -/
theorem write_length (value : F) : (presented.write value).length = presented.width :=
  naturalBytes_length _ _

/-- What is written reads back, with the bytes after it. -/
theorem read_write (value : F) (rest : List UInt8) :
    presented.read (presented.write value ++ rest) = some (value, rest) := by
  have length := presented.write_length value
  have front : (presented.write value ++ rest).take presented.width = presented.write value := by
    rw [← length, List.take_left]
  have after : (presented.write value ++ rest).drop presented.width = rest := by
    rw [← length, List.drop_left]
  have natural : bytesNatural (presented.write value) = (presented.ranked.rank value).val :=
    bytesNatural_naturalBytes _ _ ((presented.ranked.rank value).isLt.trans_le presented.fits)
  unfold read
  rw [ite_eq_left (by simp [length])]
  simp only [front, after, natural, Fin.eta, Fin.is_lt, ↓reduceDIte, presented.ranked.value_rank]

/-- What reads was written so: the bytes are those of the value, followed by the bytes left. -/
theorem write_of_read {bytes : List UInt8} {value : F} {rest : List UInt8}
    (reads : presented.read bytes = some (value, rest)) :
    bytes = presented.write value ++ rest := by
  unfold read at reads
  split at reads
  · rename_i enough
    split at reads
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj reads)
      have whole := naturalBytes_bytesNatural (bytes.take presented.width)
      rw [List.length_take_of_le enough] at whole
      rw [write, presented.ranked.rank_value, whole, List.take_append_drop]
    · cases reads
  · cases reads

end Presented

/-! ## The formats of the unit -/

variable (F : Type) (presented : Presented F)

/-- **What is written reads back**: the formats of a presented field read back what they write, at
every profile. -/
theorem formats_readsBack (profile : Nat) : (formats F presented).readsBack profile := by
  intro key value rest
  by_cases field : key = key% "field"
  · simp [formats, field, ByteArray.data_append, presented.read_write]
  · simp only [formats, field, ↓reduceDIte, ByteArray.empty_append]
    congr 2
    exact cast_eq_iff_heq.mpr (Subsingleton.helim (carrier_other F field) () value)

/-- **What reads was written so**: the formats of a presented field accept nothing but what they
write, at every profile. -/
theorem formats_canonical (profile : Nat) : (formats F presented).canonical profile := by
  intro key bytes value rest reads
  by_cases field : key = key% "field"
  · simp only [formats, field, ↓reduceDIte, Option.map_eq_some_iff] at reads ⊢
    obtain ⟨⟨found, left⟩, reads, same⟩ := reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    apply ByteArray.ext
    simpa [← Array.toList_inj, ByteArray.data_append] using presented.write_of_read reads
  · simp only [formats, field, ↓reduceDIte, ByteArray.empty_append, Option.some.injEq] at reads ⊢
    exact (Prod.mk.inj reads).2

/-! ## The coin of the field -/

/-- The values that a coin of the field is reduced to are the elements as they are ranked. -/
theorem rankedCoin_field : rankedCoin (carrier F) (ranks F presented) (.primitive key% "field") =
    some presented.ranked := rfl

/-- A coin of the field is reduced from a number of bytes exactly where that many bytes reduce to
the number of elements. -/
theorem coinReduces_field (bytes : Nat) :
    coinReduces (ranks F presented).sizes bytes (.primitive key% "field") =
      reduces bytes presented.ranked.size := rfl

end

end QuodLibrary.Arithmetic
