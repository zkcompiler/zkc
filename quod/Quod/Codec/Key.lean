module

public import Quod.Datum.Key
public import Quod.Codec.Reader

/-!
# The canonical bytes of a key

A key is the number of its name's bytes, so its canonical bytes are those bytes, as a sequence
of bytes, and a reader accepts any of them. They are apart from the key: what reads a key by
evaluation, as a statement does, reads no bytes.

Every key is read back from its bytes (`Key.read_write`): the number of the bytes of a key is
the key (`Key.ofBytes_bytes`).
-/

namespace Quod.Datum

@[expose] public section

namespace Key

/-- The canonical bytes of a key: its bytes. -/
def write (key : Key) : List UInt8 :=
  Codec.writeBytes key.bytes.data.toList

/-- A key: its bytes. Every sequence of bytes is the bytes of one key. -/
def read : Codec.Reader Key := do
  let bytes ← Codec.bytes
  return ofBytes ⟨bytes.toArray⟩

end Key

end

/-! ## The bytes of a key read back -/

public section

namespace Key

/-- A fold of the bytes of a byte array from its first to its last. -/
private theorem foldl_loop {β : Type} (step : β → UInt8 → β) (data : Array UInt8)
    (stop : Nat) (fits : stop ≤ (ByteArray.mk data).size) (whole : stop = data.toList.length) :
    ∀ (count position : Nat) (start : β), count + position = stop →
      ByteArray.foldlM.loop (m := Id) (fun done byte => pure (step done byte)) ⟨data⟩ stop fits
          count position start =
        (data.toList.drop position).foldl step start := by
  intro count
  induction count with
  | zero =>
    intro position start sum
    unfold ByteArray.foldlM.loop
    have : data.toList.drop position = [] := List.drop_eq_nil_of_le (by omega)
    rw [this]
    split <;> rfl
  | succ count ih =>
    intro position start sum
    unfold ByteArray.foldlM.loop
    have before : position < stop := by omega
    simp only [before, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons (by omega), List.foldl_cons,
      ← ih (position + 1) _ (by omega)]
    rfl

/-- The fold of a byte array is the fold of its bytes as a list. -/
private theorem foldl_list {β : Type} (step : β → UInt8 → β) (start : β) (bytes : List UInt8) :
    ByteArray.foldl step start ⟨bytes.toArray⟩ = bytes.foldl step start := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte, Nat.sub_zero]
  rw [foldl_loop step _ _ _ (by simp [ByteArray.size]) _ 0 _ (by omega)]
  simp
  rfl

/-- The number of the digits of a code below `256 ^ fuel`, in front of `done`, is the code in
front of `done`. -/
private theorem foldl_digits : ∀ (fuel code : Nat) (done : List UInt8), code < 256 ^ fuel →
    (digits fuel code done).foldl (fun code byte => code * 256 + byte.toNat + 1) 0 =
      done.foldl (fun code byte => code * 256 + byte.toNat + 1) code
  | 0, code, done, below => by
    have : code = 0 := by simp at below; omega
    subst this
    rfl
  | fuel + 1, code, done, below => by
    unfold digits
    by_cases zero : code = 0
    · subst zero; rfl
    · simp only [zero, ↓reduceIte]
      rw [foldl_digits fuel ((code - 1) / 256) _ (by rw [Nat.pow_succ] at below; omega),
        List.foldl_cons]
      congr 1
      have digit : ((code - 1) % 256).toUInt8.toNat = (code - 1) % 256 := by
        simp only [Nat.toUInt8, UInt8.toNat_ofNat']
        omega
      rw [digit]
      omega

/-- The key of the bytes of a key is the key. -/
theorem ofBytes_bytes (key : Key) : ofBytes key.bytes = key := by
  obtain ⟨code⟩ := key
  unfold ofBytes bytes
  rw [foldl_list]
  simp only
  rw [foldl_digits]
  · rfl
  · have own : code < 2 ^ (code.log2 + 1) := Nat.lt_log2_self
    have wider : 2 ^ (code.log2 + 1) ≤ 256 ^ (code.log2 / 8 + 1) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- A key is read back from its bytes, followed by any bytes. -/
theorem read_write : Codec.ReadsBack read write := by
  intro key rest
  simp only [read, write, StateT.run_bind, Codec.bytes_write, Codec.ok_bind]
  change Except.ok (ofBytes ⟨key.bytes.data.toList.toArray⟩, rest) = _
  rw [Array.toArray_toList, ofBytes_bytes]

theorem write_ne_nil (key : Key) : write key ≠ [] := Codec.writeBytes_ne_nil _

theorem write_injective : Function.Injective write := read_write.injective

end Key

end

end Quod.Datum
