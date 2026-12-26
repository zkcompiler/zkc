module

public import Quod.Datum.Key

/-!
# A key and its bytes determine each other

A key is the number of the bytes of its name, no digit zero. The key of the bytes of a key is the
key (`Key.ofBytes_bytes`), and the bytes of the key of bytes are the bytes (`Key.bytes_ofBytes`).

So the key of a declaration of a use (`Key.within`) has the bytes of the use, a slash and the bytes
of the declaration's key (`Key.bytes_within`): two declarations of one use have two keys
(`Key.within_injective`), and a declaration of a use is no key whose bytes have no slash
(`Key.within_ne`).
-/

namespace Quod.Datum

public section

namespace Key

/-! ## The key of the bytes of a key -/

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

/-! ## The bytes of the key of bytes -/

/-- The digits of the number of bytes in reverse, in front of `done`, at fuel no less than their
count, are the bytes in front of `done`. -/
private theorem digits_foldl : ∀ (reversed : List UInt8) (fuel : Nat) (done : List UInt8),
    reversed.length ≤ fuel →
      digits fuel (reversed.reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0) done =
        reversed.reverse ++ done
  | [], fuel, done, _ => by cases fuel <;> rfl
  | byte :: reversed, 0, _, enough => by simp at enough
  | byte :: reversed, fuel + 1, done, enough => by
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold digits
    have below := byte.toNat_lt
    simp only [show ¬ reversed.reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0 *
      256 + byte.toNat + 1 = 0 from by omega, ↓reduceIte]
    have rest : (reversed.reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0 * 256 +
        byte.toNat + 1 - 1) / 256 =
          reversed.reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0 := by omega
    have last : ((reversed.reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0 * 256 +
        byte.toNat + 1 - 1) % 256).toUInt8 = byte := by
      rw [show (reversed.reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0 * 256 +
        byte.toNat + 1 - 1) % 256 = byte.toNat from by omega]
      exact UInt8.ofNat_toNat
    rw [rest, last, digits_foldl reversed fuel _ (by simpa using enough), List.append_assoc]
    rfl

/-- Two hundred and fifty-six to the count of bytes is within the number of the bytes, times two
hundred and fifty-five, and one: no digit is zero. -/
private theorem pow_le_foldl : ∀ reversed : List UInt8, 256 ^ reversed.length ≤
    255 * reversed.reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0 + 1
  | [] => Nat.le_refl _
  | byte :: reversed => by
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_cons,
      Nat.pow_succ]
    have before := pow_le_foldl reversed
    omega

/-- **The bytes of the key of bytes are the bytes**: with `ofBytes_bytes`, a sequence of bytes and
its key determine each other. -/
theorem bytes_ofBytes (bytes : ByteArray) : (ofBytes bytes).bytes = bytes := by
  obtain ⟨data⟩ := bytes
  obtain ⟨reversed, rfl⟩ : ∃ reversed : List UInt8, data = reversed.reverse.toArray :=
    ⟨data.toList.reverse, by simp⟩
  unfold ofBytes Key.bytes
  rw [foldl_list]
  dsimp only
  rw [digits_foldl reversed _ [] ?_, List.append_nil]
  cases reversed with
  | nil => exact Nat.zero_le _
  | cons byte reversed =>
    have bound := pow_le_foldl (byte :: reversed)
    rw [List.length_cons, Nat.pow_succ] at bound
    generalize (byte :: reversed).reverse.foldl (fun code byte => code * 256 + byte.toNat + 1) 0 =
      code at bound ⊢
    have positive : code ≠ 0 := by
      rintro rfl
      have := Nat.pow_pos (n := reversed.length) (show 0 < 256 by decide)
      omega
    have least : 2 ^ (8 * reversed.length) ≤ code := by
      rw [Nat.pow_mul]
      change 256 ^ reversed.length ≤ code
      omega
    have := (Nat.le_log2 positive).mpr least
    rw [List.length_cons]
    omega

/-- Two sequences of bytes with one key are one. -/
theorem ofBytes_injective : Function.Injective ofBytes := fun first second same => by
  rw [← bytes_ofBytes first, same, bytes_ofBytes]

/-- The bytes of a key within a use: the bytes of the use, a slash, and the bytes of the key. -/
theorem bytes_within (use key : Key) :
    (within use key).bytes = ⟨use.bytes.data ++ "/".toUTF8.data ++ key.bytes.data⟩ :=
  bytes_ofBytes _

/-- **Two keys within one use are one key**: a use declares its declarations under keys as far
apart as the declarations' own. -/
theorem within_injective (use : Key) : Function.Injective (within use) :=
  fun first second same => by
  have bytes := congrArg (·.data.toList) (ofBytes_injective same)
  simp only [Array.toList_append, List.append_cancel_left_eq] at bytes
  rw [← ofBytes_bytes first, ← ofBytes_bytes second]
  exact congrArg ofBytes (ByteArray.ext (Array.ext' bytes))

/-- **A key within a use is no key whose bytes have no slash.** -/
theorem within_ne (use key : Key) {other : Key} (plain : (47 : UInt8) ∉ other.bytes.data.toList) :
    within use key ≠ other := fun same => by
  apply plain
  rw [← same, bytes_within]
  simp only [Array.toList_append, List.mem_append]
  exact .inl (.inr (by decide))

end Key

end

end Quod.Datum
