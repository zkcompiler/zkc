module

public import Quod.Bytes.Frame

/-!
# Bytes as one natural

The kernel computes a sequence of bytes as a list slowly, and one natural with the number of the
bytes fast: it adds, shifts and cuts naturals with a library of its own. So from the pieces that a
writer of canonical bytes gives, the kernel computes packed bytes (`Pieces.pack`): the natural whose
digits in base 256 are the bytes, the first byte highest, and how many bytes there are, since zeros
in front are no part of the natural (`Packed`).

Packed bytes are joined piece by piece (`Packed.join`, written `++` as for lists). **Pieces pack to
the bytes that they write** (`Pieces.pack_eq`, of `Packed.of`), whatever writer gave them, and two
sequences of bytes with the same packed bytes are the same (`Packed.of_injective`).

**Evaluated naturals.** The kernel puts an argument in place unevaluated, so a natural that is used
twice is computed twice. `evaluated n next` gives `next` the value of `n`.

**Joining by halves.** The kernel finds an earlier result by the low 64 bits of a natural. Where a
long natural is built an item at a time, every step makes another long natural, and those whose low
bits are alike all fall together, as they do for a sequence that repeats itself. So the pieces of a
list are joined by halves (`joined`), which gives the same bytes (`joined_cons`).
Values nested in one another are joined from the innermost, and many hundreds of alike ones still
fall together.

Nothing here is compiled: a program that is run writes bytes as a list or an array.
-/

namespace Quod.Datum.Bytes

@[expose] public noncomputable section

/-- What follows a natural, given its value: the kernel evaluates the natural first, to see whether
it is zero. -/
@[reducible] def evaluated {α : Type} (value : Nat) (next : Nat → α) : α :=
  Nat.rec (next 0) (fun less _ => next (Nat.succ less)) value

/-- The natural whose digits in base 256 are the bytes, the first byte highest. -/
def number (bytes : List UInt8) : Nat :=
  bytes.foldl (fun high byte => high * 256 + byte.toNat) 0

/-- A sequence of bytes as one natural and its length. -/
structure Packed where
  /-- The natural whose digits in base 256 are the bytes. -/
  number : Nat
  /-- How many bytes there are. -/
  length : Nat

namespace Packed

/-- The packed bytes of a sequence of bytes. -/
def of (bytes : List UInt8) : Packed := ⟨Bytes.number bytes, bytes.length⟩

/-- The packed bytes of no byte. -/
def empty : Packed := ⟨0, 0⟩

/-- Packed bytes followed by others: the first natural moved up by the length of the second. -/
def join : Packed → Packed → Packed
  | ⟨first, before⟩, ⟨second, after⟩ =>
    evaluated (Nat.add (Nat.shiftLeft first (Nat.mul 8 after)) second) fun joined =>
      evaluated (Nat.add before after) fun length => ⟨joined, length⟩

instance : Append Packed := ⟨join⟩

end Packed

/-! ## The pieces of the frame -/

/-- The packed form of `writeNaturalWithin`. -/
def packNaturalWithin : (fuel : Nat) → Nat → Packed
  | 0, _ => .empty
  | fuel + 1, value =>
    match Nat.ble value 127 with
    | true => ⟨value, 1⟩
    | false => evaluated (Nat.div value 128) fun rest =>
      ⟨Nat.add (Nat.mod value 128) 128, 1⟩ ++ packNaturalWithin fuel rest

/-- The packed bytes of a natural. -/
def packNatural (value : Nat) : Packed := packNaturalWithin (Nat.succ value) value

/-- The first pieces of a list joined by halves, at most `2 ^ depth` of them, and what `next` gives
of them and of the pieces after them. -/
def joinedWithin (depth : Nat) : List Packed → (Packed → List Packed → Packed) → Packed :=
  Nat.rec (motive := fun _ => List Packed → (Packed → List Packed → Packed) → Packed)
    (fun pieces next => match pieces with
      | [] => next .empty []
      | piece :: rest => next piece rest)
    (fun _ half pieces next => match pieces with
      | [] => next .empty []
      | piece :: rest => half (piece :: rest) fun first rest =>
        half rest fun second rest => next (first ++ second) rest)
    depth

/-- The pieces of a list, one after another. -/
def joined (pieces : List Packed) : Packed :=
  joinedWithin (Nat.succ (Nat.log2 pieces.length)) pieces fun first _ => first

namespace Pieces

mutual

/-- The packed bytes of pieces. -/
def pack : Pieces → Packed
  | .natural value => packNatural value
  | .raw bytes => joined (bytes.map fun byte => ⟨byte.toNat, 1⟩)
  | .last count value => ⟨Nat.mod value (Nat.pow 256 count), count⟩
  | .append first second => first.pack ++ second.pack
  | .list items => packNatural items.length ++ joined (packAll items)
termination_by structural pieces => pieces

/-- The packed bytes of each item of a list. -/
def packAll : List Pieces → List Packed
  | [] => []
  | item :: rest => item.pack :: packAll rest
termination_by structural items => items

end

end Pieces

end

/-! ## Laws -/

public section

/-- What follows a natural is what follows its value. -/
@[simp] theorem evaluated_eq {α : Type} (value : Nat) (next : Nat → α) :
    evaluated value next = next value := by
  cases value <;> rfl

private theorem foldl_number (bytes : List UInt8) (high : Nat) :
    bytes.foldl (fun high byte => high * 256 + byte.toNat) high =
      high * 256 ^ bytes.length + number bytes := by
  induction bytes generalizing high with
  | nil => simp [number]
  | cons byte rest ih =>
    simp only [number, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, ih (0 * 256 + byte.toNat), Nat.pow_succ]
    grind

@[simp] theorem number_nil : number [] = 0 := rfl

theorem number_cons (byte : UInt8) (rest : List UInt8) :
    number (byte :: rest) = byte.toNat * 256 ^ rest.length + number rest := by
  rw [number, List.foldl_cons, foldl_number]
  simp

theorem number_append (first second : List UInt8) :
    number (first ++ second) = number first * 256 ^ second.length + number second := by
  rw [number, List.foldl_append, foldl_number]
  rfl

theorem number_lt (bytes : List UInt8) : number bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp
  | cons byte rest ih =>
    have := byte.toNat_lt
    rw [number_cons, List.length_cons, Nat.pow_succ]
    have : byte.toNat * 256 ^ rest.length ≤ 255 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem number_lastBytes (count value : Nat) :
    number (lastBytes count value) = value % 256 ^ count := by
  induction count with
  | zero => simp [lastBytes, Nat.mod_one]
  | succ count ih =>
    rw [lastBytes, number_cons, ih, length_lastBytes, Nat.toUInt8_eq, UInt8.toNat_ofNat',
      Nat.mod_mod, Nat.pow_succ, Nat.mod_mul]
    rw [Nat.mul_comm, Nat.add_comm]

/-- Two sequences of as many bytes with one natural are the same. -/
theorem number_injective : ∀ {first second : List UInt8}, first.length = second.length →
    number first = number second → first = second
  | [], [], _, _ => rfl
  | byte :: rest, other :: more, long, same => by
    simp only [List.length_cons, Nat.succ.injEq] at long
    rw [number_cons, number_cons, long] at same
    have low := number_lt rest
    have under := number_lt more
    rw [long] at low
    have positive : 0 < 256 ^ more.length := Nat.pow_pos (by decide)
    have high : byte.toNat = other.toNat := by
      have := congrArg (· / 256 ^ more.length) same
      simpa [Nat.mul_comm _ (256 ^ more.length), Nat.mul_add_div positive,
        Nat.div_eq_of_lt low, Nat.div_eq_of_lt under] using this
    rw [high] at same
    rw [UInt8.toNat_inj.mp high, number_injective long (Nat.add_left_cancel same)]

namespace Packed

/-- The packed bytes of two sequences, one after the other. -/
theorem of_append (first second : List UInt8) : of (first ++ second) = of first ++ of second := by
  show of (first ++ second) = join (of first) (of second)
  simp only [of, join, evaluated_eq, number_append, List.length_append, Packed.mk.injEq]
  refine ⟨?_, rfl⟩
  change _ = first.foldl _ 0 <<< (8 * _) + _
  rw [Nat.shiftLeft_eq, Nat.pow_mul]
  rfl

/-- Two sequences of bytes with the same packed bytes are the same. -/
theorem of_injective : Function.Injective of := fun _ _ same =>
  number_injective (congrArg length same) (congrArg Packed.number same)

end Packed

private theorem of_byte (value : Nat) (fits : value < 256) :
    Packed.of [value.toUInt8] = ⟨value, 1⟩ := by
  simp [Packed.of, number]
  omega

private theorem packNaturalWithin_eq (fuel value : Nat) :
    packNaturalWithin fuel value = .of (writeNaturalWithin fuel value) := by
  induction fuel generalizing value with
  | zero => rfl
  | succ fuel ih =>
    unfold packNaturalWithin writeNaturalWithin
    by_cases small : value < 128
    · rw [show Nat.ble value 127 = true from Nat.ble_eq.mpr (by omega), ite_eq_left small,
        of_byte value (by omega)]
    · have large : Nat.ble value 127 = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]
        omega
      rw [large, ite_eq_right small, ← List.singleton_append, Packed.of_append,
        of_byte _ (by omega), evaluated_eq, ih]
      rfl

theorem packNatural_eq (value : Nat) : packNatural value = .of (writeNatural value) :=
  packNaturalWithin_eq _ _

private theorem join_eq (first second : Packed) :
    first ++ second = ⟨first.number * 256 ^ second.length + second.number,
      first.length + second.length⟩ := by
  show Packed.join first second = _
  simp only [Packed.join, evaluated_eq]
  change (⟨first.number <<< (8 * second.length) + second.number, _⟩ : Packed) = _
  rw [Nat.shiftLeft_eq, Nat.pow_mul]
  rfl

private theorem join_assoc (first second third : Packed) :
    first ++ second ++ third = first ++ (second ++ third) := by
  simp only [join_eq, Packed.mk.injEq, Nat.pow_add]
  exact ⟨by grind, Nat.add_assoc ..⟩

private theorem join_empty (first : Packed) : first ++ Packed.empty = first := by
  simp [join_eq, Packed.empty]

private theorem empty_join (first : Packed) : Packed.empty ++ first = first := by
  simp [join_eq, Packed.empty]

/-- The pieces of a list joined from the last. -/
private def inTurn (pieces : List Packed) : Packed := pieces.foldr (· ++ ·) .empty

private theorem inTurn_append (first second : List Packed) :
    inTurn (first ++ second) = inTurn first ++ inTurn second := by
  induction first with
  | nil => exact (empty_join _).symm
  | cons piece rest ih =>
    show piece ++ inTurn (rest ++ second) = piece ++ inTurn rest ++ inTurn second
    rw [ih, join_assoc]

private theorem joinedWithin_eq (depth : Nat) (pieces : List Packed)
    (next : Packed → List Packed → Packed) :
    joinedWithin depth pieces next =
      next (inTurn (pieces.take (2 ^ depth))) (pieces.drop (2 ^ depth)) := by
  induction depth generalizing pieces next with
  | zero =>
    cases pieces with
    | nil => rfl
    | cons piece rest => exact congrArg (next · rest) (join_empty piece).symm
  | succ depth ih =>
    cases pieces with
    | nil => simp [joinedWithin, inTurn]
    | cons piece rest =>
      show (joinedWithin depth (piece :: rest) fun first rest =>
        joinedWithin depth rest fun second rest => next (first ++ second) rest) = _
      rw [ih, ih, List.drop_drop, ← inTurn_append, ← List.take_add, Nat.pow_succ, Nat.mul_two]

private theorem joined_inTurn (pieces : List Packed) : joined pieces = inTurn pieces := by
  rw [joined, joinedWithin_eq, List.take_of_length_le (Nat.le_of_lt Nat.lt_log2_self)]

/-- Joining by halves is joining one after another. -/
theorem joined_cons (piece : Packed) (rest : List Packed) :
    joined (piece :: rest) = piece ++ joined rest := by
  rw [joined_inTurn, joined_inTurn]
  rfl

private theorem joined_bytes (bytes : List UInt8) :
    joined (bytes.map fun byte => ⟨byte.toNat, 1⟩) = .of bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    rw [List.map_cons, joined_cons, ih, ← List.singleton_append (l := rest), Packed.of_append]
    simp [Packed.of, number]

mutual

/-- **The packed bytes of pieces are their bytes, packed.** -/
theorem Pieces.pack_eq : (pieces : Pieces) → pieces.pack = .of pieces.write
  | .natural value => packNatural_eq value
  | .raw bytes => joined_bytes bytes
  | .last count value => by
    rw [pack, write, Packed.of, number_lastBytes, length_lastBytes]
    rfl
  | .append first second => by
    rw [pack, write, Packed.of_append, pack_eq first, pack_eq second]
  | .list items => by rw [pack, write, Packed.of_append, packNatural_eq, packAll_eq items]

private theorem Pieces.packAll_eq :
    (items : List Pieces) → joined (packAll items) = .of (writeAll items)
  | [] => rfl
  | item :: rest => by
    rw [packAll, joined_cons, writeAll, Packed.of_append, pack_eq item, packAll_eq rest]

end

end

end Quod.Datum.Bytes
