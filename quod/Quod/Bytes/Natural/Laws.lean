module

public import Quod.Bytes.Natural

/-!
# The laws of the bytes of a natural

The reader and the writer of a natural are inverse to each other. What is written is read back
(`readNatural_writeNatural`), and what is read was written (`readNatural_canonical`): the
reader refuses every sequence of bytes that is not the writer's form of a natural. So two
naturals have different bytes (`writeNatural_injective`), and one natural has no second
sequence of bytes.
-/

namespace Quod.Datum.Bytes

public section

/-- A natural below the fuel is read back from its digits, followed by any bytes. -/
theorem readNatural_writeNaturalWithin :
    (fuel value : Nat) → value < fuel → (rest : List UInt8) →
      readNatural (writeNaturalWithin fuel value ++ rest) = some (value, rest)
  | 0, _, below, _ => absurd below (Nat.not_lt_zero _)
  | fuel + 1, value, below, rest => by
    unfold writeNaturalWithin
    by_cases small : value < 128
    · have digit : value.toUInt8.toNat = value := by
        simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_succ_eq_iff_lt,
          Nat.succ_eq_add_one, Nat.reduceAdd]
        omega
      simp only [small, ↓reduceIte, List.cons_append, List.nil_append, readNatural, digit]
    · have high : value / 128 < fuel := by omega
      have digit : (value % 128 + 128).toUInt8.toNat = value % 128 + 128 := by
        simp only [Nat.toUInt8, UInt8.ofNat_add, UInt8.reduceOfNat, UInt8.toNat_add,
          UInt8.toNat_ofNat', Nat.reducePow, UInt8.reduceToNat, Nat.mod_add_mod,
          Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one, Nat.reduceAdd]
        omega
      have notZero : value / 128 ≠ 0 := by omega
      have notDigit : ¬value % 128 + 128 < 128 := by omega
      simp only [small, ↓reduceIte, List.cons_append, readNatural, digit, notDigit,
        readNatural_writeNaturalWithin fuel (value / 128) high rest, notZero,
        Option.some.injEq, Prod.mk.injEq, and_true]
      omega

/-- A natural is read back from its bytes, followed by any bytes. -/
theorem readNatural_writeNatural (value : Nat) (rest : List UInt8) :
    readNatural (writeNatural value ++ rest) = some (value, rest) :=
  readNatural_writeNaturalWithin (value + 1) value (Nat.lt_succ_self value) rest

/-- The digits of a natural do not depend on the fuel, once the natural is below it. -/
theorem writeNaturalWithin_fuel :
    ∀ (f g v : Nat), v < f → v < g → writeNaturalWithin f v = writeNaturalWithin g v
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, g + 1, v, hf, hg => by
    unfold writeNaturalWithin
    by_cases small : v < 128
    · simp [small]
    · simp only [small, ↓reduceIte, List.cons.injEq, true_and]
      exact writeNaturalWithin_fuel f g (v / 128) (by omega) (by omega)

/-- What the reader accepts is the writer's form: bytes from which a natural is read are the
bytes of that natural, followed by the bytes that are left. So a natural has one sequence of
bytes that is read as it. -/
theorem readNatural_canonical : ∀ (bytes : List UInt8) (v : Nat) (rest : List UInt8),
    readNatural bytes = some (v, rest) → bytes = writeNatural v ++ rest
  | [], _, _, h => by simp [readNatural] at h
  | byte :: tail, v, rest, h => by
    have bound := byte.toNat_lt
    unfold readNatural at h
    by_cases small : byte.toNat < 128
    · simp only [small, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold writeNatural writeNaturalWithin
      simp [small]
    · simp only [small, ↓reduceIte] at h
      split at h
      · rename_i high after hr
        by_cases z : high = 0
        · simp [z] at h
        · simp only [z, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ih := readNatural_canonical tail high after hr
          subst ih
          unfold writeNatural
          rw [show byte.toNat - 128 + 128 * high + 1 = (byte.toNat - 128 + 128 * high) + 1 from rfl]
          unfold writeNaturalWithin
          have notSmall : ¬ (byte.toNat - 128 + 128 * high < 128) := by omega
          have digit : ((byte.toNat - 128 + 128 * high) % 128 + 128).toUInt8 = byte := by
            apply UInt8.toNat_inj.mp
            simp only [Nat.toUInt8, UInt8.toNat_ofNat']
            omega
          have quotient : (byte.toNat - 128 + 128 * high) / 128 = high := by omega
          simp only [notSmall, ↓reduceIte, digit, quotient, List.cons_append, List.cons.injEq,
            true_and]
          rw [writeNaturalWithin_fuel (byte.toNat - 128 + 128 * high) (high + 1) high
            (by omega) (by omega)]
          simp only [writeNaturalWithin]
      · simp at h

/-- Two naturals with the same bytes are the same natural. -/
theorem writeNatural_injective (first second : Nat)
    (same : writeNatural first = writeNatural second) : first = second := by
  have read := readNatural_writeNatural first []
  rw [same, readNatural_writeNatural second []] at read
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at read
  exact read.symm

end

end Quod.Datum.Bytes
