module

public import Demonstrandum.Semantics.Spec.Format

/-!
Real formats of a small carrier for the tests: a trit is one byte, which depends on the
profile. They read back what they write at every profile, and they accept nothing but what
they write, so a law that assumes either of the formats of the primitive types has an
instance.
-/

open Demonstrandum

@[expose] public section

namespace DemonstrandumTests

/-- A trit as a byte at a profile: itself at profile zero, three more at every other. -/
def tritByte (profile : Nat) (value : Fin 3) : UInt8 :=
  (value.val + if profile = 0 then 0 else 3).toUInt8

/-- The trit that a byte is at a profile, if it is one. -/
def tritOfByte (profile : Nat) (byte : UInt8) : Option (Fin 3) :=
  let shift := if profile = 0 then 0 else 3
  if inside : shift ≤ byte.toNat ∧ byte.toNat - shift < 3 then some ⟨byte.toNat - shift, inside.2⟩
  else none

/-- The formats of trits at every key: one byte, read only where it is a trit at the profile.
A coin of a trit is a byte below three. -/
def trits : Formats (fun _ => Fin 3) where
  write profile _ value := ⟨#[tritByte profile value]⟩
  read profile _ bytes :=
    match bytes.data.toList with
    | byte :: rest => (tritOfByte profile byte).map fun value => (value, ⟨rest.toArray⟩)
    | [] => none
  coin _ bytes :=
    match bytes.data.toList with
    | byte :: rest => (tritOfByte 0 byte).map fun value => (value, ⟨rest.toArray⟩)
    | [] => none

/-- A trit is read back from its byte at every profile. -/
theorem tritOfByte_tritByte (profile : Nat) (value : Fin 3) :
    tritOfByte profile (tritByte profile value) = some value := by
  obtain ⟨_ | _ | _ | _, below⟩ := value
  all_goals first
    | omega
    | by_cases zero : profile = 0 <;> simp [tritOfByte, tritByte, zero]

/-- The formats of trits read back what they write, at every profile. -/
theorem trits_readsBack (profile : Nat) : trits.readsBack profile := by
  intro key value rest
  simp [trits, ByteArray.data_append, tritOfByte_tritByte]

/-- A byte that is a trit at a profile is the byte of that trit. -/
theorem tritByte_of_tritOfByte (profile : Nat) (byte : UInt8) (value : Fin 3)
    (read : tritOfByte profile byte = some value) : tritByte profile value = byte := by
  unfold tritOfByte at read
  unfold tritByte
  have bound := byte.toNat_lt
  by_cases zero : profile = 0
  all_goals
    simp only [zero, ↓reduceIte] at read ⊢
    split at read
    · obtain rfl := Option.some.inj read
      apply UInt8.toNat_inj.mp
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    · cases read

/-- The formats of trits accept nothing but what they write, at every profile: bytes from
which a trit is read are its byte, followed by the bytes that are left. -/
theorem trits_canonical (profile : Nat) : trits.canonical profile := by
  intro key bytes value rest read
  simp only [trits] at read
  split at read
  · rename_i byte after whole
    cases reads : tritOfByte profile byte with
    | none => simp [reads] at read
    | some found =>
      simp only [reads, Option.map_some, Option.some.injEq] at read
      obtain ⟨sameValue, sameRest⟩ := Prod.mk.inj read
      subst value rest
      apply ByteArray.ext
      rw [ByteArray.data_append, ← Array.toList_inj]
      simp [whole, trits, tritByte_of_tritOfByte profile byte found reads]
  · cases read

end DemonstrandumTests

end
