module

public import Demonstrandum.Semantics.Spec.Format

/-!
Real formats of a small carrier for the tests: a trit is one byte, which depends on the
profile. They read back what they write at every profile, so a law that assumes it of the
formats of the primitive types has an instance.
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

end DemonstrandumTests

end
