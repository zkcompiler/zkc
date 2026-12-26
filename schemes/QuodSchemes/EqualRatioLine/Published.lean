module

public import QuodLibrary.Arithmetic.Primes
public import QuodSchemes.EqualRatioLine.Instance
import Demonstrandum.Statement.Published.Bounds
import QuodSchemes.EqualRatioLine.Completeness
import QuodSchemes.EqualRatioLine.Soundness

/-!
# What is published of equal ratio over the line

A claim is four field elements `(g, h, u, v)`, and a witness is one, `x`. The two are related where
`u = x * g` and `v = x * h` (`Ratio`). The field is the integers modulo a prime that the deployment
gives, each written in the bytes that it gives.

Soundness (`sound`) bounds the chance that the verifier accepts a claim that has no witness. Each
line that the player hashes, and the one that the verifier hashes, is one guess of the coin, and a
guess is right with a chance of at most one in the number of field elements times the bias of a
slot, which is `1 + 1 / 16 ^ width` at a slot of `width` bytes. Completeness (`complete`) says that
what the generated prover gives of a claim and its witness is always accepted. Both hold at every
slot whose premises are decided (`Decided`), every prime that the bytes of a slot reduce to, and
every number of bytes that holds its residues.

That the modulus is a prime is a premise. The digest names the modulus, and no unit asks that it is
a prime, so who publishes a statement at a modulus proves it of that number.

They follow from the scheme's goals (`sound_holds`, `complete_holds`).

**At the field of the integers modulo `2 ^ 255 - 19`**, each in 32 bytes, and a slot of 64 bytes,
the least that reduces to it, both are here as a user of the verifier reads them (`sound_p25519`,
`complete_p25519`). Each names the instance by its digest and has no premise, since the number is
proved a prime (`QuodLibrary.Arithmetic.Primes.p25519_prime`).
-/

namespace QuodSchemes.EqualRatioLine.Published

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (Primes.p25519 Takes carrier)

public section

/-- The type of a field element. -/
abbrev element : GroundTy := .primitive key% "field"

/-- The type of a claim: four field elements. -/
abbrev claim : GroundTy := .tuple [element, element, element, element]

/-- **The relation**: the witness `x` of a claim `(g, h, u, v)` is the ratio of `u` to `g` and that
of `v` to `h`. -/
@[expose] def Ratio (F : Type) [Mul F] : F × F × F × F × Unit → F → Prop :=
  fun (g, h, u, v, _) x => u = x * g ∧ v = x * h

variable {width modulus bytes : Nat}

/-- A slot that reduces to a number above one has some bytes. -/
theorem slot_positive (fits : reduces width modulus = true) (above : 1 < modulus) : 0 < width := by
  refine Nat.pos_of_ne_zero fun none => ?_
  subst none
  obtain ⟨_, divides | most⟩ := (reduces_iff 0 modulus).mp fits
  · exact absurd (Nat.le_of_dvd Nat.one_pos divides) (Nat.not_le.mpr above)
  · exact absurd most (Nat.not_le.mpr above)

/-- The bound of soundness for a player that asks nothing is below one, at every slot that reduces
to a number above one. -/
theorem guess_below (fits : reduces width modulus = true) (above : 1 < modulus) :
    (((0 : Nat) : ENNReal) + 1) * (slotRatio width * (1 / (modulus : ENNReal))) < 1 := by
  have slot : 1 < 16 ^ width := Nat.one_lt_pow (slot_positive fits above).ne' (by decide)
  have fewer : 16 ^ width + 1 < 16 ^ width * modulus := by nlinarith
  have whole : (((0 : Nat) : ENNReal) + 1) * (slotRatio width * (1 / (modulus : ENNReal))) =
      ((16 ^ width + 1 : Nat) : ENNReal) / ((16 ^ width * modulus : Nat) : ENNReal) := by
    rw [Nat.cast_zero, zero_add, one_mul, slotRatio, Nat.cast_mul, one_div, div_eq_mul_inv,
      div_eq_mul_inv, mul_assoc, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _))
        (.inl (ENNReal.natCast_ne_top _))]
  rw [whole]
  exact ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact_mod_cast fewer)

/-- **Soundness of the instance**: a guess of the coin at each line hashed and at the verifier's
own, one in the number of field elements times the bias of a slot. -/
theorem sound (decided : Decided width) [prime : Fact modulus.Prime]
    (takes : Takes modulus bytes) (fits : reduces width modulus = true) :
    (deployed width modulus bytes).Sound QuodLibrary.catalogue (carrier (ZMod modulus)) claim
      element (Ratio (ZMod modulus))
      fun budget => (budget key% "line.queries" + 1) *
        ((16 ^ width + 1 : Nat) / (16 ^ width : Nat) * (1 / modulus)) where
  unrelated := ⟨claimAt 1 1 0 1, fun (x : ZMod modulus) (related : 0 = x * 1 ∧ 1 = x * 1) =>
    zero_ne_one (related.1.trans related.2.symm)⟩
  below := guess_below fits prime.out.one_lt
  bounded := by
    have : NeZero modulus := ⟨prime.out.ne_zero⟩
    have wide := slot_positive fits prime.out.one_lt
    let := uniform modulus
    refine ⟨vocabulary width, deployedAssembly takes decided, runsAt takes decided wide,
      linkedRelation, computes takes decided, fun budget => ?_⟩
    rw [model_eq takes decided]
    intro player within
    have holds := ((statement_iff decided (ZMod modulus) (presented modulus bytes takes) fits
      (request width) _).mp (sound_holds (ZMod modulus) _ decided fits)).2
    exact holds.bounds
      (by simp [scheme, goal, property, Property.completeness, Property.soundness]) rfl
      (soundness_prepared (scheme width modulus)
        (verifier_generated modulus (read decided (ZMod modulus) _)) rfl
        (inputs modulus (read decided (ZMod modulus) _)))
      (errorAt_sound width prime.out.pos budget) player within

/-- **Completeness of the instance and its generated prover**, with no error. -/
theorem complete (decided : Decided width) [prime : Fact modulus.Prime]
    (takes : Takes modulus bytes) (fits : reduces width modulus = true) :
    (deployed width modulus bytes).Complete QuodLibrary.catalogue (proverCode width)
      (carrier (ZMod modulus)) claim element (Ratio (ZMod modulus)) fun _ => 0 where
  related := ⟨claimAt 1 1 1 1, (1 : ZMod modulus), (mul_one 1).symm, (mul_one 1).symm⟩
  below := zero_lt_one
  bounded := by
    have : NeZero modulus := ⟨prime.out.ne_zero⟩
    have wide := slot_positive fits prime.out.one_lt
    let := uniform modulus
    refine ⟨vocabulary width, deployedAssembly takes decided, runsAt takes decided wide,
      proves takes decided, linkedRelation, computes takes decided, fun budget => ?_⟩
    rw [model_eq takes decided]
    intro player within
    have holds := ((statement_iff decided (ZMod modulus) (presented modulus bytes takes) fits
      (request width) _).mp (complete_holds decided (ZMod modulus) _ fits)).2
    exact holds.bounds
      (by simp [scheme, EqualRatioLine.complete, property, Property.completeness]) rfl
      (completeness_prepared (scheme width modulus)
        (verifier_generated modulus (read decided (ZMod modulus) _))
        (prover_generated modulus (read decided (ZMod modulus) _)) rfl nofun
        (proverInputs modulus (read decided (ZMod modulus) _)))
      (errorAt_complete budget) player within

/-! ## At the integers modulo `2 ^ 255 - 19` -/

/-- What is decided at a slot of 64 bytes. -/
theorem decided_wide : Decided 64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The arithmetic unit takes the prime of 255 bits in 32 bytes. -/
theorem takes_p25519 : Takes Primes.p25519 32 := by decide +kernel

/-- The digest of the generated verifier at a slot of 64 bytes. -/
theorem verifier_number : (verifierCode 64).number =
    ⟨0x4577df9c36a275ba973685a2fdf2497ce7a48dcd3e2cf4005c3a042c3c0a4829, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the generated prover at a slot of 64 bytes. -/
theorem prover_number : (proverCode 64).number =
    ⟨0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the instance. -/
theorem digest_p25519 : (deployed 64 Primes.p25519 32).digest =
    0x6d83a4776801ab517252702ee1a4371954c66273f7c4d3e7bb4b48031f52f1a3 := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

/-- **Soundness of equal ratio over the line, as it is published**, over the integers modulo
`2 ^ 255 - 19`: a player that hashes `q` lines makes the verifier accept a claim with no witness
with a chance of at most `(q + 1) * (1 + 1 / 16 ^ 64) / (2 ^ 255 - 19)`. -/
theorem sound_p25519 : Sound QuodLibrary.catalogue
    0x6d83a4776801ab517252702ee1a4371954c66273f7c4d3e7bb4b48031f52f1a3
    (carrier (ZMod (2 ^ 255 - 19))) claim element (Ratio (ZMod (2 ^ 255 - 19)))
    fun budget => (budget key% "line.queries" + 1) *
      ((16 ^ 64 + 1 : Nat) / (16 ^ 64 : Nat) * (1 / (2 ^ 255 - 19 : Nat))) :=
  ⟨deployed 64 Primes.p25519 32, digest_p25519, sound decided_wide takes_p25519 (by decide +kernel)⟩

/-- **Completeness of equal ratio over the line, as it is published**, over the integers modulo
`2 ^ 255 - 19`: the verifier always accepts what the prover gives of a claim and its witness. -/
theorem complete_p25519 : Complete QuodLibrary.catalogue
    0x6d83a4776801ab517252702ee1a4371954c66273f7c4d3e7bb4b48031f52f1a3
    0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a
    (carrier (ZMod (2 ^ 255 - 19))) claim element (Ratio (ZMod (2 ^ 255 - 19))) fun _ => 0 :=
  ⟨deployed 64 Primes.p25519 32, proverCode 64, digest_p25519, prover_number,
    complete decided_wide takes_p25519 (by decide +kernel)⟩

end

end QuodSchemes.EqualRatioLine.Published
