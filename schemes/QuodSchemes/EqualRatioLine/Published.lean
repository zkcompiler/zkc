module

public import Demonstrandum.Publication.Goal
public import QuodLibrary.Arithmetic.Primes
public import QuodSchemes.EqualRatioLine.Instance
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
slot whose premises are decided (`Decided`) and that has no more bytes than the function that hashes
the line gives, every prime that the bytes of a slot reduce to, and every number of bytes that holds
its residues.

That the modulus is a prime is a premise. The digest names the modulus, and no unit asks that it is
a prime, so who publishes a statement at a modulus proves it of that number.

They follow from the scheme's goals (`sound_holds`, `complete_holds`). `sound_goal` and
`complete_goal` say of the two goals as they are written that they are published: the relation is
the one that the scheme's code computes, and the bound is the value of the goal's error.

**At the field of the integers modulo `2 ^ 255 - 19`**, each in 32 bytes, and a slot of 64 bytes,
the least that reduces to it, both are here as a user of the verifier reads them (`sound_p25519`,
`complete_p25519`). Each names the instance by its digest and has no premise, since the number is
proved a prime (`QuodLibrary.Arithmetic.Primes.p25519_prime`).

**They are the goals of the text** `equal_ratio_line.quod`. The instance is deployed as the text
chooses (`closed_p25519`), and the two goals of the text are published of it, at the relation of the
text (`sound_p25519_goal`, `complete_p25519_goal`).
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

/-- What the instance and the scheme have in common, at the scheme's assembly over the field of the
integers modulo the prime, where a coin is the element at a uniform residue. -/
theorem publishes (decided : Decided width) [prime : Fact modulus.Prime] [NeZero modulus]
    (takes : Takes modulus bytes) (wide : 0 < width) (room : width ≤ 2 ^ 37) :
    letI := uniform modulus
    Publishes (assembly width decided.checked (ZMod modulus) (presented modulus bytes takes))
      (overLine width (ZMod modulus) (presented modulus bytes takes)) (scheme width modulus)
      QuodLibrary.catalogue (deployed width modulus bytes) (types := carrier (ZMod modulus))
      (claim := claim) (witness := element) (Ratio (ZMod modulus)) :=
  let _ := uniform modulus
  { formed := formed decided wide room takes
    meant := ⟨deployedAssembly takes decided, meant takes decided wide, model_eq takes decided⟩
    verifier := (programs (ZMod modulus) (presented modulus bytes takes) modulus).verifier
    alone := rfl
    rightly := show Execution.readsRightly (verifierCode width) = true by cbv
    naturals := rfl
    computes := computes takes decided }

/-- **Soundness of the instance**: a guess of the coin at each line hashed and at the verifier's
own, one in the number of field elements times the bias of a slot. -/
theorem sound (decided : Decided width) (room : width ≤ 2 ^ 37) [prime : Fact modulus.Prime]
    (takes : Takes modulus bytes) (fits : reduces width modulus = true) :
    (deployed width modulus bytes).Sound QuodLibrary.catalogue (carrier (ZMod modulus)) claim
      element (Ratio (ZMod modulus))
      fun budget => (budget key% "line.queries" + 1) *
        ((16 ^ width + 1 : Nat) / (16 ^ width : Nat) * (1 / modulus)) := by
  have : NeZero modulus := ⟨prime.out.ne_zero⟩
  let := uniform modulus
  exact (publishes decided takes (slot_positive fits prime.out.one_lt) room).sound
    (sound_holds (ZMod modulus) (presented modulus bytes takes) decided fits) rfl
    (errorAt_sound width prime.out.pos)
    ⟨claimAt 1 1 0 1, fun (x : ZMod modulus) (related : 0 = x * 1 ∧ 1 = x * 1) =>
      zero_ne_one (related.1.trans related.2.symm)⟩
    (guess_below fits prime.out.one_lt)

/-- **Completeness of the instance and its generated prover**, with no error. -/
theorem complete (decided : Decided width) (room : width ≤ 2 ^ 37) [prime : Fact modulus.Prime]
    (takes : Takes modulus bytes) (fits : reduces width modulus = true) :
    (deployed width modulus bytes).Complete QuodLibrary.catalogue (proverCode width)
      (carrier (ZMod modulus)) claim element (Ratio (ZMod modulus)) fun _ => 0 := by
  have : NeZero modulus := ⟨prime.out.ne_zero⟩
  let := uniform modulus
  exact (publishes decided takes (slot_positive fits prime.out.one_lt) room).complete
    (complete_holds decided (ZMod modulus) (presented modulus bytes takes) fits) rfl
    (programs (ZMod modulus) (presented modulus bytes takes) modulus) rfl
    errorAt_complete
    ⟨claimAt 1 1 1 1, (1 : ZMod modulus), (mul_one 1).symm, (mul_one 1).symm⟩ zero_lt_one

/-- **The goal of soundness is published of the instance**, whatever the prover is. -/
theorem sound_goal (decided : Decided width) (room : width ≤ 2 ^ 37) [prime : Fact modulus.Prime]
    (takes : Takes modulus bytes) (fits : reduces width modulus = true) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed width modulus bytes) prover
      (scheme width modulus).relation (goal width modulus) :=
  have : NeZero modulus := ⟨prime.out.ne_zero⟩
  let _ := uniform modulus
  (publishes decided takes (slot_positive fits prime.out.one_lt) room).goal_sound rfl rfl
    (errorAt_sound width prime.out.pos) (sound decided room takes fits) prover

/-- **The goal of completeness is published of the instance and its generated prover.** -/
theorem complete_goal (decided : Decided width) (room : width ≤ 2 ^ 37)
    [prime : Fact modulus.Prime] (takes : Takes modulus bytes)
    (fits : reduces width modulus = true) :
    GoalPublished QuodLibrary.catalogue (deployed width modulus bytes) (proverCode width)
      (scheme width modulus).relation EqualRatioLine.complete :=
  have : NeZero modulus := ⟨prime.out.ne_zero⟩
  let _ := uniform modulus
  (publishes decided takes (slot_positive fits prime.out.one_lt) room).goal_complete rfl rfl
    errorAt_complete (complete decided room takes fits)

/-! ## At the integers modulo `2 ^ 255 - 19` -/

/-- What is decided at a slot of 64 bytes. -/
theorem decided_wide : Decided 64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The arithmetic unit takes the prime of 255 bits in 32 bytes. -/
theorem takes_p25519 : Takes Primes.p25519 32 := by decide +kernel

/-- The digest of the generated verifier at a slot of 64 bytes. -/
theorem verifier_number : (verifierCode 64).number =
    ⟨0x59469c317fc07b2c0fb5621f20bdf8d85ff1dc6802d71f842f08f916caa1f057, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the generated prover at a slot of 64 bytes. -/
theorem prover_number : (proverCode 64).number =
    ⟨0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the instance. -/
theorem digest_p25519 : (deployed 64 Primes.p25519 32).digest =
    0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

/-- **Soundness of equal ratio over the line, as it is published**, over the integers modulo
`2 ^ 255 - 19`: a player that hashes `q` lines makes the verifier accept a claim with no witness
with a chance of at most `(q + 1) * (1 + 1 / 16 ^ 64) / (2 ^ 255 - 19)`. -/
theorem sound_p25519 : Sound QuodLibrary.catalogue
    0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
    (carrier (ZMod (2 ^ 255 - 19))) claim element (Ratio (ZMod (2 ^ 255 - 19)))
    fun budget => (budget key% "line.queries" + 1) *
      ((16 ^ 64 + 1 : Nat) / (16 ^ 64 : Nat) * (1 / (2 ^ 255 - 19 : Nat))) :=
  ⟨deployed 64 Primes.p25519 32, digest_p25519,
    sound decided_wide (by decide) takes_p25519 (by decide +kernel)⟩

/-- **Completeness of equal ratio over the line, as it is published**, over the integers modulo
`2 ^ 255 - 19`: the verifier always accepts what the prover gives of a claim and its witness. -/
theorem complete_p25519 : Complete QuodLibrary.catalogue
    0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
    0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a
    (carrier (ZMod (2 ^ 255 - 19))) claim element (Ratio (ZMod (2 ^ 255 - 19))) fun _ => 0 :=
  ⟨deployed 64 Primes.p25519 32, proverCode 64, digest_p25519, prover_number,
    complete decided_wide (by decide) takes_p25519 (by decide +kernel)⟩

/-- **The instance is deployed as the text chooses**: its deployment is what the choices of the text
close to, at the units of the library and at blocks of one coin. -/
theorem closed_p25519 : Line.choices.close QuodLibrary.catalogue.records 1 =
    some (deployed 64 Primes.p25519 32).deployment :=
  closes decided_wide (by decide) takes_p25519

/-- `sound_p25519` is the goal of soundness that the text states. -/
theorem sound_p25519_goal : GoalPublished QuodLibrary.catalogue (deployed 64 Primes.p25519 32)
    (proverCode 64) Line.relation Line.goals[0] :=
  sound_goal decided_wide (by decide) takes_p25519 (by decide +kernel) (proverCode 64)

/-- `complete_p25519` is the goal of completeness that the text states. -/
theorem complete_p25519_goal : GoalPublished QuodLibrary.catalogue (deployed 64 Primes.p25519 32)
    (proverCode 64) Line.relation Line.goals[1] :=
  complete_goal decided_wide (by decide) takes_p25519 (by decide +kernel)

end

end QuodSchemes.EqualRatioLine.Published
