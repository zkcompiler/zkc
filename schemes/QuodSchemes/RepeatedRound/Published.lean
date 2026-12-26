module

public import Demonstrandum.Publication.Goal
public import Demonstrandum.Statement.Published
public import QuodLibrary.Catalogue
public import QuodSchemes.RepeatedRound.Instance
import QuodSchemes.RepeatedRound.Completeness
import QuodSchemes.RepeatedRound.Soundness

/-!
# What is published of the repeated round

`sound_bytes` and `complete_bytes` are what a user of the verifier at two rounds and challenges of a
whole byte reads. Each names the instance by its digest, and says the types of a claim and of a
witness, the relation and the bound; `Demonstrandum.Statement.Published` says what they mean.

A claim is a Boolean, and a witness is a natural below 256, the value that the prover says at each
round. The two are related where the claim is true, whatever the witness is. So soundness bounds the
chance that the verifier accepts the false claim: each line that the player hashes, and each of the
two rounds, is one guess of a challenge, at one in 256 times the bias of a slot. The bound is below
one for a player of at most 238 lines, and says nothing of one that hashes more. Completeness says
that the proof of the true claim is accepted at every witness, with no error.

Both hold of the instance at every count of rounds and every top value of a challenge that a slot
of one byte reduces to, soundness where the rounds alone leave the bound below one (`sound`,
`complete`). They follow there from the scheme's goals (`Soundness.sound_holds`,
`Completeness.complete_holds`).

`sound_goal`, `complete_goal` and, at that instance, `sound_bytes_goal` and `complete_bytes_goal`
say of the scheme's two goals as they are written that they are published: the relation is the one
that the scheme's code computes, and the bound is the value of the goal's error.
-/

namespace QuodSchemes.RepeatedRound.Published

open Demonstrandum Quod.Datum
open QuodSchemes.RepeatedRound.Protocol (challengeSize challengeSize_eq)

public section

/-! ## At every count of rounds and every top value -/

/-- The bound of soundness for a player that asks nothing: below one where seventeen times the
rounds are fewer than sixteen times the challenges. -/
theorem rounds_below {count size : Nat} (few : 17 * count < 16 * size) :
    (((0 : Nat) : ENNReal) + count) * (17 / 16 * (1 / (size : ENNReal))) < 1 := by
  have positive : 0 < size := by omega
  have finite : (((0 : Nat) : ENNReal) + count) * (17 / 16 * (1 / (size : ENNReal))) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp))
      (ENNReal.div_ne_top (by simp) (by simpa using positive.ne')))
  refine (ENNReal.toReal_lt_toReal finite ENNReal.one_ne_top).mp ?_
  have real : (17 * count : ℝ) < 16 * size := by exact_mod_cast few
  have here : (0 : ℝ) < size := by exact_mod_cast positive
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, CharP.cast_eq_zero,
    zero_add, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  rw [show (count : ℝ) * (17 / 16 * (1 / size)) = 17 * count / (16 * size) by ring,
    div_lt_one (by positivity)]
  exact real

/-- What the instance and the scheme at its assembly have in common, at every count and top value:
those too at which no goal is stated. -/
theorem publishes (count top : Nat) : Publishes assembly (scheme count top) QuodLibrary.catalogue
    (deployed count top) (types := plainCarriers) (claim := .bool)
    (witness := .bounded (challengeSize top)) (fun claim _ => claim = true) where
  formed := formed count top
  meant := ⟨deployedAssembly, meant, model_eq⟩
  verifier := (programs count top read).verifier
  alone := (by decide +kernel : verifierCode.alone = true)
  rightly := (by decide +kernel : Execution.readsRightly verifierCode = true)
  naturals := rfl
  computes := computes count top

/-- The error of the goal of soundness at a budget. -/
theorem errorAt_sound (count top : Nat) (budget : Budget) :
    errorAt [count, top] budget [] goal.error =
      some ((budget key% "line.queries" + count) *
        (17 / 16 * (1 / (challengeSize top : Nat))) : ENNReal) :=
  (Soundness.errorAt_goal count top budget).trans (by rw [div_one]; rfl)

/-- **Soundness of the instance** at a count of rounds and a top value of a challenge: a guess of a
challenge at each line hashed and at each round, one in the number of challenges times the bias of
a slot. -/
theorem sound (count : Nat) {top : Nat} (fits : reduces 1 (top + 1) = true)
    (few : 17 * count < 16 * (top + 1)) :
    (deployed count top).Sound QuodLibrary.catalogue plainCarriers .bool (.bounded (top + 1))
      (fun claim _ => claim = true)
      fun budget =>
        (budget key% "line.queries" + count) * (17 / 16 * (1 / (top + 1 : Nat))) := by
  rw [← challengeSize_eq top] at fits few ⊢
  exact (publishes count top).sound (Soundness.sound_holds count fits) rfl
    (errorAt_sound count top) ⟨false, fun _ => Bool.false_ne_true⟩ (rounds_below few)

/-- **Completeness of the instance and its generated prover** at a count of rounds and a top value
of a challenge, with no error. -/
theorem complete (count : Nat) {top : Nat} (fits : reduces 1 (top + 1) = true) :
    (deployed count top).Complete QuodLibrary.catalogue proverCode plainCarriers .bool
      (.bounded (top + 1)) (fun claim _ => claim = true) fun _ => 0 := by
  have some : 0 < challengeSize top := by rw [challengeSize_eq]; exact top.succ_pos
  rw [← challengeSize_eq top] at fits ⊢
  exact (publishes count top).complete (Completeness.complete_holds count fits) rfl
    (programs count top read) (by decide +kernel) (Completeness.errorAt_complete count top)
    ⟨true, (⟨0, some⟩ : Fin (challengeSize top)), rfl⟩ zero_lt_one

/-- **The goal of soundness is published of the instance**, whatever the prover is. -/
theorem sound_goal (count : Nat) {top : Nat} (fits : reduces 1 (top + 1) = true)
    (few : 17 * count < 16 * (top + 1)) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed count top) prover (scheme count top).relation
      goal := by
  have holds := sound count fits few
  rw [← challengeSize_eq top] at holds
  exact (publishes count top).goal_sound rfl rfl (errorAt_sound count top) holds prover

/-- **The goal of completeness is published of the instance and its generated prover.** -/
theorem complete_goal (count : Nat) {top : Nat} (fits : reduces 1 (top + 1) = true) :
    GoalPublished QuodLibrary.catalogue (deployed count top) proverCode (scheme count top).relation
      RepeatedRound.complete := by
  have holds := complete count fits
  rw [← challengeSize_eq top] at holds
  exact (publishes count top).goal_complete rfl rfl (Completeness.errorAt_complete count top) holds

/-! ## At two rounds and challenges of a whole byte -/

/-- The digest of the generated verifier. -/
theorem verifier_number : verifierCode.number =
    ⟨0xacf5f9c375057e1cbfd7ea7a9c1b160ff4fd2d1d4a062e3e6fbaaf26eb3b2e99, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the generated prover. -/
theorem prover_number : proverCode.number =
    ⟨0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the instance at two rounds and challenges of a whole byte. -/
theorem digest_bytes : (deployed 2 255).digest =
    0x3e3a2dca45b644a4705173160edc7d09344cb4a2a861242198c5b66ae1d0b878 := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

/-- **Soundness of the repeated round, as it is published**, at two rounds and challenges of a whole
byte: a player that hashes `q` lines makes the verifier accept the false claim with a chance of at
most `(q + 2) * (17 / 16) / 256`. -/
theorem sound_bytes : Sound QuodLibrary.catalogue
    0x3e3a2dca45b644a4705173160edc7d09344cb4a2a861242198c5b66ae1d0b878
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  ⟨deployed 2 255, digest_bytes, sound 2 (top := 255) (by decide) (by decide)⟩

/-- **Completeness of the repeated round, as it is published**, at two rounds and challenges of a
whole byte: the verifier always accepts what the prover gives of the true claim. -/
theorem complete_bytes : Complete QuodLibrary.catalogue
    0x3e3a2dca45b644a4705173160edc7d09344cb4a2a861242198c5b66ae1d0b878
    0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true) fun _ => 0 :=
  ⟨deployed 2 255, proverCode, digest_bytes, prover_number, complete 2 (top := 255) (by decide)⟩

/-- `sound_bytes` is the scheme's goal of soundness. -/
theorem sound_bytes_goal : GoalPublished QuodLibrary.catalogue (deployed 2 255) proverCode
    (scheme 2 255).relation goal :=
  sound_goal 2 (top := 255) (by decide) (by decide) proverCode

/-- `complete_bytes` is the scheme's goal of completeness. -/
theorem complete_bytes_goal : GoalPublished QuodLibrary.catalogue (deployed 2 255) proverCode
    (scheme 2 255).relation RepeatedRound.complete :=
  complete_goal 2 (top := 255) (by decide)

end

end QuodSchemes.RepeatedRound.Published
