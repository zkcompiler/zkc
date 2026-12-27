module

public import QuodSchemes.EqualRatioLine.Published
public import QuodSchemesTests.EqualRatioLine.Published
import Demonstrandum.Statement.Published.Laws
import DemonstrandumTests.Support.KernelRfl

/-!
# The goals of the text of the equal ratio over the line that are published, and goals that are not

It is proved that the two goals of the text are published. What this says is read off them here: it
is exactly the soundness, or the completeness, of the instance with the bound that a user reads
(`says_sound`, `says_complete`).

**The instance of the text.** A goal has no number of the deployment but those that its bound
holds. So the two goals are published of the instance whose elements have 33 bytes as well, and the
goal of completeness of an instance over another field. The text chooses the deployment of the one
that the library publishes, and neither of these.

**What is refused.** The goal of soundness with a relation that every claim has a witness in
(`always_refused`), and with the error one (`one_refused`).
-/

namespace QuodSchemesTests.EqualRatioLine.Goal

open Demonstrandum Quod.Datum QuodSchemes.EqualRatioLine
open QuodSchemes.EqualRatioLine.Published
open QuodLibrary.Arithmetic (Primes.p25519 Takes carrier)
open QuodLibraryTests.Primes (small smallField)
open QuodSchemesTests.EqualRatioLine.Published (four one)
open QuodLibrary.Arithmetic (Presented ranks)

public section

/-! ## What is said of the two goals -/

/-- That the goal of soundness is published says that the instance is sound with the bound that a
user reads, whatever the prover is. -/
theorem says_sound (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed 64 Primes.p25519 32) prover Line.relation
        Line.goals[0] ↔
      (deployed 64 Primes.p25519 32).Sound QuodLibrary.catalogue
        (carrier (ZMod Primes.p25519)) four one (Ratio (ZMod Primes.p25519))
        fun budget => (budget queries + 1) * (slotRatio 64 * (1 / (Primes.p25519 : ENNReal))) :=
  letI : NeZero Primes.p25519 := ⟨by decide +kernel⟩
  letI := uniform Primes.p25519
  GoalPublished.sound_iff rfl rfl (meant takes_p25519 decided_wide (by decide)) rfl
    (by
      rw [model_eq takes_p25519 decided_wide]
      exact computes takes_p25519 decided_wide)
    (errorAt_sound 64 (by decide +kernel))

/-- That the goal of completeness is published says that the instance is complete with the prover
and no error. -/
theorem says_complete (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed 64 Primes.p25519 32) prover Line.relation
        Line.goals[1] ↔
      (deployed 64 Primes.p25519 32).Complete QuodLibrary.catalogue prover
        (carrier (ZMod Primes.p25519)) four one (Ratio (ZMod Primes.p25519)) fun _ => 0 :=
  letI : NeZero Primes.p25519 := ⟨by decide +kernel⟩
  letI := uniform Primes.p25519
  GoalPublished.complete_iff rfl rfl (meant takes_p25519 decided_wide (by decide)) rfl
    (by
      rw [model_eq takes_p25519 decided_wide]
      exact computes takes_p25519 decided_wide)
    errorAt_complete

-- So the two theorems at the digest follow from the goals of the text.
example : Sound QuodLibrary.catalogue
    0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
    (carrier (ZMod (2 ^ 255 - 19))) four one (Ratio (ZMod (2 ^ 255 - 19)))
    fun budget => (budget key% "line.queries" + 1) *
      ((16 ^ 64 + 1 : Nat) / (16 ^ 64 : Nat) * (1 / (2 ^ 255 - 19 : Nat))) :=
  ⟨_, digest_p25519, (says_sound _).mp sound_p25519_goal⟩
example : Complete QuodLibrary.catalogue
    0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
    0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a
    (carrier (ZMod (2 ^ 255 - 19))) four one (Ratio (ZMod (2 ^ 255 - 19))) fun _ => 0 :=
  ⟨_, _, digest_p25519, prover_number, (says_complete _).mp complete_p25519_goal⟩

/-! ## The instance of the text -/

/-- The arithmetic unit takes the prime of 255 bits in 33 bytes too. -/
theorem takes_wider : Takes Primes.p25519 33 := by decide +kernel

-- Both goals of the text are published of the instance whose elements have 33 bytes, and that of
-- completeness of one over the integers modulo `2 ^ 31 - 1`.
example : GoalPublished QuodLibrary.catalogue (deployed 64 Primes.p25519 33) (proverCode 64)
    Line.relation Line.goals[0] :=
  sound_goal decided_wide (by decide) takes_wider (by decide +kernel) (proverCode 64)
example : GoalPublished QuodLibrary.catalogue (deployed 64 Primes.p25519 33) (proverCode 64)
    Line.relation Line.goals[1] :=
  complete_goal decided_wide (by decide) takes_wider (by decide +kernel)
example : GoalPublished QuodLibrary.catalogue (deployed 8 small 4) (proverCode 8)
    Line.relation Line.goals[1] :=
  complete_goal narrow (by decide) Published.takes (by decide +kernel)

-- The text chooses the deployment of the published instance, and neither of the others.
example : ∃ (published : Quod.Datum.Instance) (prover : Resolved),
    Line.choices.close QuodLibrary.catalogue.records 1 = some published.deployment ∧
      GoalPublished QuodLibrary.catalogue published prover Line.relation Line.goals[0] ∧
        GoalPublished QuodLibrary.catalogue published prover Line.relation Line.goals[1] :=
  ⟨_, _, closed_p25519, sound_p25519_goal, complete_p25519_goal⟩
example : (deployed 64 Primes.p25519 33).deployment.choices ≠ Line.choices := by decide +kernel
example : (deployed 8 small 4).deployment.choices ≠ Line.choices := by decide +kernel

/-- **The scheme at the numbers of the text** has the goals of the text, and they are stated at the
deployment that the library's catalogue makes of the choices of the text, at every presentation of a
field. -/
example (F : Type) [Field F] (presented : Presented F) :
    QuodLibrary.catalogue.deployment QuodLibrary.provers Line.choices 1
        (ranks F presented).sizes = overLine 64 F presented ∧
      (scheme 64 Primes.p25519).goals = Line.goals := by
  rw [said.1, said.2]
  exact ⟨overLine_chosen (by decide) takes_p25519 F presented, rfl⟩

-- At another slot the deployment makes another verifier of the scheme.
example : ((scheme 64 Primes.p25519).verifier (vocabulary 64)
    (overLine 65 (ZMod small) smallField)).any (decide <| · ≠ verifierCode 64) = true := by
  decide +kernel

/-! ## Goals that are not published -/

/-- A relation that holds of every claim and every witness. -/
def always : Resolved :=
  .mk { SameRatio.code with body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

/-- It computes that relation. -/
theorem always_computes :
    Computes (deployedAssembly takes_p25519 decided_wide).model.interpretation always []
      (types := carrier (ZMod Primes.p25519)) (claim := four) (witness := one)
      fun _ _ => True :=
  (Computes.iff_of_same rfl).mpr fun stated known => iff_of_true (show meaning
    (deployedAssembly takes_p25519 decided_wide).model.interpretation always []
      [encode _ four stated, encode _ one known] = pure (.bool true) by kernel_rfl) trivial

/-- **With a relation that every claim has a witness in, the goal of soundness is not
published.** -/
theorem always_refused (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue
    (deployed 64 Primes.p25519 32) prover always Line.goals[0] := by
  intro published
  have holds := (GoalPublished.sound_iff rfl rfl (meant takes_p25519 decided_wide (by decide)) rfl
    always_computes (errorAt_sound 64 (size := Primes.p25519) (by decide +kernel))).mp published
  exact holds.unrelated.elim fun _ none => none (0 : ZMod Primes.p25519) trivial

/-- **With the error one, the goal of soundness is not published**: the error is to be below one
where nothing is asked. -/
theorem one_refused (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue
    (deployed 64 Primes.p25519 32) prover Line.relation
      { Line.goals[0] with error := .ratio (.literal 1) (.literal 1) } := by
  have : NeZero Primes.p25519 := ⟨by decide +kernel⟩
  let := uniform Primes.p25519
  intro published
  have holds := (GoalPublished.sound_iff (bound := fun _ => 1) rfl rfl
    (meant takes_p25519 decided_wide (by decide)) rfl
    (by
      rw [model_eq takes_p25519 decided_wide]
      exact computes takes_p25519 decided_wide)
    fun _ => by simp [errorAt, ratioTerms, NatExpr.eval?]).mp published
  exact lt_irrefl _ holds.below

end

end QuodSchemesTests.EqualRatioLine.Goal
