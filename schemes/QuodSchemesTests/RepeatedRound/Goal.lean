module

public import QuodSchemes.RepeatedRound.Published
public import QuodSchemesTests.RepeatedRound.Published
import Demonstrandum.Statement.Published.Laws
import DemonstrandumTests.Support.KernelRfl
import QuodSchemes.RepeatedRound.Completeness
import QuodSchemesTests.RepeatedRound.Player

/-!
# The goals of the repeated round that are published, and goals that are not

Of the scheme's two goals it is proved that they are published. What this says is read off a goal
here: at two rounds and challenges of a whole byte it is exactly the soundness, or the completeness,
of the instance with the bound that a user reads (`says_sound`, `says_complete`).

**What is refused.** Each control is one of the two goals with one thing changed:

- the error of soundness with the rounds left out. At one round and challenges below four a player
  that asks nothing wins with one chance in four (`quarter_le`), and that error is zero there
  (`forgetful_refused`);
- a relation that holds of every claim and every witness (`always_refused`);
- a prover that says nothing (`muted_refused`);
- the error one, a property with no published form, and a goal that names an algorithm.

**The primitive types.** Of the code of the relation that holds of everything a statement asks that
each primitive type which the claim or the witness names is to the model what the statement says,
and nothing else (`always_computes`). It is refused where this fails at the claim alone, and where
it fails at the witness alone.
-/

namespace QuodSchemesTests.RepeatedRound.Goal

open Demonstrandum Quod.Datum
open QuodSchemes.RepeatedRound
open QuodSchemes.RepeatedRound.Published (sound_goal complete_goal sound_bytes_goal
  complete_bytes_goal errorAt_sound)
open QuodSchemesTests.RepeatedRound.Published (onlyAt apart)

public section

/-! ## What is said of the two goals -/

/-- That the goal of soundness is published says that the instance is sound with the bound that a
user reads, whatever the prover is. -/
theorem says_sound (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed 2 255) prover (scheme 2 255).relation goal ↔
      (deployed 2 255).Sound QuodLibrary.catalogue plainCarriers .bool (.bounded 256)
        (fun claim _ => claim = true)
        fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  GoalPublished.sound_iff rfl rfl meant rfl (computes 2 255) (errorAt_sound 2 255)

/-- That the goal of completeness is published says that the instance is complete with the prover
and no error. -/
theorem says_complete (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed 2 255) prover (scheme 2 255).relation
        QuodSchemes.RepeatedRound.complete ↔
      (deployed 2 255).Complete QuodLibrary.catalogue prover plainCarriers .bool (.bounded 256)
        (fun claim _ => claim = true) fun _ => 0 :=
  GoalPublished.complete_iff rfl rfl meant rfl (computes 2 255)
    (QuodSchemes.RepeatedRound.Completeness.errorAt_complete 2 255)

-- So whoever has a goal that is published has the theorem at the digest of the instance.
example : Sound QuodLibrary.catalogue (deployed 2 255).digest plainCarriers .bool (.bounded 256)
    (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  ⟨_, rfl, (says_sound _).mp sound_bytes_goal⟩
example : Complete QuodLibrary.catalogue (deployed 2 255).digest proverCode.number plainCarriers
    .bool (.bounded 256) (fun claim _ => claim = true) fun _ => 0 :=
  ⟨_, _, rfl, rfl, (says_complete _).mp complete_bytes_goal⟩

-- The scheme's goals are these two, and at other naturals they are published too.
example : (scheme 2 255).goals = [goal, QuodSchemes.RepeatedRound.complete] := rfl
example : GoalPublished QuodLibrary.catalogue (deployed 1 3) proverCode (scheme 1 3).relation
    goal := sound_goal 1 (top := 3) (by decide) (by decide) proverCode
example : GoalPublished QuodLibrary.catalogue (deployed 1 3) proverCode (scheme 1 3).relation
    QuodSchemes.RepeatedRound.complete := complete_goal 1 (top := 3) (by decide)

/-! ## An error that is too small -/

/-- **Every bound of soundness at one round and challenges below four is at least one chance in
four where nothing is asked**: that of a player that guesses the one challenge. -/
theorem quarter_le {bound : Budget → ENNReal}
    (holds : (deployed 1 3).Sound QuodLibrary.catalogue plainCarriers .bool
      (.bounded (Protocol.challengeSize 3)) (fun claim _ => claim = true) bound) :
    1 / 4 ≤ bound fun _ => 0 := by
  obtain ⟨-, code, computed, bounded⟩ := holds.at_meant meant
  rw [computed.sound_eq (computes 1 3), model_eq] at bounded
  exact Player.fixed_advantage.symm.trans_le
    (bounded (fun _ => 0) Player.fixed (Player.fixed_free 1 _ _ _))

/-- The goal of soundness with an error that forgets the rounds: `queries * (17 / 16) / size`. -/
def forgetful : Goal Resolved :=
  { goal with
    error := .mul (.count queries)
      (.mul (.ratio (.literal 17) (.literal 16))
        (.ratio (.literal 1) (.add (.parameter 1) (.literal 1)))) }

/-- **A goal with an error that is too small is not published**, where the scheme's own is. -/
theorem forgetful_refused (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue (deployed 1 3)
    prover (scheme 1 3).relation forgetful := by
  intro published
  have valued (budget : Budget) : errorAt [1, 3] budget [] forgetful.error =
      some ((budget queries : ENNReal) * (17 / 16 * (1 / 4))) := by
    simp [forgetful, errorAt, ratioTerms, NatExpr.eval?]
  have holds := (GoalPublished.sound_iff rfl rfl meant rfl (computes 1 3) valued).mp published
  simpa using quarter_le holds

/-! ## Another relation, another prover, another goal -/

/-- A relation that holds of every claim and every witness. -/
def always : Resolved :=
  .mk { Valid.code with body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

/-- **What a statement asks of the primitive types is that they are to the model, on the claim and
on the witness, what it says that they are, and no more**: at any types of the two that code
computes this relation, which looks at neither, exactly where this holds. -/
theorem always_computes {types : Carriers} {claim witness : GroundTy} :
    Computes deployedAssembly.model.interpretation always [2, 255] (types := types)
        (claim := claim) (witness := witness) (fun _ _ => True) ↔
      AgreeOn types plainCarriers claim ∧ AgreeOn types plainCarriers witness :=
  ⟨fun computes => ⟨computes.1, computes.2.1⟩, fun ⟨stating, knowing⟩ => ⟨stating, knowing,
    fun stated known => iff_of_true (show meaning deployedAssembly.model.interpretation always
      [2, 255] [encode plainCarriers claim (cast stating.el_eq stated),
        encode plainCarriers witness (cast knowing.el_eq known)] = pure (.bool true)
      by kernel_rfl) trivial⟩⟩

-- Where the claim names one primitive type and the witness names another, the relation is computed
-- at the reading that differs from the model's at a third. It is not at the one that differs at the
-- key of the claim alone, nor at the one that differs at the key of the witness alone.
example : [key% "neither", key% "stated", key% "known"].map (fun key =>
    ((onlyAt key) key% "stated", (onlyAt key) key% "known")) =
      [(Unit, Unit), (Bool, Unit), (Unit, Bool)] := rfl
example : Computes deployedAssembly.model.interpretation always [2, 255]
    (types := onlyAt key% "neither") (claim := .primitive key% "stated")
    (witness := .primitive key% "known") fun _ _ => True := always_computes.mpr ⟨rfl, rfl⟩
example : ¬ Computes deployedAssembly.model.interpretation always [2, 255]
    (types := onlyAt key% "stated") (claim := .primitive key% "stated")
    (witness := .primitive key% "known") fun _ _ => True :=
  fun computes => apart (always_computes.mp computes).1
example : ¬ Computes deployedAssembly.model.interpretation always [2, 255]
    (types := onlyAt key% "known") (claim := .primitive key% "stated")
    (witness := .primitive key% "known") fun _ _ => True :=
  fun computes => apart (always_computes.mp computes).2

-- What it computes at such a reading it computes, of the same values, at the model's.
example : ∃ (stating : AgreeOn (onlyAt key% "neither") plainCarriers (.primitive key% "stated"))
    (knowing : AgreeOn (onlyAt key% "neither") plainCarriers (.primitive key% "known")),
    ∀ stated known, inRelation deployedAssembly.model.interpretation always [2, 255]
      (.primitive key% "stated") (.primitive key% "known") stated known ↔
        (fun _ _ => True : Relates (onlyAt key% "neither") _ _) (cast stating.el_eq.symm stated)
          (cast knowing.el_eq.symm known) :=
  let ⟨_, stating, knowing, same, both⟩ := Computes.iff_everywhere.mp
    (always_computes (types := onlyAt key% "neither") (claim := .primitive key% "stated")
      (witness := .primitive key% "known") |>.mpr ⟨rfl, rfl⟩)
  by subst same; exact ⟨stating, knowing, both⟩

/-- **With a relation that every claim has a witness in, the goal of soundness is not
published.** -/
theorem always_refused (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue (deployed 2 255)
    prover always goal := by
  intro published
  have computes := always_computes (types := plainCarriers) (claim := .bool)
    (witness := .bounded 256) |>.mpr ⟨trivial, trivial⟩
  have holds := (GoalPublished.sound_iff rfl rfl meant rfl computes
    (errorAt_sound 2 255)).mp published
  exact holds.unrelated.elim fun _ none => none (0 : Fin 256) trivial

/-- **With a prover that says nothing, the goal of completeness is not published.** -/
theorem muted_refused : ¬ GoalPublished QuodLibrary.catalogue (deployed 2 255) Published.muted
    (scheme 2 255).relation QuodSchemes.RepeatedRound.complete :=
  fun published => Published.muted_refuted _ _ _ ((says_complete _).mp published)

-- An error of one, which says nothing.
example (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue (deployed 2 255) prover
    (scheme 2 255).relation { goal with error := .ratio (.literal 1) (.literal 1) } :=
  fun published => lt_irrefl _ ((GoalPublished.sound_iff rfl rfl meant rfl (computes 2 255)
    (bound := fun _ => 1) fun _ => by simp [errorAt, ratioTerms, NatExpr.eval?]).mp published).below

-- A property with no published form, and an algorithm that a goal names.
example (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue (deployed 2 255) prover
    (scheme 2 255).relation { goal with property := key% "knowledge" } := by
  rintro ⟨-, _, _, _, _, _, _, _, -, -, -, -, ⟨named, -⟩ | ⟨named, -⟩⟩ <;>
    exact absurd named (by decide)
example (prover : Resolved) (named : Constructed Resolved) : ¬ GoalPublished QuodLibrary.catalogue
    (deployed 2 255) prover (scheme 2 255).relation { goal with construction := some named } :=
  fun published => nomatch published.1

end

end QuodSchemesTests.RepeatedRound.Goal
