module

public import Demonstrandum.Publication
public import Demonstrandum.Statement.Published.Goal

/-!
# Carrying a published scheme to a published goal

`Publishes` joins an instance to a scheme and speaks of no goal; `GoalPublished`
(`Demonstrandum.Statement.Published.Goal`) states that an instance has the property of a goal as
data. This module proves that `Publishes` together with soundness or completeness of the instance
gives `GoalPublished`.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {v : Vocabulary} {a : Assembly v} {deployment : Deployment} {scheme : CheckedScheme}

namespace Publishes

variable {catalogue : Catalogue} {deployed : Instance} {types : Carriers}
  {claim witness : GroundTy} {relation : Relates types claim witness} {goal : Goal Resolved}
  {bound : Budget → ENNReal}

/-- **A goal of soundness is published of the instance** where the instance is sound for the
scheme's relation at the value of the goal's error, whatever the prover is. -/
theorem goal_sound (tied : Publishes a deployment scheme catalogue deployed relation)
    (named : goal.property = Property.soundness) (plain : goal.construction = none)
    (valued : ∀ budget, errorAt scheme.naturals budget [] goal.error = some (bound budget))
    (holds : deployed.Sound catalogue types claim witness relation bound) (prover : Resolved) :
    GoalPublished catalogue deployed prover scheme.relation goal := by
  obtain ⟨b, meant, same⟩ := tied.meant
  refine (GoalPublished.sound_iff named plain meant ?_ ?_ ?_).mpr holds <;> rw [tied.naturals]
  · exact tied.verifier.types.2.2.2
  · rw [same]
    exact tied.computes
  · exact valued

/-- **A goal of completeness is published of the instance and a prover** where the instance is
complete with it for the scheme's relation at the value of the goal's error. -/
theorem goal_complete (tied : Publishes a deployment scheme catalogue deployed relation)
    (named : goal.property = Property.completeness) (plain : goal.construction = none)
    (valued : ∀ budget, errorAt scheme.naturals budget [] goal.error = some (bound budget))
    {prover : Resolved}
    (holds : deployed.Complete catalogue prover types claim witness relation bound) :
    GoalPublished catalogue deployed prover scheme.relation goal := by
  obtain ⟨b, meant, same⟩ := tied.meant
  refine (GoalPublished.complete_iff named plain meant ?_ ?_ ?_).mpr holds <;> rw [tied.naturals]
  · exact tied.verifier.types.2.2.2
  · rw [same]
    exact tied.computes
  · exact valued

end Publishes

end

end Demonstrandum
