module

public import Demonstrandum.Publication
import Demonstrandum.Statement.Published.Laws

/-!
# A goal that is published

`Publishes` joins an instance to a scheme and speaks of no goal: a theorem takes the bound beside
it. `GoalPublished` joins an instance to a goal as a scheme holds it, which is data: an instance, a
prover, the code of a relation, and the goal with the expression of its error. So whoever holds
these, from a text or from elsewhere, and finds them equal to those of a proof, has the theorem for
what they hold.

A reading of these is the assembly that the catalogue gives the instance, the relation that the code
computes on the types that it takes, and the value of the goal's error. At any reading the statement
is exactly the soundness, or the completeness, of the instance for that relation and with that bound
(`GoalPublished.sound_iff`, `GoalPublished.complete_iff`). So nothing inside it is chosen.

The statement is of the instance and the prover in hand, as `Instance.Sound` and
`Instance.Complete` are. The statements at the digests (`Demonstrandum.Sound`,
`Demonstrandum.Complete`) follow from it by definition.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {v : Vocabulary} {a : Assembly v} {deployment : Deployment} {scheme : CheckedScheme}

/-- **A goal is published of an instance**, with a prover and the code of a relation: the instance
has the property that the goal names, completeness with this prover, for the relation that the code
computes on the types that it takes, at a bound that is the value of the goal's error at every
budget. The goal names no algorithm, and its error no advantage of a solver. -/
@[expose] def GoalPublished (catalogue : Catalogue) (deployed : Instance)
    (prover relation : Resolved) (goal : Goal Resolved) : Prop :=
  goal.construction = none ∧
  ∃ (v : Vocabulary) (a : Assembly v) (types : Carriers) (claim witness : GroundTy)
    (related : Relates types claim witness) (bound : Budget → ENNReal),
    catalogue.assembly deployed.deployment.choices deployed.deployment.capacity = some ⟨v, a⟩ ∧
    parametersAt relation deployed.naturals = [claim, witness] ∧
    Computes a.model.interpretation relation deployed.naturals related ∧
    (∀ budget, errorAt deployed.naturals budget [] goal.error = some (bound budget)) ∧
    (goal.property = Property.soundness ∧
        deployed.Sound catalogue types claim witness related bound ∨
      goal.property = Property.completeness ∧
        deployed.Complete catalogue prover types claim witness related bound)

namespace GoalPublished

variable {catalogue : Catalogue} {deployed : Instance} {prover relation : Resolved}
  {goal : Goal Resolved} {types : Carriers} {claim witness : GroundTy}
  {related : Relates types claim witness} {bound : Budget → ENNReal}

/-- That a goal is published says the property that the goal names, at any reading of it. -/
theorem iff (plain : goal.construction = none)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) (takes : parametersAt relation deployed.naturals = [claim, witness])
    (computes : Computes a.model.interpretation relation deployed.naturals related)
    (valued : ∀ budget, errorAt deployed.naturals budget [] goal.error = some (bound budget)) :
    GoalPublished catalogue deployed prover relation goal ↔
      goal.property = Property.soundness ∧
          deployed.Sound catalogue types claim witness related bound ∨
        goal.property = Property.completeness ∧
          deployed.Complete catalogue prover types claim witness related bound := by
  refine ⟨?_, fun holds => ⟨plain, v, a, types, claim, witness, related, bound, meant, takes,
    computes, valued, holds⟩⟩
  rintro ⟨-, v', a', types', claim', witness', related', bound', meant', takes', computes',
    valued', holds⟩
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (meant.symm.trans meant'))
  obtain rfl := eq_of_heq same
  obtain ⟨rfl, rest⟩ := List.cons.inj (takes.symm.trans takes')
  obtain ⟨rfl, -⟩ := List.cons.inj rest
  obtain rfl : bound = bound' := funext fun budget =>
    Option.some.inj ((valued budget).symm.trans (valued' budget))
  exact holds.imp (.imp_right (·.of_computes meant computes' computes))
    (.imp_right (·.of_computes meant computes' computes))

/-- **That a goal of soundness is published says that the instance is sound**, at any reading of the
goal and whatever the prover is. -/
theorem sound_iff (named : goal.property = Property.soundness) (plain : goal.construction = none)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) (takes : parametersAt relation deployed.naturals = [claim, witness])
    (computes : Computes a.model.interpretation relation deployed.naturals related)
    (valued : ∀ budget, errorAt deployed.naturals budget [] goal.error = some (bound budget)) :
    GoalPublished catalogue deployed prover relation goal ↔
      deployed.Sound catalogue types claim witness related bound := by
  have other : Property.soundness ≠ Property.completeness := by decide
  simp only [iff plain meant takes computes valued, named, true_and, other, false_and, or_false]

/-- **That a goal of completeness is published says that the instance and the prover are complete**,
at any reading of the goal. -/
theorem complete_iff (named : goal.property = Property.completeness)
    (plain : goal.construction = none)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) (takes : parametersAt relation deployed.naturals = [claim, witness])
    (computes : Computes a.model.interpretation relation deployed.naturals related)
    (valued : ∀ budget, errorAt deployed.naturals budget [] goal.error = some (bound budget)) :
    GoalPublished catalogue deployed prover relation goal ↔
      deployed.Complete catalogue prover types claim witness related bound := by
  have other : Property.completeness ≠ Property.soundness := by decide
  simp only [iff plain meant takes computes valued, named, true_and, other, false_and, false_or]

end GoalPublished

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
