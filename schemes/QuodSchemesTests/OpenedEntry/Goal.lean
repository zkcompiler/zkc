module

public import QuodSchemesTests.OpenedEntry.Refused
import Demonstrandum.Statement.Published.Laws
import DemonstrandumTests.Support.KernelRfl
import QuodSchemes.OpenedEntry.Prover

/-!
# Goals of the opened entry that are not published

Of the two goals of the text it is proved that they are published, and what this says is read off
them (`QuodSchemesTests.OpenedEntry.Published`). Each control here is one of the two goals with one
thing changed:

- a relation that holds of every claim and every witness (`always_refused`);
- a prover that says nothing (`muted_refused`);
- the error one, a property with no published form, and a goal that names an algorithm.

**The primitive types.** Of the code of the relation that holds of everything a statement asks that
each primitive type which the claim or the witness names is to the model what the statement says,
and nothing else (`always_computes`). It is refused where this fails at the claim alone, and where
it fails at the witness alone.
-/

namespace QuodSchemesTests.OpenedEntry.Goal

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry
open QuodSchemes.OpenedEntry.Published (errorAt_sound)
open QuodSchemesTests.OpenedEntry.Published (vectorOf means carrier says_complete)
open QuodSchemesTests.OpenedEntry.Refused (onlyAt apart muted muted_refuted)

public section

/-- A relation that holds of every claim and every witness. -/
def always : Resolved :=
  .mk { Zero.code with body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

/-- **What a statement asks of the primitive types is that they are to the model, on the claim and
on the witness, what it says that they are, and no more**: at any types of the two that code
computes this relation, which looks at neither, exactly where this holds. -/
theorem always_computes {types : Carriers} {claim witness : GroundTy} :
    Computes assembly.model.interpretation always [] (types := types)
        (claim := claim) (witness := witness) (fun _ _ => True) ↔
      AgreeOn types carrier claim ∧ AgreeOn types carrier witness :=
  ⟨fun computes => ⟨computes.1, computes.2.1⟩, fun ⟨stating, knowing⟩ => ⟨stating, knowing,
    fun stated known => iff_of_true (show meaning assembly.model.interpretation always
      [] [encode carrier claim (cast stating.el_eq stated),
        encode carrier witness (cast knowing.el_eq known)] = pure (.bool true)
      by kernel_rfl) trivial⟩⟩

-- Where the claim names one primitive type and the witness names another, the relation is computed
-- at the reading that differs from the model's at a third. It is not at the one that differs at the
-- key of the claim alone, nor at the one that differs at the key of the witness alone.
example : [key% "neither", key% "stated", key% "known"].map (fun key =>
    ((onlyAt key) key% "stated", (onlyAt key) key% "known")) =
      [(Unit, Unit), (Bool, Unit), (Unit, Bool)] := rfl
example : Computes assembly.model.interpretation always []
    (types := onlyAt key% "neither") (claim := .primitive key% "stated")
    (witness := .primitive key% "known") fun _ _ => True := always_computes.mpr ⟨rfl, rfl⟩
example : ¬ Computes assembly.model.interpretation always []
    (types := onlyAt key% "stated") (claim := .primitive key% "stated")
    (witness := .primitive key% "known") fun _ _ => True :=
  fun computes => apart (always_computes.mp computes).1
example : ¬ Computes assembly.model.interpretation always []
    (types := onlyAt key% "known") (claim := .primitive key% "stated")
    (witness := .primitive key% "known") fun _ _ => True :=
  fun computes => apart (always_computes.mp computes).2

-- What it computes at such a reading it computes, of the same values, at the model's.
example : ∃ (stating : AgreeOn (onlyAt key% "neither") carrier (.primitive key% "stated"))
    (knowing : AgreeOn (onlyAt key% "neither") carrier (.primitive key% "known")),
    ∀ stated known, inRelation assembly.model.interpretation always []
      (.primitive key% "stated") (.primitive key% "known") stated known ↔
        (fun _ _ => True : Relates (onlyAt key% "neither") _ _) (cast stating.el_eq.symm stated)
          (cast knowing.el_eq.symm known) :=
  let ⟨_, stating, knowing, same, both⟩ := Computes.iff_everywhere.mp
    (always_computes (types := onlyAt key% "neither") (claim := .primitive key% "stated")
      (witness := .primitive key% "known") |>.mpr ⟨rfl, rfl⟩)
  by subst same; exact ⟨stating, knowing, both⟩

/-- **With a relation that every claim has a witness in, the goal of soundness is not
published.** -/
theorem always_refused (prover : Resolved) :
    ¬ GoalPublished QuodLibrary.catalogue deployed prover always Entry.goals[0] := by
  intro published
  have computes := always_computes (types := plainCarriers) (claim := .bool)
    (witness := vectorOf) |>.mpr ⟨trivial, fun _ => trivial⟩
  have holds := (GoalPublished.sound_iff rfl rfl means rfl computes errorAt_sound).mp published
  exact holds.unrelated.elim fun _ none => none (fun _ => (0 : Nat)) trivial

/-- **With a prover that says nothing, the goal of completeness is not published.** -/
theorem muted_refused :
    ¬ GoalPublished QuodLibrary.catalogue deployed muted Entry.relation Entry.goals[1] :=
  fun published => muted_refuted _ _ _ ((says_complete _).mp published)

-- An error of one, which says nothing.
example (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue deployed prover
    Entry.relation { Entry.goals[0] with error := .ratio (.literal 1) (.literal 1) } :=
  fun published => lt_irrefl _ ((GoalPublished.sound_iff rfl rfl means rfl computes
    (bound := fun _ => 1) fun _ => by simp [errorAt, ratioTerms, NatExpr.eval?]).mp published).below

-- A property with no published form, and an algorithm that a goal names.
example (prover : Resolved) : ¬ GoalPublished QuodLibrary.catalogue deployed prover
    Entry.relation { Entry.goals[0] with property := key% "knowledge" } := by
  rintro ⟨-, _, _, _, _, _, _, _, -, -, -, -, ⟨named, -⟩ | ⟨named, -⟩⟩ <;>
    exact absurd named (by decide)
example (prover : Resolved) (named : Constructed Resolved) : ¬ GoalPublished QuodLibrary.catalogue
    deployed prover Entry.relation { Entry.goals[0] with construction := some named } :=
  fun published => nomatch published.1

end

end QuodSchemesTests.OpenedEntry.Goal
