module

public import Demonstrandum.Source.Program.Steps

/-!
# The live code of a view means the view

The body that a view gives for a group: the code of its steps from the claim and the witnesses
of the group's roles, and then the transcript, the tuple of the results of the group's roles
and the tuple of the three. It means the run of the view.
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {source : Place}
  {place : LocalPlace I} {environment : Environment I}

/-- **The body of the live code of a view means the view**: at the values that the code is
given, as many as the view starts with, where the steps of the view are written over the
naturals of the description and the slots of the code after the description's hold the children
that the view calls, in the order of its call sites. -/
theorem view_means {view : View} {signature : DescriptionSignature} {set : RoleSet}
    {body : Body} {sites : Array CallSite}
    (built : view.programBody signature set source.slots.length = .ok (body, sites))
    (addressed : set.addresses = place.naturals.length)
    (linked : Linked source place environment sites.toList)
    (written : StepsScoped source view.body.steps 0) (values : List (Val I.carrier))
    (counted : values.length = view.start.length) :
    evalBody I environment (place.naturals ++ place.addresses) body [] values.reverse =
      view.run place values := by
  unfold View.programBody at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  rw [addressed, ← counted] at built
  cases stepsBuilt : Local.programs place.naturals.length source.slots.length view.body.steps
      (CodeScope.start values.length) with
  | error _ => simp only [stepsBuilt] at built; cases built
  | ok pair =>
    obtain ⟨statements, last⟩ := pair
    simp only [stepsBuilt] at built
    unfold View.run
    cases results : view.body.results with
    | nil => simp only [results] at built; cases built
    | cons claim others =>
      simp only [results] at built
      cases keptBuilt : others.mapM last.extra.position with
      | error _ => simp only [keptBuilt] at built; cases built
      | ok kept =>
        simp only [keptBuilt] at built
        cases outputBuilt : last.extra.extra.position claim with
        | error _ => simp only [outputBuilt] at built; cases built
        | ok output =>
          simp only [outputBuilt] at built
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
          rw [evalBody_mk]
          refine programs_means linked view.body.steps [] written _ statements last
            values.reverse values.reverse [] stepsBuilt (List.prefix_refl _) (Tied.start values)
            _ 0 _ fun later out tiedLast => ?_
          have onWire := tiedLast.onWires
          rw [List.nil_append] at onWire
          have tiedWire := tiedLast.extra (Val.tuple out.2)
          obtain ⟨found, heldAt, foundAt⟩ := tiedWire.found others kept keptBuilt
          obtain ⟨value, there, here⟩ := (tiedWire.extra (Val.tuple found)).position outputBuilt
          have all : valuesAt (Val.tuple found :: Val.tuple out.2 :: later) [1, output, 0] =
              some [Val.tuple out.2, value, Val.tuple found] := by
            simp only [valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero, here]
          rw [compute_tuple onWire, compute_tuple foundAt, compute_tuple all, evalStatements_nil]
          change _ = orEnd (do
            let kept ← inScope (valuesAt out.1 others)
            let output ← inScope out.1[claim]?
            pure (Val.tuple [Val.tuple out.2, output, Val.tuple kept]))
          rw [heldAt, there]
          rfl

end

end Demonstrandum.Source
