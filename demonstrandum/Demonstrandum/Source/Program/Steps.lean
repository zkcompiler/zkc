module

public import Demonstrandum.Source.Program.Leaves
public import Demonstrandum.Source.Program.Call
public import Demonstrandum.Source.Program.Loop
public import Demonstrandum.Source.Program.Branch

/-!
# The live code of a view means the view

The induction over a local description in an open scope. The code of every step means the run
of the step (`program_means`), of steps in order their run in order (`programs_means`), and of
the arms of a branch the arms (`programArms_means`): at every scope, values of the code tied
to the group's, and wire so far, where the steps are written over the naturals of the
description, the environment of the code is linked to the place of the run, and the call sites
after the code are the first of the sites whose slots hold the children. The code of a view,
which starts at the claim and the witnesses of the group's roles and ends with the transcript,
the output claim and the results, is then the run of the view (`view_means`).
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {source : Place}
  {place : LocalPlace I} {environment : Environment I} {final : List CallSite}

mutual

/-- **The code of a local step means the run of the step.** -/
theorem program_means (linked : Linked source place environment final) :
    (step : Local) → (indices : List Nat) → StepScoped source step indices.length →
    ∀ (scope : CodeScope) (code : List Statement) (after : CodeScope)
      (values held wired : List (Val I.carrier)),
      step.program place.naturals.length source.slots.length scope = .ok (code, after) →
      after.sites.toList <+: final → Tied scope values held wired →
      Means environment (place.naturals ++ place.addresses) indices code
        (step.run place indices held) after values wired
  | .hear type, indices, written, scope, code, after, values, held, wired, built, _, tied => by
    simp only [Local.program, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    rw [StepScoped] at written
    exact announced_means linked tied indices type (StaticsScoped.single written _) rfl
  | .draw type, indices, written, scope, code, after, values, held, wired, built, _, tied => by
    simp only [Local.program, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    rw [StepScoped] at written
    exact announced_means linked tied indices type (StaticsScoped.single written _) rfl
  | .given type, indices, written, scope, code, after, values, held, wired, built, _, tied => by
    simp only [Local.program, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    rw [StepScoped] at written
    exact announced_means linked tied indices type (StaticsScoped.single written _) rfl
  | .hearHandle kind statics, indices, written, scope, code, after, values, held, wired, built,
      _, tied => by
    simp only [Local.program, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    rw [StepScoped] at written
    exact announced_means linked tied indices _ written rfl
  | .say type value, indices, written, scope, code, after, values, held, wired, built, _,
      tied => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases leveled : scope.level value with
    | error _ => simp only [leveled] at built; cases built
    | ok level =>
      simp only [leveled] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      rw [StepScoped] at written
      exact say_means linked tied indices written leveled
  | .sayHandle kind statics payload, indices, written, scope, code, after, values, held, wired,
      built, _, tied => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases placed : scope.position payload with
    | error _ => simp only [placed] at built; cases built
    | ok position =>
      simp only [placed] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      rw [StepScoped] at written
      exact announced_means linked tied indices _ written
        (show [payload].mapM scope.position = .ok [position] by rw [List.mapM_cons, placed]; rfl)
  | .sendTo sender receiver type value, indices, written, scope, code, after, values, held,
      wired, built, _, tied => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases leveled : scope.level value with
    | error _ => simp only [leveled] at built; cases built
    | ok level =>
      simp only [leveled] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      rw [StepScoped] at written
      exact sendTo_means linked tied indices written leveled
  | .receiveFrom sender receiver type, indices, written, scope, code, after, values, held,
      wired, built, _, tied => by
    simp only [Local.program, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    rw [StepScoped] at written
    exact receiveFrom_means linked tied indices written
  | .pass value, indices, _, scope, code, after, values, held, wired, built, _, tied => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases leveled : scope.level value with
    | error _ => simp only [leveled] at built; cases built
    | ok level =>
      simp only [leveled] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      exact pass_means tied indices leveled
  | .shared action, indices, written, scope, code, after, values, held, wired, built, _,
      tied => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases coded : action.code scope with
    | error _ => simp only [coded] at built; cases built
    | ok statement =>
      simp only [coded] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      rw [StepScoped] at written
      exact action_means linked tied indices written coded
  | .own action, indices, written, scope, code, after, values, held, wired, built, _,
      tied => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases coded : action.code scope with
    | error _ => simp only [coded] at built; cases built
    | ok statement =>
      simp only [coded] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      rw [StepScoped] at written
      exact action_means linked tied indices written coded
  | .perform type key statics arguments, indices, written, scope, code, after, values, held,
      wired, built, _, tied => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases mapped : arguments.mapM scope.position with
    | error _ => simp only [mapped] at built; cases built
    | ok places =>
      simp only [mapped] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      rw [StepScoped] at written
      exact performed_means linked tied indices type written mapped
  | .check _ _ _, indices, _, scope, code, after, values, held, wired, built, _, tied => by
    simp only [Local.program, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    exact Means.nil tied
  | .branch form subject amongEveryone results arms, indices, written, scope, code, after,
      values, held, wired, built, within, tied => by
    rw [StepScoped] at written
    exact branch_means place _ indices built tied
      fun variant type bodies sites among same armed => by
        subst among
        exact programArms_means linked arms indices written variant form.binds type 0 scope
          bodies sites wired armed (same ▸ within)
  | .loop bound carried over (.mk steps positions), indices, written, scope, code, after,
      values, held, wired, built, within, tied => by
    rw [StepScoped] at written
    refine loop_means place _ indices built tied
      (sized_append _ _ _ bound (by rw [linked.naturals]; exact written.1))
      fun done left inner last statements stack group same stepsBuilt tiedInner => ?_
    exact programs_means linked steps (done :: left :: indices) written.2 inner statements last
      stack group [] stepsBuilt (same ▸ within) tiedInner
  | .invoke protocol naturals players claim witnesses played output transcript results,
      indices, written, scope, code, after, values, held, wired, built, within, tied => by
    rw [StepScoped] at written
    have site : final[scope.sites.size]? = some ⟨protocol, naturals, players⟩ :=
      site_of_prefix ((Local.program_invoke built).2.1 ▸ within)
    exact invoke_means place _ indices built tied (linked.calls _ _ site) (linked.sizes written)
termination_by structural step => step

/-- **The code of local steps in order means their run in order.** -/
theorem programs_means (linked : Linked source place environment final) :
    (steps : List Local) → (indices : List Nat) → StepsScoped source steps indices.length →
    ∀ (scope : CodeScope) (code : List Statement) (after : CodeScope)
      (values held wired : List (Val I.carrier)),
      Local.programs place.naturals.length source.slots.length steps scope = .ok (code, after) →
      after.sites.toList <+: final → Tied scope values held wired →
      Means environment (place.naturals ++ place.addresses) indices code
        (Local.runs place steps indices held) after values wired
  | [], indices, _, scope, code, after, values, held, wired, built, _, tied => by
    simp only [Local.programs, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    exact Means.nil tied
  | step :: rest, indices, written, scope, code, after, values, held, wired, built, within,
      tied => by
    rw [StepsScoped] at written
    simp only [Local.programs, bind, Except.bind, pure, Except.pure] at built
    cases first : step.program place.naturals.length source.slots.length scope with
    | error _ => simp only [first] at built; cases built
    | ok head =>
      obtain ⟨front, middle⟩ := head
      simp only [first] at built
      cases others : Local.programs place.naturals.length source.slots.length rest middle with
      | error _ => simp only [others] at built; cases built
      | ok tail =>
        obtain ⟨back, last⟩ := tail
        simp only [others] at built
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
        rw [Local.runs]
        exact Means.append
          (program_means linked step indices written.1 scope front middle values held wired
            first ((programs_sites _ _ rest middle _ _ others).trans within) tied)
          fun later out tiedLater =>
            programs_means linked rest indices written.2 middle back last later out.1
              (wired ++ out.2) others within tiedLater
termination_by structural steps => steps

/-- **The code of the arms of a branch means the arms**: as many bodies as arms, and the body
at each position, at values tied at the start of an arm, is the arm of the group there. -/
theorem programArms_means (linked : Linked source place environment final) :
    (arms : List LocalBlock) → (indices : List Nat) → ArmsScoped source arms indices.length →
    ∀ (variant : Option Ty) (payload : Nat) (type : Ty) (index : Nat) (scope : CodeScope)
      (bodies : List Body) (sites : Array CallSite) (wired : List (Val I.carrier)),
      LocalBlock.programArms place.naturals.length source.slots.length variant payload type
        index arms scope = .ok (bodies, sites) →
      sites.toList <+: final →
      bodies.length = arms.length ∧
      ∀ position later group,
        Tied (if payload == 0 then scope else scope.bind) later group wired →
        evalArm I environment (place.naturals ++ place.addresses) bodies position indices later =
          LocalBlock.runArm place variant.isSome arms index position indices group
  | [], indices, _, variant, payload, type, index, scope, bodies, sites, wired, built, _ => by
    simp only [LocalBlock.programArms, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    exact ⟨rfl, fun position later group _ => rfl⟩
  | .mk steps positions :: rest, indices, written, variant, payload, type, index, scope, bodies,
      sites, wired, built, within => by
    rw [ArmsScoped] at written
    obtain ⟨statements, last, body, others, stepsBuilt, restBuilt, rfl, bodyMeans⟩ :=
      programArms_cons (I := I) built
    have grown := programArms_sites _ _ variant payload type rest (index + 1) _ _ _ restBuilt
    obtain ⟨counted, restMean⟩ := programArms_means linked rest indices written.2 variant
      payload type (index + 1) { scope with sites := last.sites } others sites wired restBuilt
      within
    refine ⟨by rw [List.length_cons, List.length_cons, counted], fun position later group
      tiedArm => ?_⟩
    cases position with
    | zero =>
      rw [evalArm_zero, LocalBlock.runArm]
      exact bodyMeans environment place _ indices later group
        (programs_means linked steps indices written.1 _ statements last later group []
          stepsBuilt (grown.trans within) tiedArm.block)
    | succ position =>
      rw [evalArm_succ, LocalBlock.runArm]
      exact restMean position later group (tiedArm.arm last.sites)
termination_by structural arms => arms

end

end

end Demonstrandum.Source
