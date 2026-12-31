module

public import Demonstrandum.Source.Decision.Calls
public import Demonstrandum.Source.Decision.Branch
public import Demonstrandum.Source.Decision.Loop

/-!
# The decision's code of a view decides as the fold of the view

The induction over a local description in an open scope. The code of every step decides as
the fold's step (`decision_decided`), of steps in order as the fold's steps in order
(`decisions_decided`), and the bodies of the arms of a branch as the fold's arms on the case of
the transcript (`decisionArms_decided`): at every scope, values of the code tied to the fold's
and transcript that the scope reads, where the steps are written over the naturals of the
description, each block yields as many values as its step names, the environment of the code is
against the bench of the fold, and the call sites after the code are the first of the sites
whose slots decide as the bench's children.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {source : Place}
  {bench : Bench I} {environment : Environment I} {final : List CallSite}

mutual

/-- **The code of a local step decides as the fold's step.** -/
theorem decision_decided (benched : Benched source bench environment final) :
    (step : Local) → (indices : List Nat) → StepScoped source step indices.length →
    StepCounted step →
    ∀ (scope : CodeScope) (code : List Statement) (after : CodeScope)
      (values held : List (Val I.carrier)) (transcript : Val I.carrier),
      step.decision source.slots.length scope = .ok (code, after) →
      after.sites.toList <+: final → Reading scope values held transcript →
      Decided environment bench.naturals indices transcript code
        (Local.decides bench step indices transcript scope.entry held) after values
  | .hear type, indices, _, _, scope, code, after, values, held, transcript, built, _, reading
  | .draw type, indices, _, _, scope, code, after, values, held, transcript, built, _, reading
  | .given type, indices, _, _, scope, code, after, values, held, transcript, built, _,
      reading => by
    simp only [Local.decision, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    simp only [Local.decides]
    exact read_decided reading type
  | .hearHandle kind statics, indices, _, _, scope, code, after, values, held, transcript, built,
      _, reading => by
    simp only [Local.decision, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    simp only [Local.decides]
    exact read_decided reading _
  | .shared action, indices, written, _, scope, code, after, values, held, transcript, built, _,
      reading => by
    simp only [Local.decision] at built
    obtain ⟨statement, coded, last⟩ := Check.of_bind built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj last)
    rw [StepScoped] at written
    simp only [Local.decides]
    exact shared_decided benched reading written coded
  | .check slot naturals arguments, indices, written, _, scope, code, after, values, held,
      transcript, built, _, reading => by
    simp only [Local.decision] at built
    obtain ⟨positions, mapped, last⟩ := Check.of_bind built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj last)
    rw [StepScoped] at written
    simp only [Local.decides]
    exact check_decided benched reading written mapped
  | .branch form subject among results arms, indices, written, counted, scope, code, after,
      values, held, transcript, built, within, reading => by
    rw [StepScoped] at written
    rw [StepCounted] at counted
    refine branch_decided _ built reading counted fun bodies sites same armed => ?_
    subst same
    obtain ⟨length, each⟩ := decisionArms_decided benched arms indices written _ counted
      form.binds _ _ 0 scope.extra.taken bodies _ armed within
    refine ⟨length, fun position later group case tied found => ?_⟩
    have decided := each position later group case tied found
    rwa [Nat.zero_add] at decided
  | .loop bound carried over (.mk steps positions), indices, written, counted, scope, code,
      after, values, held, transcript, built, within, reading => by
    rw [StepScoped] at written
    rw [StepCounted] at counted
    exact loop_decided _ built reading counted.1
      fun done left inner last statements stack group given same stepsBuilt readingInner =>
        decisions_decided benched steps (done :: left :: indices) written.2 counted.2 inner
          statements last stack group given stepsBuilt (same ▸ within) readingInner
  | .invoke protocol naturals players claim witnesses played output heard results, indices, _,
      _, scope, code, after, values, held, transcript, built, within, reading =>
    invoke_decided benched reading built within
  | .say _ _, indices, _, _, scope, code, after, values, held, transcript, built, _, reading
  | .sayHandle _ _ _, indices, _, _, scope, code, after, values, held, transcript, built, _,
      reading
  | .sendTo _ _ _ _, indices, _, _, scope, code, after, values, held, transcript, built, _,
      reading
  | .receiveFrom _ _ _, indices, _, _, scope, code, after, values, held, transcript, built, _,
      reading
  | .pass _, indices, _, _, scope, code, after, values, held, transcript, built, _, reading
  | .own _, indices, _, _, scope, code, after, values, held, transcript, built, _, reading
  | .perform _ _ _ _, indices, _, _, scope, code, after, values, held, transcript, built, _,
      reading => by
    simp only [Local.decision, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    simp only [Local.decides]
    exact Decided.nil reading
termination_by structural step => step

/-- **The code of local steps in order decides as the fold's steps in order.** -/
theorem decisions_decided (benched : Benched source bench environment final) :
    (steps : List Local) → (indices : List Nat) → StepsScoped source steps indices.length →
    StepsCounted steps →
    ∀ (scope : CodeScope) (code : List Statement) (after : CodeScope)
      (values held : List (Val I.carrier)) (transcript : Val I.carrier),
      Local.decisions source.slots.length steps scope = .ok (code, after) →
      after.sites.toList <+: final → Reading scope values held transcript →
      Decided environment bench.naturals indices transcript code
        (Local.decidesAll bench steps indices transcript scope.entry held) after values
  | [], indices, _, _, scope, code, after, values, held, transcript, built, _, reading => by
    simp only [Local.decisions, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    simp only [Local.decidesAll]
    exact Decided.nil reading
  | step :: rest, indices, written, counted, scope, code, after, values, held, transcript, built,
      within, reading => by
    rw [StepsScoped] at written
    rw [StepsCounted] at counted
    simp only [Local.decisions] at built
    obtain ⟨⟨front, middle⟩, first, built⟩ := Check.of_bind built
    obtain ⟨⟨back, last⟩, others, ended⟩ := Check.of_bind built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ended)
    simp only [Local.decidesAll]
    exact Decided.append
      (decision_decided benched step indices written.1 counted.1 scope front middle values held
        transcript first ((decisions_sites _ rest middle back last others).trans within) reading)
      fun later group readingLater =>
        decisions_decided benched rest indices written.2 counted.2 middle back last later group
          transcript others within readingLater
termination_by structural steps => steps

/-- **The bodies of the arms of a branch decide as the fold's arms**: as many bodies as arms,
and the body at each position, at values tied at the start of an arm and the case of the
transcript under them, decides the arm there on the transcript of its own case and gives the
tuple of what the arm yields; it fails at every other case. -/
theorem decisionArms_decided (benched : Benched source bench environment final) :
    (arms : List LocalBlock) → (indices : List Nat) → ArmsScoped source arms indices.length →
    ∀ (count : Nat), ArmsCounted count arms →
    ∀ (payload total : Nat) (type : Ty) (first : Nat) (scope : CodeScope) (bodies : List Body)
      (sites : Array CallSite),
      LocalBlock.decisionArms source.slots.length payload total type first arms scope =
        .ok (bodies, sites) →
      sites.toList <+: final →
      bodies.length = arms.length ∧
      ∀ position later group case,
        Tied (if payload == 0 then scope else scope.bind) later group [] →
        atLevel later (scope.depth - 1) = some case →
        decidingOf I (evalArm I environment bench.naturals bodies position indices later) =
          onCase case (first + position) fun given =>
            decidingOf I (LocalBlock.decidesArm bench arms position indices given group) >>=
              fun yielded => pure (.tuple yielded)
  | [], indices, _, count, _, payload, total, type, first, scope, bodies, sites, built, _ => by
    simp only [LocalBlock.decisionArms, pure, Except.pure] at built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    refine ⟨rfl, fun position later group case _ _ => ?_⟩
    have none : (fun given =>
        decidingOf I (LocalBlock.decidesArm bench [] position indices given group) >>=
          fun yielded => (pure (Val.tuple yielded) : OptionT (OracleComp (Asks I)) _)) =
        fun _ => failure := by
      funext given
      simp only [LocalBlock.decidesArm, decidingOf_exit]
      rfl
    rw [evalArm_nil, decidingOf_exit, none, onCase_failure]
  | .mk steps positions :: rest, indices, written, count, counted, payload, total, type, first,
      scope, bodies, sites, built, within => by
    rw [ArmsScoped] at written
    rw [ArmsCounted] at counted
    simp only [LocalBlock.decisionArms] at built
    obtain ⟨⟨statements, last⟩, stepsBuilt, built⟩ := Check.of_bind built
    obtain ⟨places, placed, built⟩ := Check.of_bind built
    obtain ⟨⟨others, later⟩, restBuilt, ended⟩ := Check.of_bind built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ended)
    have grown := decisionArms_sites _ payload total type rest (first + 1)
      { scope with sites := last.sites } others later restBuilt
    obtain ⟨length, restDecide⟩ := decisionArms_decided benched rest indices written.2 count
      counted.2.2 payload total type (first + 1) { scope with sites := last.sites } others later
      restBuilt within
    refine ⟨by rw [List.length_cons, List.length_cons, length],
      fun position values group case tiedArm found => ?_⟩
    cases position with
    | zero =>
      rw [evalArm_zero]
      refine armBody_decided bench type first (total - first - 1) (scope.depth - 1) tiedArm found
        placed fun given => ?_
      have top := atLevel_top given values
      rw [tiedArm.depth] at top
      exact decisions_decided benched steps indices written.1 counted.2.1 _ statements last
        (given :: values) group given stepsBuilt (grown.trans within)
        ⟨(tiedArm.extra given).same rfl rfl rfl, top⟩
    | succ position =>
      rw [evalArm_succ, show first + (position + 1) = first + 1 + position by omega]
      exact restDecide position values group case (tiedArm.arm last.sites) found
termination_by structural arms => arms

end

end

end Demonstrandum.Source
