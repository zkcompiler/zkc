module

public import Demonstrandum.Source.Follows
import Demonstrandum.Source.Ties

/-!
# One step that follows

The rules of the steps that are no call, no loop and no branch. Each step puts one value on
the values that the two folds hold, and the frame after is the frame with that value.

- A step at a node (`Follows.node`): a value heard, a coin drawn, a coin given, a handle heard.
  The group performs the node and the reader takes the next entry of the transcript, so the part
  is the reading of the node, its transcript the value, which is the one field on the wire.
- A computation of every role (`FollowsAt.shared`): the group and the reader compute the value,
  each at what it holds. Where both computations are one outcome that performs nothing, the part
  ends at once with the value, or rejects where there is none; nothing is on the wire.
- A told check (`FollowsAt.check`): the group does nothing and the reader runs the check, so the
  part hears nothing and accepts where the check holds.

Each rule takes what its step means at the frame as a premise: the node at which the step
stands, the outcome of the computation, the condition under which the check holds. At a
description in hand these are computed; at a type whose reading is a law of the vocabulary they
are that law.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {Before : Type}

/-- **The part of a step with a value**: a hearing that ends with the value, accepted wherever
it is reached; the frame after is the frame with the value. -/
def valuePart (hearing : Before → Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier)) :
    Part I Message Before (Val I.carrier) (Before × Val I.carrier) where
  hearing := hearing
  accepts frame value after := after = (frame, value)

/-- **The part of a told check**: nothing is heard, and it is accepted where the check holds. -/
def checkPart (holds : Before → Prop) : Part I Message Before Unit Before where
  hearing _ := .done ()
  accepts frame _ after := holds frame ∧ after = frame

/-- The frame with one more value, held by both folds. -/
def Frame.with (first : Frame I Before) : Frame I (Before × Val I.carrier) where
  live after := after.2 :: first.live after.1
  shown after := after.2 :: first.shown after.1

/-- The frame with one more value, held by the group alone. -/
def Frame.withOwn (first : Frame I Before) : Frame I (Before × Val I.carrier) where
  live after := after.2 :: first.live after.1
  shown after := first.shown after.1

/-- The hearing of an outcome that performs nothing: its value at once, or a rejection. -/
def outcomeHearing {α : Type} (outcome : Except Ending α) :
    Hearing Message (CoinTypeOf v) (CoinOf I) α :=
  match outcome with
  | .ok value => .done value
  | .error _ => .reject

/-- The reading of a node as a hearing that ends with the value heard or drawn. -/
def nodeHearing (read : Reader I Message) (operation : Operation I) :
    Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  hearingAtBy I read operation fun reply => .done (encode I.carrier _ reply)

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {Before : Type}
  {site : Site I Message}

/-- The reader of a step that takes the next entry takes one field and holds it. -/
theorem Reads.entry {step : Local} {entry : List (Val I.carrier)} (value : Val I.carrier)
    (takes : ∀ indices transcript position values,
      Local.decides site.bench step indices transcript position values =
        (fun value => (position + 1, value :: values)) <$> entryAt transcript position) :
    Reads site [step] entry [value] (value :: entry) True := by
  intro before after result
  simp only [Local.decidesAll, takes, entryAt_slice, map_pure, pure_bind, answeredBy_pure,
    Option.some.injEq, true_and, List.length_append, List.length_cons, List.length_nil]
  exact eq_comm

/-- **A step at a node follows the reading of the node.** The step is one that the group
performs at a node of no argument and the reader takes as the next entry: a value heard, a coin
drawn, a coin given, a handle heard. -/
theorem Follows.node (site : Site I Message) (first : Frame I Before) (step : Local)
    (key : OperationKey) (statics : StaticArgs) (operation : Operation I)
    (performs : ∀ indices held, step.run site.place indices held =
      (fun value => (value :: held, [value])) <$>
        site.place.operation indices held key statics [])
    (takes : ∀ indices transcript position values,
      Local.decides site.bench step indices transcript position values =
        (fun value => (position + 1, value :: values)) <$> entryAt transcript position)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      key statics = some operation) :
    Follows site first first.with [step] [step]
      (valuePart fun _ => nodeHearing site.read operation)
      (fun frame value => (frame, value)) (fun _ value => [value]) := by
  intro frame
  unfold FollowsAt
  simp only [Local.runs, performs, LocalPlace.operation, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply, hearing_node, stands, hearingOfBy_pure, List.append_nil]
  have mapped : (hearingAtBy I site.read operation fun reply =>
        Hearing.done (encode I.carrier operation.reply reply :: first.live frame,
          [encode I.carrier operation.reply reply])) =
      (nodeHearing site.read operation).map fun value => (value :: first.live frame, [value]) := by
    rw [nodeHearing, Hearing.map_eq_bind, hearingAtBy_bind]
    rfl
  rw [mapped]
  refine (Hearing.inStep_map _ _).weaken ?_
  rintro _ value rfl
  exact ⟨rfl, (Reads.entry value takes).congr (by simp [valuePart])⟩

/-- **A computation of every role follows its outcome.** The group and the reader compute the
value, each at what it holds; where the two computations are one outcome that performs nothing,
the part ends at once with the value and rejects where there is none. Nothing is on the wire. -/
theorem FollowsAt.shared (site : Site I Message) (first : Frame I Before) (action : Action)
    (outcome : Before → Except Ending (Val I.carrier)) (frame : Before)
    (lives : site.place.action site.indices (first.live frame) action = orEnd (outcome frame))
    (shows : actionMeaning site.bench site.indices (first.shown frame) action =
      orEnd (outcome frame)) :
    FollowsAt site first first.with [.shared action] [.shared action]
      (valuePart fun frame => outcomeHearing (outcome frame))
      (fun frame value => (frame, value)) (fun _ _ => []) frame := by
  unfold FollowsAt
  simp only [Local.runs, Local.run, lives, valuePart]
  cases found : outcome frame with
  | error which =>
    simp only [orEnd, map_eq_bind_pure_comp, exit_bind, hearingOfBy_exit, outcomeHearing]
    exact .reject
  | ok value =>
    simp only [orEnd, map_pure, pure_bind, hearingOfBy_pure, outcomeHearing, List.append_nil]
    refine .done ⟨rfl, fun before after result => ?_⟩
    simp only [Local.decidesAll, Local.decides, shows, found, orEnd, map_pure, pure_bind,
      answeredBy_pure, Option.some.injEq, List.append_nil, true_and, Frame.with]
    exact eq_comm

/-- **A computation of a role of the group follows its outcome.** The group computes the value
and the reader has no such step; where the computation is an outcome that performs nothing, the
part ends at once with the value and rejects where there is none. -/
theorem FollowsAt.own (site : Site I Message) (first : Frame I Before) (action : Action)
    (outcome : Before → Except Ending (Val I.carrier)) (frame : Before)
    (lives : site.place.action site.indices (first.live frame) action = orEnd (outcome frame)) :
    FollowsAt site first first.withOwn [.own action] []
      (valuePart fun frame => outcomeHearing (outcome frame))
      (fun frame value => (frame, value)) (fun _ _ => []) frame := by
  unfold FollowsAt
  simp only [Local.runs, Local.run, lives, valuePart]
  cases found : outcome frame with
  | error which =>
    simp only [orEnd, map_eq_bind_pure_comp, exit_bind, hearingOfBy_exit, outcomeHearing]
    exact .reject
  | ok value =>
    simp only [orEnd, map_pure, pure_bind, hearingOfBy_pure, outcomeHearing, List.append_nil]
    refine .done ⟨rfl, fun before after result => ?_⟩
    simp only [Local.decidesAll, answeredBy_pure, Option.some.injEq, List.append_nil, true_and,
      Frame.withOwn]
    exact eq_comm

/-- **A told check follows its condition.** The group does nothing and the reader runs the
check at what it holds; the part hears nothing and accepts where the check holds. -/
theorem FollowsAt.check (site : Site I Message) (first : Frame I Before) (slot : Nat)
    (naturals : List Size) (arguments : List Nat) (holds : Before → Prop) (frame : Before)
    (judged : answeredBy I site.answers
        (callMeaning site.bench.environment site.bench.naturals site.indices (first.shown frame)
          slot naturals arguments >>= checked) = some () ↔ holds frame) :
    FollowsAt site first first [.check slot naturals arguments]
      [.check slot naturals arguments] (checkPart holds) (fun frame _ => frame)
      (fun _ _ => []) frame := by
  unfold FollowsAt
  simp only [Local.runs, Local.run, pure_bind, map_pure, hearingOfBy_pure, List.append_nil,
    checkPart]
  refine .done ⟨rfl, fun before after result => ?_⟩
  simp only [Local.decidesAll, Local.decides, bind_assoc, map_eq_bind_pure_comp, pure_bind,
    Function.comp_apply, List.append_nil, and_true]
  rw [← bind_assoc, answeredBy_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_, passed, last⟩
    simp only [answeredBy_pure, Option.some.injEq] at last
    exact ⟨judged.mp passed, last.symm⟩
  · rintro ⟨passed, rfl⟩
    exact ⟨(), judged.mpr passed, by simp⟩

end

end Demonstrandum.Source
