module

public import Demonstrandum.Source.Follows
import Demonstrandum.Source.Ties

/-!
# One step that follows

The rules of a computation of every role and of a told check.

- A computation of every role (`FollowsAt.shared`): the group and the reader compute the value,
  each by its own step at what it holds, since a view names a value by the position at which its
  own group holds it, and the frame after is the frame with that value (`Frame.with`). Where the
  group's computation hears nothing and gives what the reader's gives, the part ends at once
  with the value, or rejects where there is none; nothing is on the wire.
- A told check (`FollowsAt.check`): the group does nothing and the reader runs the check, so the
  part hears nothing and accepts where the check holds.

Each rule takes what its step means at the frame as a premise: the outcome of the computation,
the condition under which the check holds. At a description in hand these are computed; at a
type whose reading is a law of the vocabulary they are that law.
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

/-- The hearing of what a computation that hears nothing gives: its value at once, or a
rejection where it gives none. -/
def givenHearing {α : Type} (outcome : Option α) :
    Hearing Message (CoinTypeOf v) (CoinOf I) α :=
  match outcome with
  | some value => .done value
  | none => .reject

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {Before : Type}
  {site : Site I Message}

/-- **A computation of every role follows what it gives.** The group and the reader compute the
value, each by its own step at what it holds. Where the group's computation hears nothing and
gives what the reader's gives, the part ends at once with the value and rejects where there is
none. Nothing is on the wire. -/
theorem FollowsAt.shared (site : Site I Message) (first : Frame I Before) (action shown : Action)
    (gives : Before → Option (Val I.carrier)) (frame : Before)
    (lives : hearingOfBy I site.read (site.place.action site.indices (first.live frame) action) =
      givenHearing (gives frame))
    (shows : answeredBy I site.answers
      (actionMeaning site.bench site.indices (first.shown frame) shown) = gives frame) :
    FollowsAt site first first.with [.shared action] [.shared shown]
      (valuePart fun frame => givenHearing (gives frame))
      (fun frame value => (frame, value)) (fun _ _ => []) frame := by
  unfold FollowsAt
  simp only [Local.runs, Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hearingOfBy_bind, lives, valuePart, List.append_nil]
  cases found : gives frame with
  | none => exact .reject
  | some value =>
    refine .done ⟨rfl, fun before after result => ?_⟩
    simp only [Local.decidesAll, Local.decides, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, answeredBy_bind, shows, found, Option.bind_some, answeredBy_pure,
      Option.some.injEq, List.append_nil, true_and, Frame.with]
    exact eq_comm

/-- **A told check follows its condition.** The group does nothing and the reader runs the
check at what it holds; the part hears nothing and accepts where the check holds. -/
theorem FollowsAt.check (site : Site I Message) (first : Frame I Before) (slot : Nat)
    (naturals : List Size) (arguments shown : List Nat) (holds : Before → Prop) (frame : Before)
    (judged : answeredBy I site.answers
        (callMeaning site.bench.environment site.bench.naturals site.indices (first.shown frame)
          slot naturals shown >>= checked) = some () ↔ holds frame) :
    FollowsAt site first first [.check slot naturals arguments] [.check slot naturals shown]
      (checkPart holds) (fun frame _ => frame) (fun _ _ => []) frame := by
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
