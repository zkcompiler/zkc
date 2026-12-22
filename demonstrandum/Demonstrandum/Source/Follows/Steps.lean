module

public import Demonstrandum.Source.Follows
import Demonstrandum.Source.Ties

/-!
# One step that follows

The rules of the steps that stand alone: a value or a handle heard, a coin drawn, a computation
of every role, and a told check. The frame after a step that gives a value is the frame with that
value and with what is kept after it (`Frame.with`).

- A step at a node (`FollowsAt.node`): the group hears a value (`FollowsAt.hear`), hears a handle
  (`FollowsAt.hearHandle`) or draws a coin that the reader is given (`FollowsAt.draw`). The part
  hears the node at what is kept at the frame (`nodeHearing`), and the value is the step's field on
  the wire. What such a step keeps of what it heard is said by the keeping
  (`Demonstrandum.Source.Follows.Messages` for the messages behind handles).
- A computation of every role (`FollowsAt.shared`): the group and the reader compute the value,
  each by its own step at what it holds, since a view names a value by the position at which its
  own group holds it. Where the group's computation hears nothing and gives what the reader's
  gives, the part ends at once with the value, or rejects where there is none; nothing is on the
  wire.
- A told check (`FollowsAt.check`): the group does nothing and the reader runs the check, its
  queries answered by what is kept at the frame, so the part hears nothing and accepts where the
  check holds.

Each rule takes what its step means at the frame as a premise: the outcome of the computation,
the condition under which the check holds. At a description in hand these are computed; at a
type whose reading is a law of the vocabulary they are that law.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Inner Message Kept : Type} {Before : Type}

/-- **The part of a step with a value**: a hearing that ends with the value and what is kept,
accepted wherever it is reached; the frame after is the frame with both. -/
def valuePart
    (hearing : Before → Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier × Kept)) :
    Part I Message Before (Val I.carrier × Kept) (Before × (Val I.carrier × Kept)) where
  hearing := hearing
  accepts frame value after := after = (frame, value)

/-- **The part of a told check**: nothing is heard, and it is accepted where the check holds. -/
def checkPart (holds : Before → Prop) : Part I Message Before Unit Before where
  hearing _ := .done ()
  accepts frame _ after := holds frame ∧ after = frame

/-- The frame with one more value, held by both folds, and with what is kept after it. -/
def Frame.with (first : Frame I Kept Before) : Frame I Kept (Before × (Val I.carrier × Kept)) where
  live after := after.2.1 :: first.live after.1
  shown after := after.2.1 :: first.shown after.1
  kept after := after.2.2

/-- The hearing of what a computation that hears nothing gives: its value at once, or a
rejection where it gives none. -/
def givenHearing {α : Type} (outcome : Option α) :
    Hearing Message (CoinTypeOf v) (CoinOf I) α :=
  match outcome with
  | some value => .done value
  | none => .reject

/-- The reading of a node as a hearing that ends with the value heard or drawn. -/
def nodeHearing (read : Reader I Inner) (operation : Operation I) :
    Hearing Inner (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  hearingAtBy I read operation fun reply => .done (encode I.carrier _ reply)

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Inner Message Kept : Type} {Before : Type}
  {site : Site I Inner Message Kept}

/-- The reader of a step that takes the next entry takes one field and holds it. -/
theorem Reads.entry {step : Local} {entry : List (Val I.carrier)} (kept : Kept)
    (value : Val I.carrier)
    (takes : ∀ indices transcript position values,
      Local.decides site.bench step indices transcript position values =
        (fun value => (position + 1, value :: values)) <$> entryAt transcript position)
    {accepts : Prop} (holds : accepts) :
    Reads site kept [step] entry [value] (value :: entry) accepts := by
  intro before after
  simp only [Local.decidesAll, takes, entryAt_slice, map_pure, pure_bind, judgedBy_pure,
    List.length_append, List.length_cons, List.length_nil]
  exact (Judges.pure _).congr (iff_of_true trivial holds)

/-- **A step at a node follows the reading of the node.** The group's step is one that it
performs at a node of no argument, and the reader's step takes the next entry: a value heard, a
coin that the group draws and the reader is given, a handle heard. -/
theorem FollowsAt.node (site : Site I Inner Message Kept) (first : Frame I Kept Before)
    (step taken : Local)
    (key : OperationKey) (statics : StaticArgs) (operation : Operation I)
    (performs : ∀ indices held, step.run site.place indices held =
      (fun value => (value :: held, [value])) <$>
        site.place.operation indices held key statics [])
    (takes : ∀ indices transcript position values,
      Local.decides site.bench taken indices transcript position values =
        (fun value => (position + 1, value :: values)) <$> entryAt transcript position)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      key statics = some operation) (frame : Before) :
    FollowsAt site first first.with [step] [taken]
      (valuePart fun frame => site.keeping.hearing (first.kept frame)
        (nodeHearing site.read operation))
      (fun frame heard => (frame, heard)) (fun _ heard => [heard.1]) frame := by
  unfold FollowsAt
  simp only [Local.runs, performs, LocalPlace.operation, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply, hearing_node, stands, hearingOfBy_pure, List.append_nil]
  have mapped : (hearingAtBy I site.read operation fun reply =>
        Hearing.done (encode I.carrier operation.reply reply :: first.live frame,
          [encode I.carrier operation.reply reply])) =
      (nodeHearing site.read operation).map fun value => (value :: first.live frame, [value]) := by
    rw [nodeHearing, Hearing.map_eq_bind, hearingAtBy_bind]
    rfl
  rw [mapped, Keeping.hearing_map]
  refine (Hearing.inStep_map _ _).weaken ?_
  rintro _ heard rfl
  exact ⟨rfl, Reads.entry heard.2 heard.1 takes rfl⟩

/-- A value heard follows the reading of the node at which it is received. -/
theorem FollowsAt.hear (site : Site I Inner Message Kept) (first : Frame I Kept Before) (type : Ty)
    (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      Core.receive.key ⟨[], [type]⟩ = some operation) (frame : Before) :
    FollowsAt site first first.with [.hear type] [.hear type]
      (valuePart fun frame => site.keeping.hearing (first.kept frame)
        (nodeHearing site.read operation))
      (fun frame heard => (frame, heard)) (fun _ heard => [heard.1]) frame :=
  FollowsAt.node site first _ _ _ _ operation (fun _ _ => rfl) (fun _ _ _ _ => rfl) stands frame

/-- A handle heard follows the reading of the node at which the message is received. -/
theorem FollowsAt.hearHandle (site : Site I Inner Message Kept) (first : Frame I Kept Before)
    (kind : Key) (statics : StaticArgs) (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      (.ofKind kind .receive) statics = some operation) (frame : Before) :
    FollowsAt site first first.with [.hearHandle kind statics] [.hearHandle kind statics]
      (valuePart fun frame => site.keeping.hearing (first.kept frame)
        (nodeHearing site.read operation))
      (fun frame heard => (frame, heard)) (fun _ heard => [heard.1]) frame :=
  FollowsAt.node site first _ _ _ _ operation (fun _ _ => rfl) (fun _ _ _ _ => rfl) stands frame

/-- A coin that the group draws, and that the reader is given, follows the reading of the node
at which it is drawn. -/
theorem FollowsAt.draw (site : Site I Inner Message Kept) (first : Frame I Kept Before) (type : Ty)
    (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      Core.coin.key ⟨[], [type]⟩ = some operation) (frame : Before) :
    FollowsAt site first first.with [.draw type] [.given type]
      (valuePart fun frame => site.keeping.hearing (first.kept frame)
        (nodeHearing site.read operation))
      (fun frame heard => (frame, heard)) (fun _ heard => [heard.1]) frame :=
  FollowsAt.node site first _ _ _ _ operation (fun _ _ => rfl) (fun _ _ _ _ => rfl) stands frame

/-- **A computation of every role follows what it gives.** The group and the reader compute the
value, each by its own step at what it holds. Where the group's computation hears nothing and
gives what the reader's gives, the part ends at once with the value and rejects where there is
none. Nothing is on the wire. What the reader's computation asks is kept at the frame. -/
theorem FollowsAt.shared (site : Site I Inner Message Kept) (first : Frame I Kept Before)
    (action shown : Action)
    (gives : Before → Option (Val I.carrier)) (frame : Before)
    (lives : hearingOfBy I site.read (site.place.action site.indices (first.live frame) action) =
      givenHearing (gives frame))
    (shows : judgedBy I (site.keeping.answers (first.kept frame))
      (actionMeaning site.bench site.indices (first.shown frame) shown) =
        OptionT.mk (some (gives frame))) :
    FollowsAt site first first.with [.shared action] [.shared shown]
      (valuePart fun frame => givenHearing ((gives frame).map fun value =>
        (value, first.kept frame)))
      (fun frame given => (frame, given)) (fun _ _ => []) frame := by
  unfold FollowsAt
  simp only [Local.runs, Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hearingOfBy_bind, lives, valuePart, List.append_nil]
  cases found : gives frame with
  | none => exact .reject
  | some value =>
    rw [found] at shows
    refine .done ⟨rfl, fun before after => ?_⟩
    simp only [Local.decidesAll, Local.decides, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, judgedBy_bind, judgedBy_pure, List.append_nil, Frame.with]
    have computed : Judges (judgedBy I (site.keeping.answers (first.kept frame))
        (actionMeaning site.bench site.indices (first.shown frame) shown)) True value :=
      ⟨fun _ => shows, fun fails => absurd trivial fails⟩
    exact (computed.bind (next := fun value => pure (before.length, value :: first.shown frame))
      fun _ => Judges.pure _).congr (iff_of_eq (and_true _))

/-- **A told check follows its condition.** The group does nothing and the reader runs the
check at what it holds; the part hears nothing and accepts where the check holds. What the check
asks is kept at the frame. -/
theorem FollowsAt.check (site : Site I Inner Message Kept) (first : Frame I Kept Before)
    (slot : Nat)
    (naturals : List Size) (arguments shown : List Nat) (holds : Before → Prop) (frame : Before)
    (judged : Judges (judgedBy I (site.keeping.answers (first.kept frame))
        (callMeaning site.bench.environment site.bench.naturals site.indices (first.shown frame)
          slot naturals shown >>= checked)) (holds frame) ()) :
    FollowsAt site first first [.check slot naturals arguments] [.check slot naturals shown]
      (checkPart holds) (fun frame _ => frame) (fun _ _ => []) frame := by
  unfold FollowsAt
  simp only [Local.runs, Local.run, pure_bind, map_pure, hearingOfBy_pure, List.append_nil,
    checkPart]
  refine .done ⟨rfl, fun before after => ?_⟩
  simp only [Local.decidesAll, Local.decides, bind_assoc, map_eq_bind_pure_comp, pure_bind,
    Function.comp_apply, List.append_nil, and_true]
  rw [← bind_assoc, judgedBy_bind]
  exact (judged.bind (other := True) fun _ => (judgedBy_pure _).symm ▸ .pure _).congr
    (iff_of_eq (and_true _))

end

end Demonstrandum.Source
