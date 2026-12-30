module

public import Demonstrandum.Source.Follows.Steps
public import Demonstrandum.Source.Law.Whole.Positions

/-!
# The frame of every place from the joint values

The frame of every place is a function of the joint values and of the levels of two groups
(`frameOf`), so no type of a frame changes from step to step.

`valuesOf`: what a group holds of the joint values, by its levels. `holds_valuesOf`: it holds them
at its positions, where the levels are numbered as binding numbers them (`Numbered`). The rules are
those of the steps of no loop and no call, each with the part over the scope that it follows: a
computation of everyone (`follows_shared`), a value heard (`follows_hear`), a coin that the group
draws (`follows_draw`), a told check (`follows_check`) and a step of other roles (`follows_other`).
-/

namespace Demonstrandum.Source.Law

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept α : Type}

/-- The joint values that a group holds, by its levels, the latest first. -/
def valuesOf : List (Option Nat) → List α → List α
  | some _ :: levels, value :: joint => value :: valuesOf levels joint
  | none :: levels, _ :: joint => valuesOf levels joint
  | _, _ => []

/-- Levels as binding numbers them: the values that the group holds, counted from the oldest. -/
def Numbered : List (Option Nat) → Nat → Prop
  | [], depth => depth = 0
  | some level :: levels, depth => depth = level + 1 ∧ Numbered levels level
  | none :: levels, depth => Numbered levels depth

/-- **A group holds the joint values at its levels.** -/
theorem holds_valuesOf : ∀ (levels : List (Option Nat)) (depth : Nat) (joint : List α),
    Numbered levels depth → levels.length = joint.length →
      Holds ⟨levels, depth⟩ joint (valuesOf levels joint)
  | [], depth, [], numbered, _ => by
    cases numbered
    exact Holds.empty
  | some level :: levels, depth, value :: joint, numbered, long => by
    obtain ⟨rfl, rest⟩ := numbered
    exact (holds_valuesOf levels level joint rest (Nat.succ.inj long)).held value
  | none :: levels, depth, value :: joint, numbered, long =>
    (holds_valuesOf levels depth joint numbered (Nat.succ.inj long)).other value
  | [], _, _ :: _, _, long => by cases long
  | _ :: _, _, [], _, long => by cases long

/-- **The frame of a place over the joint values**: what each of two groups holds of them, and
what is kept. -/
def frameOf (group reader : List (Option Nat)) :
    Frame I Kept (List (Val I.carrier) × Kept) where
  live scope := valuesOf group scope.1
  shown scope := valuesOf reader scope.1
  kept scope := scope.2

/-- The part of a computation of everyone, over the scope: the value at once, put on the joint
values. -/
def sharedPart (gives : List (Val I.carrier) × Kept → Option (Val I.carrier)) :
    Part I Message (List (Val I.carrier) × Kept) (Val I.carrier × Kept)
      (List (Val I.carrier) × Kept) where
  hearing scope := givenHearing ((gives scope).map fun value => (value, scope.2))
  accepts scope given after := after = (given.1 :: scope.1, given.2)

/-- **A computation of everyone follows its part over the scope**, at the levels of the two
groups, whatever numbers the levels have. -/
theorem follows_shared (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (first second : Nat) (mine theirs : Action)
    (gives : List (Val I.carrier) × Kept → Option (Val I.carrier))
    (scope : List (Val I.carrier) × Kept)
    (lives : hearingOfBy I site.read (site.place.action site.indices (valuesOf group scope.1)
      mine) = givenHearing (gives scope))
    (shows : judgedBy I (site.keeping.answers scope.2)
      (actionMeaning site.bench site.indices (valuesOf reader scope.1) theirs) =
        OptionT.mk (some (gives scope))) :
    FollowsAt site (frameOf group reader) (frameOf (some first :: group) (some second :: reader))
      [.shared mine] [.shared theirs] (sharedPart gives)
      (fun scope given => (given.1 :: scope.1, given.2)) (fun _ _ => []) scope := by
  have base := FollowsAt.shared site (frameOf group reader) mine theirs gives scope lives shows
  unfold FollowsAt at base ⊢
  refine base.weaken ?_
  rintro held transcript ⟨same, reads⟩
  exact ⟨same, fun before after => (reads before after).congr
    (by simp [valuePart, sharedPart])⟩

/-- The part of a value that is heard or drawn, over the scope: the reading of its node, and the
value put on the joint values. -/
def heardPart (hearing : Kept → Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Kept)) :
    Part I Message (List (Val I.carrier) × Kept) (Val I.carrier × Kept)
      (List (Val I.carrier) × Kept) where
  hearing scope := hearing scope.2
  accepts scope heard after := after = (heard.1 :: scope.1, heard.2)

/-- **A value heard follows its part over the scope.** -/
theorem follows_hear (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (first second : Nat) (type : Ty) (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      Core.receive.key ⟨[], [type]⟩ = some operation) (scope : List (Val I.carrier) × Kept) :
    FollowsAt site (frameOf group reader) (frameOf (some first :: group) (some second :: reader))
      [.hear type] [.hear type]
      (heardPart fun kept => site.keeping.hearing kept (nodeHearing site.read operation))
      (fun scope heard => (heard.1 :: scope.1, heard.2)) (fun _ heard => [heard.1]) scope := by
  have base := FollowsAt.hear site (frameOf group reader) type operation stands scope
  unfold FollowsAt at base ⊢
  refine base.weaken ?_
  rintro held transcript ⟨same, reads⟩
  exact ⟨same, fun before after => (reads before after).congr
    (by simp [valuePart, heardPart])⟩

/-- **A coin that the group draws follows its part over the scope.** -/
theorem follows_draw (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (first second : Nat) (type : Ty) (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      Core.coin.key ⟨[], [type]⟩ = some operation) (scope : List (Val I.carrier) × Kept) :
    FollowsAt site (frameOf group reader) (frameOf (some first :: group) (some second :: reader))
      [.draw type] [.given type]
      (heardPart fun kept => site.keeping.hearing kept (nodeHearing site.read operation))
      (fun scope heard => (heard.1 :: scope.1, heard.2)) (fun _ heard => [heard.1]) scope := by
  have base := FollowsAt.draw site (frameOf group reader) type operation stands scope
  unfold FollowsAt at base ⊢
  refine base.weaken ?_
  rintro held transcript ⟨same, reads⟩
  exact ⟨same, fun before after => (reads before after).congr
    (by simp [valuePart, heardPart])⟩

/-- **A told check follows its part over the scope**: the frame is the one before it. -/
theorem follows_check (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (slot : Nat) (naturals : List Size) (mine theirs : List Nat)
    (holds : List (Val I.carrier) × Kept → Prop) (scope : List (Val I.carrier) × Kept)
    (judged : Judges (judgedBy I (site.keeping.answers scope.2)
        (callMeaning site.bench.environment site.bench.naturals site.indices
          (valuesOf reader scope.1) slot naturals theirs >>= checked)) (holds scope) ()) :
    FollowsAt site (frameOf group reader) (frameOf group reader) [.check slot naturals mine]
      [.check slot naturals theirs] (checkPart holds) (fun scope _ => scope) (fun _ _ => [])
      scope :=
  FollowsAt.check site (frameOf group reader) slot naturals mine theirs holds scope judged

/-- The part of a step in which neither group has a part: nothing is heard, and the joint values
grow by a value that neither holds. -/
def otherPart (value : Val I.carrier) :
    Part I Message (List (Val I.carrier) × Kept) Unit (List (Val I.carrier) × Kept) where
  hearing _ := .done ()
  accepts scope _ after := after = (value :: scope.1, scope.2)

/-- **A step of other roles follows a part that hears nothing**: no step of the group, none of
the reader, and both hold after it what they held, whatever the value is. -/
theorem follows_other (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (value : Val I.carrier) (scope : List (Val I.carrier) × Kept) :
    FollowsAt site (frameOf group reader) (frameOf (none :: group) (none :: reader)) [] []
      (otherPart value) (fun scope _ => (value :: scope.1, scope.2)) (fun _ _ => []) scope := by
  unfold FollowsAt
  simp only [Local.runs, hearingOfBy_pure, otherPart]
  refine .done ⟨rfl, fun before after => ?_⟩
  simp only [Local.decidesAll, List.append_nil]
  exact (judgedBy_pure _).symm ▸ Judges.pure _

end

end Demonstrandum.Source.Law
