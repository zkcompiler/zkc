module

public import Demonstrandum.Source.Compose
public import Demonstrandum.Source.Follows.Root
public import Demonstrandum.Source.Law.Whole.Meaning
public import Demonstrandum.Source.Round.Paired

/-!
# The interaction of a whole from a claim

`Whole.plain` is a whole as an interaction: it starts at the scope that the claim gives, and its
output is the joint value at a position of the end.

That the interaction of an export is inside it (`Whole.inside_start`) is proved from what a group
holds at the two ends of the body, which is here: at the start the claim and the witness of each of
its roles (`valuesOf_startOf`, `fits_start`), and at the end levels that are numbered, whatever the
nodes are (`Numbered.views`), with a frame that is stated at every scope, reached or not
(`filledFrame`).
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum
open Demonstrandum.Source.Round (startOf)

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-- **The interaction of a whole from a claim**, with nothing kept: the joint values at the start
are the claim and a value a role; it accepts where the whole holds, with the joint value at a
position as its output. -/
def Whole.plain (whole : Whole I Message Unit) (roles position : Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Told I Unit) (Val I.carrier)
    where
  hearing claim := whole ((claim :: List.replicate roles (.tuple [])).reverse, ())
  accepts _ told output := told.holds ∧ told.scope.1[position]? = some output

/-! ## Levels as binding numbers them -/

theorem Numbered.bind {names : GroupLevels} (numbered : Numbered names.levels names.depth) :
    ∀ held : Bool, Numbered (names.bind held).levels (names.bind held).depth
  | true => ⟨rfl, numbered⟩
  | false => numbered

/-- Levels stay numbered as values are bound. -/
theorem Numbered.bindAll {names : GroupLevels} (numbered : Numbered names.levels names.depth)
    (has : Nat → Bool) : ∀ bounds : List Bound,
      Numbered (names.bindAll has bounds).levels (names.bindAll has bounds).depth
  | [] => numbered
  | _ :: rest => (Numbered.bindAll numbered has rest).bind _

theorem bind_length (names : GroupLevels) (held : Bool) :
    (names.bind held).levels.length = names.levels.length + 1 := by
  cases held <;> rfl

/-- A level more for each value bound. -/
theorem bindAll_length (names : GroupLevels) (has : Nat → Bool) : ∀ bounds : List Bound,
    (names.bindAll has bounds).levels.length = names.levels.length + bounds.length
  | [] => rfl
  | bound :: rest => by
    show ((names.bindAll has rest).bind _).levels.length = _
    rw [bind_length, bindAll_length names has rest, List.length_cons, Nat.add_assoc]

/-- **The projection stands after what a node binds**, whatever the step is. -/
theorem view_after {has : Nat → Bool} {node : LayoutNode} {names after : GroupLevels}
    {steps : List Local} (viewed : node.view has names = .ok (steps, after)) :
    after = names.bindAll has node.binds := by
  obtain ⟨step, binds, wire, blocks⟩ := node
  cases step
  case loop =>
    rcases blocks with _ | ⟨_, _ | _⟩ <;> simp only [LayoutNode.view] at viewed <;>
      repeat (obtain ⟨_, _, viewed⟩ := Check.of_bind viewed)
    all_goals cases viewed
    rfl
  all_goals
    simp only [LayoutNode.view] at viewed
    (repeat' split at viewed) <;>
      (repeat (obtain ⟨_, _, viewed⟩ := Check.of_bind viewed)) <;> cases viewed <;> rfl

/-- **Levels stay numbered through the views of nodes.** -/
theorem Numbered.views {has : Nat → Bool} : ∀ {nodes : List LayoutNode}
    {names after : GroupLevels} {steps : List Local},
    LayoutNode.views has nodes names = .ok (steps, after) →
      Numbered names.levels names.depth → Numbered after.levels after.depth
  | [], _, _, _, viewed, numbered => by
    cases viewed
    exact numbered
  | node :: rest, names, _, _, viewed, numbered => by
    rw [LayoutNode.views] at viewed
    obtain ⟨⟨first, middle⟩, here, viewed⟩ := Check.of_bind viewed
    obtain ⟨⟨others, last⟩, later, viewed⟩ := Check.of_bind viewed
    cases viewed
    refine Numbered.views later ?_
    rw [view_after here]
    exact numbered.bindAll has _

/-! ## What a group holds at its positions -/

variable {α : Type}

/-- A position that the group has of a value is one of its values. -/
theorem Holds.below {names : GroupLevels} {joint held : List α} (holds : Holds names joint held)
    {position renamed : Nat} (found : names.position position = .ok renamed) :
    renamed < held.length := by
  unfold GroupLevels.position at found
  split at found
  · next level stands =>
    cases found
    have below := (holds.2 position level stands).1
    rw [holds.1]
    omega
  · cases found

/-- **What a group of roles holds at the start of a description**: the claim, which is the oldest
value and everyone's, and a value of each bound before it that a role of the group holds. -/
theorem valuesOf_start (has : Nat → Bool) (type : Ty) (claim other : α) :
    ∀ bounds : List Bound,
      valuesOf (GroupLevels.bindAll ⟨[], 0⟩ has (bounds ++ [⟨.everyone, type⟩])).levels
          (List.replicate bounds.length other ++ [claim]) =
        List.replicate (bounds.filter (·.holders.heldBy has)).length other ++ [claim]
  | [] => rfl
  | bound :: rest => by
    have others := valuesOf_start has type claim other rest
    show valuesOf ((GroupLevels.bindAll ⟨[], 0⟩ has (rest ++ [⟨.everyone, type⟩])).bind
      (bound.holders.heldBy has)).levels (other :: (List.replicate rest.length other ++ [claim])) =
        _
    cases held : bound.holders.heldBy has <;>
      simp [GroupLevels.bind, valuesOf, others, held, List.replicate_succ]

/-- The witnesses that a group holds at the start are as many as its roles. -/
theorem held_witnesses (signature : DescriptionSignature) (has : Nat → Bool) :
    (((signature.roles.zipIdx.map fun (entry, role) =>
        (⟨.roles [role], entry.witness⟩ : Bound)).reverse.filter
      (·.holders.heldBy has)).length) =
      ((List.range signature.roles.length).filter has).length := by
  have counted := zipIdx_filter_length has signature.roles 0
  rw [← List.range_eq_range'] at counted
  rw [← counted, List.filter_reverse, List.length_reverse, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun entry _ => ?_)
  simp [Holders.heldBy]

/-! ## The scope at the start -/

/-- The joint values at the start: the claim and a value a role. -/
abbrev startScope (roles : Nat) (claim : Val I.carrier) : List (Val I.carrier) :=
  (claim :: List.replicate roles (.tuple [])).reverse

/-- **What a group holds at the start**: the claim, and the witness of each of its roles. -/
theorem valuesOf_startOf (signature : DescriptionSignature) (has : Nat → Bool)
    (claim : Val I.carrier) :
    valuesOf (GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature)).levels
        (startScope signature.roles.length claim) =
      (claim :: List.replicate ((List.range signature.roles.length).filter has).length
        (.tuple [])).reverse := by
  have at_start := valuesOf_start has signature.claim claim (.tuple [])
    (signature.roles.zipIdx.map fun (entry, role) =>
      (⟨.roles [role], entry.witness⟩ : Bound)).reverse
  rw [held_witnesses] at at_start
  simpa [startOf, startScope] using at_start

/-- **The two groups stand at the start.** -/
theorem fits_start (signature : DescriptionSignature) (has reader : Nat → Bool)
    (claim : Val I.carrier) :
    Fits (GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature))
      (GroupLevels.bindAll ⟨[], 0⟩ reader (startOf signature))
      ((startScope signature.roles.length claim, ()) : Scope I Unit) := by
  have empty : Numbered (⟨[], 0⟩ : GroupLevels).levels (⟨[], 0⟩ : GroupLevels).depth := rfl
  refine ⟨empty.bindAll _ _, ?_, empty.bindAll _ _, ?_⟩ <;>
    simp [bindAll_length, startOf, startScope]

/-! ## The frame at the end

The close of a view asks what each group holds at every frame after, not only at the frames that
are reached. So the frame at the end reads the joint values made as many as the levels. -/

/-- Joint values made as many as a number. -/
def filled (count : Nat) (joint : List (Val I.carrier)) : List (Val I.carrier) :=
  (joint ++ List.replicate count (Val.tuple [])).take count

theorem filled_length (count : Nat) (joint : List (Val I.carrier)) :
    (filled count joint).length = count := by
  simp [filled]

/-- Values that are as many stay. -/
theorem filled_same {count : Nat} {joint : List (Val I.carrier)} (long : count = joint.length) :
    filled count joint = joint := by
  subst long
  simp [filled]

/-- The frame of a place over joint values that are made as many as the levels. -/
def filledFrame (group reader : List (Option Nat)) : Frame I Unit (Scope I Unit) where
  live scope := valuesOf group (filled group.length scope.1)
  shown scope := valuesOf reader (filled reader.length scope.1)
  kept scope := scope.2

/-- **A group holds the filled joint values at its levels**, whatever the scope is. -/
theorem holds_filled {names : GroupLevels} (numbered : Numbered names.levels names.depth)
    (joint : List (Val I.carrier)) :
    Holds names (filled names.levels.length joint)
      (valuesOf names.levels (filled names.levels.length joint)) :=
  holds_valuesOf _ _ _ numbered (filled_length _ _).symm

/-- The value at a position that a group has. -/
theorem filled_at {names : GroupLevels} (numbered : Numbered names.levels names.depth)
    {position renamed : Nat} (found : names.position position = .ok renamed)
    (joint : List (Val I.carrier)) :
    (valuesOf names.levels (filled names.levels.length joint))[renamed]? =
      some ((filled names.levels.length joint)[position]?.getD (.tuple [])) := by
  have holds := holds_filled numbered joint
  have inside := List.getElem?_eq_getElem (holds.below found)
  have same := holds.along position renamed found
  rw [inside] at same
  rw [inside, ← same]
  rfl

/-! ## The root -/

/-- A whole from a claim, as a part whose frames after are scopes. -/
def Whole.fromClaim (whole : Whole I Message Unit) (roles : Nat) :
    Part I Message (Val I.carrier × Unit) (Told I Unit) (Scope I Unit) where
  hearing claim := whole (startScope roles claim.1, ())
  accepts _ told after := after = told.scope ∧ told.holds

/-- The frame of the claim: the verifiers hold it under an empty witness each, the reader holds it
alone. -/
def claimFrame (verifiers : List Nat) : Frame I Unit (Val I.carrier × Unit) where
  live claim := (claim.1 :: verifiers.map fun _ => .tuple []).reverse
  shown claim := [claim.1]
  kept claim := claim.2

end

end Demonstrandum.Source.Law
