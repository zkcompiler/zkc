module

public import Demonstrandum.Source.Compose
public import Demonstrandum.Source.Follows.Root
public import Demonstrandum.Source.Law.Whole.Meaning
public import Demonstrandum.Source.Round.Paired
import Demonstrandum.Source.Follows.Fixed
import Demonstrandum.Source.Law.Whole.Transfer

/-!
# An export's interaction is inside the whole of its body

`Whole.inside_plain`: the interaction of an export is inside the whole of its body from the claim,
where the steps of the two views of the body follow the whole. Nothing is asked of the layout but
that typing gives it. What the scope at the start holds is read from typing
(`Demonstrandum.Source.Round.layout_root`), and that the levels are numbered at the end is read from
the views (`Numbered.views`).
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum
open Demonstrandum.Source.Round (startOf layout_root view_root marked_ok
  filter_verifiers)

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
      repeat (obtain ⟨_, _, viewed⟩ := ok_of_bind viewed)
    all_goals cases viewed
    rfl
  all_goals
    simp only [LayoutNode.view] at viewed
    (repeat' split at viewed) <;>
      (repeat (obtain ⟨_, _, viewed⟩ := ok_of_bind viewed)) <;> cases viewed <;> rfl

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
    obtain ⟨⟨first, middle⟩, here, viewed⟩ := ok_of_bind viewed
    obtain ⟨⟨others, last⟩, later, viewed⟩ := ok_of_bind viewed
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

/-- **The interaction of an export is inside the whole of its body**, where the steps of the two
views of the body follow the whole from every scope at which the two groups stand, and the groups
stand at every end. -/
theorem Whole.inside_plain (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    {exported : Exported v} {sizes : List Nat} {layout : Layout}
    (laid : exported.description.source.layout = .ok layout)
    (runs : runsAt v exported.description exported.description.source.signature.verifiers
      (sizes.length + exported.description.source.signature.roles.length)
      (exported.description.source.signature.verifiers.length + 1) = true)
    {nodes : List LayoutNode} {position : Nat} {others : List Nat}
    (shape : layout.body = .mk nodes (position :: others))
    {group reader : View}
    (grouped : layout.view exported.description.source.signature.verifiers = .ok group)
    (decided : layout.view [] = .ok reader)
    (whole : Whole I Message Unit)
    (body : ∀ (steps readerSteps : List Local) (last readerLast : GroupLevels),
      LayoutNode.views exported.description.source.signature.verifiers.contains nodes
          (GroupLevels.bindAll ⟨[], 0⟩ exported.description.source.signature.verifiers.contains
            layout.start) = .ok (steps, last) →
      LayoutNode.views (fun _ => false) nodes
          (GroupLevels.bindAll ⟨[], 0⟩ (fun _ => false) layout.start) =
            .ok (readerSteps, readerLast) →
      ∀ scope : Scope I Unit,
        Fits (GroupLevels.bindAll ⟨[], 0⟩ exported.description.source.signature.verifiers.contains
            layout.start) (GroupLevels.bindAll ⟨[], 0⟩ (fun _ => false) layout.start) scope →
        Follows (siteOf I read (fixedAnswers Message answers) exported.description sizes)
            (GroupLevels.bindAll ⟨[], 0⟩ exported.description.source.signature.verifiers.contains
              layout.start).levels
            (GroupLevels.bindAll ⟨[], 0⟩ (fun _ => false) layout.start).levels last.levels
            readerLast.levels steps readerSteps whole scope ∧
          ∀ path told, (whole scope).advance path = some (.done told) →
            Fits last readerLast told.scope) :
    (exported.interaction I read answers sizes).Inside
      (Whole.plain whole exported.description.source.signature.roles.length position) := by
  -- The two views of the description, and what each says of the nodes and of the results.
  have groupView : exported.description.source.view
      exported.description.source.signature.verifiers = .ok group := by
    simp only [Description.view, laid]
    exact grouped
  have readerView : exported.description.source.view [] = .ok reader := by
    simp only [Description.view, laid]
    exact decided
  obtain ⟨_, _, _, _, _, -, rfl, -, -⟩ := layout_root laid
  cases shape
  obtain ⟨last, own, kept, stepsViewed, results, ownAt, keptAt⟩ := view_root grouped
  obtain ⟨readerLast, shown, more, readerViewed, readerResults, shownAt, -⟩ := view_root decided
  have none : ([] : List Nat).contains = fun _ => false := rfl
  rw [none] at readerViewed
  -- The levels of the two groups at the end are numbered, whether or not an end is reached.
  have empty : Numbered (⟨[], 0⟩ : GroupLevels).levels (⟨[], 0⟩ : GroupLevels).depth := rfl
  have numbered := Numbered.views stepsViewed (empty.bindAll _ _)
  have readerNumbered := Numbered.views readerViewed (empty.bindAll _ _)
  intro claim
  -- The body from the claim.
  obtain ⟨follows, ends⟩ := body _ _ _ _ stepsViewed readerViewed
    (startScope exported.description.source.signature.roles.length claim, ())
    (fits_start _ _ _ claim)
  have fromClaim : FollowsAt
      (siteOf I read (fixedAnswers Message answers) exported.description sizes)
      (claimFrame exported.description.source.signature.verifiers)
      (filledFrame last.levels readerLast.levels) group.body.steps reader.body.steps
      (whole.fromClaim exported.description.source.signature.roles.length)
      (fun _ told => told.scope) (fun _ told => told.wire) (claim, ()) := by
    refine FollowsAt.along follows _ _ _ _ _ _ ?_ ?_ rfl ?_
    · simp only [frameOf, claimFrame]
      rw [valuesOf_startOf, filter_verifiers, List.map_const']
    · simp only [frameOf, claimFrame]
      rw [valuesOf_startOf]
      simp
    · refine (Hearing.InStep.refl _).reached.weaken ?_
      rintro told _ ⟨rfl, path, reached, -⟩
      obtain ⟨-, long, -, readerLong⟩ := ends path told reached
      refine ⟨?_, ?_, rfl, rfl, Iff.rfl⟩
      · simp only [frameOf, filledFrame, filled_same long]
      · simp only [frameOf, filledFrame, filled_same readerLong]
  -- The close of the views, at every frame after.
  have root := FollowsAt.exported (exported := exported) (sizes := sizes) groupView readerView
    runs fromClaim rfl rfl rfl results
    (output := fun after => (filled last.levels.length after.1)[position]?.getD (.tuple []))
    (kept := fun after =>
      (valuesAt (valuesOf last.levels (filled last.levels.length after.1)) kept).getD [])
    (fun after => filled_at numbered ownAt after.1)
    (fun after => by
      obtain ⟨found, same⟩ := valuesAt_inside
        (values := valuesOf last.levels (filled last.levels.length after.1)) kept
        fun renamed member => by
          obtain ⟨joint, stands⟩ := (marked_ok _ _ keptAt).2 renamed member
          exact (holds_filled numbered after.1).below stands
      simp only [filledFrame, same, Option.getD_some])
    readerResults
    (gives := fun after =>
      (filled readerLast.levels.length after.1)[position]?.getD (.tuple []))
    (fun after => filled_at readerNumbered shownAt after.1)
  have agreed := (Exported.detailedAt_agreeAt (next := fun _ (told : Told I Unit) => told.scope)
    (givesAt := fun after : Scope I Unit =>
      (filled readerLast.levels.length after.1)[position]?.getD (.tuple []))
    (keepsAt := fun _ => ()) (fun _ _ _ => rfl) root).unkept
  -- What the closed part accepts, the whole accepts from the claim.
  refine ((Exported.interaction_agree_detailed read answers exported sizes).1 claim).trans
    (((Exported.agree_fixed read answers exported sizes).1 claim).trans (agreed.1.trans ?_))
  refine Hearing.InStep.weaken (Hearing.InStep.refl
    (whole (startScope exported.description.source.signature.roles.length claim, ()))).reached ?_
  rintro told _ ⟨rfl, path, reached, -⟩ output ⟨after, ⟨⟨-, holds⟩, same⟩, gave⟩
  obtain ⟨-, -, -, readerLong⟩ := ends path told reached
  refine ⟨holds, ?_⟩
  have value := filled_at readerNumbered shownAt told.scope.1
  have along := (holds_filled readerNumbered told.scope.1).along position shown shownAt
  rw [value, filled_same readerLong] at along
  refine along.symm.trans (congrArg some ?_)
  simp only [gave, same, filled_same readerLong]

end

end Demonstrandum.Source.Law
