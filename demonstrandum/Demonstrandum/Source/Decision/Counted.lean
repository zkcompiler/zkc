module

public import Demonstrandum.Source.Program.Typed

/-!
# What a block of a view yields

A branch of a local description names the types of the results that its group holds, and each
arm yields values at positions; a loop names the values that it carries, and its body yields
their next values. The code packs what a block yields into a tuple and takes as many parts off
it as the step names, and the decision fold passes the yielded values on as they are. The two
agree where a block yields as many values as its step names (`StepCounted`), and the projection
gives this of every view: it marks the results that the group holds, keeps the types at those
marks and yields the positions at the same marks (`view_counted`). Typing is not asked.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

/-! ## The predicate -/

mutual

/-- A local step whose blocks yield as many values as the step names: each arm of a branch as
many as the branch has results, and the body of a loop as many as the loop carries. -/
def StepCounted : Local → Prop
  | .branch _ _ _ results arms => ArmsCounted results.length arms
  | .loop _ carried _ (.mk steps positions) =>
    positions.length = carried.length ∧ StepsCounted steps
  | _ => True
termination_by structural step => step

/-- Local steps that are each counted. -/
def StepsCounted : List Local → Prop
  | [] => True
  | step :: rest => StepCounted step ∧ StepsCounted rest
termination_by structural steps => steps

/-- Arms that each yield `count` values, of counted steps. -/
def ArmsCounted (count : Nat) : List LocalBlock → Prop
  | [] => True
  | .mk steps positions :: rest =>
    positions.length = count ∧ StepsCounted steps ∧ ArmsCounted count rest
termination_by structural blocks => blocks

end

theorem stepsCounted_nil : StepsCounted [] := by
  rw [StepsCounted]
  trivial

theorem stepsCounted_single {step : Local} (counted : StepCounted step) :
    StepsCounted [step] := by
  rw [StepsCounted, StepsCounted]
  exact ⟨counted, trivial⟩

theorem stepsCounted_append : (first second : List Local) →
    StepsCounted first → StepsCounted second → StepsCounted (first ++ second)
  | [], _, _, counted => counted
  | step :: rest, second, here, counted => by
    rw [StepsCounted] at here
    rw [List.cons_append, StepsCounted]
    exact ⟨here.1, stepsCounted_append rest second here.2 counted⟩

/-! ## The projection -/

/-- The positions at the marks are as many as the marks that hold. -/
theorem marked_length (names : GroupLevels) : (marks : List Bool) → (joint found : List Nat) →
    names.marked marks joint = .ok found → found.length = (marks.filter id).length
  | [], [], found, marked => by
    cases marked
    rfl
  | [], _ :: _, _, marked => by cases marked
  | true :: marks, [], _, marked => by cases marked
  | false :: marks, [], _, marked => by cases marked
  | true :: marks, value :: rest, found, marked => by
    rw [GroupLevels.marked] at marked
    obtain ⟨first, _, marked⟩ := Check.of_bind marked
    obtain ⟨others, restMarked, final⟩ := Check.of_bind marked
    cases final
    simp [marked_length names marks rest others restMarked]
  | false :: marks, value :: rest, found, marked => by
    rw [GroupLevels.marked] at marked
    simpa using marked_length names marks rest found marked

/-- The marks of values that hold are as many as the values at which they hold. -/
theorem marks_length {α : Type} (holds : α → Bool) (values : List α) :
    ((values.map holds).filter id).length = (values.filter holds).length := by
  induction values with
  | nil => rfl
  | cons value rest step =>
    cases held : holds value <;> simp [held, step]

/-- The view of a block yields as many values as its marks that hold. -/
theorem blockView_length {has : Nat → Bool} {marks : List Bool} {nodes : List LayoutNode}
    {positions : List Nat} {names : GroupLevels} {steps : List Local} {results : List Nat}
    (viewed : LayoutBlock.view has marks (.mk nodes positions) names = .ok (.mk steps results)) :
    results.length = (marks.filter id).length := by
  rw [LayoutBlock.view] at viewed
  obtain ⟨⟨_, last⟩, _, viewed⟩ := Check.of_bind viewed
  obtain ⟨found, marked, final⟩ := Check.of_bind viewed
  cases final
  exact marked_length last marks positions _ marked

mutual

/-- **The local steps of a node are counted.** -/
theorem nodeView_counted (has : Nat → Bool) :
    (node : LayoutNode) → ∀ (names : GroupLevels) (steps : List Local) (after : GroupLevels),
      node.view has names = .ok (steps, after) → StepsCounted steps
  | .node (.branch roles form subject results _) binds _ blocks, names, steps, after, viewed => by
    simp only [LayoutNode.view] at viewed
    split at viewed
    · obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
      obtain ⟨arms, armsViewed, final⟩ := Check.of_bind viewed
      cases final
      refine stepsCounted_single ?_
      rw [StepCounted, List.length_map, ← marks_length]
      exact blockViews_counted has _ blocks _ arms armsViewed
    · cases viewed
      exact stepsCounted_nil
  | .node (.loop bound carried over _) binds _ [.mk inner yielded], names, steps, after,
      viewed => by
    simp only [LayoutNode.view] at viewed
    obtain ⟨initial, placed, viewed⟩ := Check.of_bind viewed
    obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
    obtain ⟨block, blockViewed, final⟩ := Check.of_bind viewed
    cases final
    obtain ⟨mine, _, results, bodyViewed, rfl⟩ := blockView_ok blockViewed
    refine stepsCounted_single ?_
    rw [StepCounted]
    refine ⟨?_, nodeViews_counted has _ _ mine _ bodyViewed⟩
    rw [blockView_length blockViewed, marks_length, List.length_zip, List.length_map,
      ← (List.mapM_eq_ok_iff_forall₂.mp placed).length_eq, Nat.min_self]
  | .node (.loop _ _ _ _) _ _ [], _, _, _, viewed => by
    simp only [LayoutNode.view] at viewed
    cases viewed
  | .node (.loop _ _ _ _) _ _ (_ :: _ :: _), _, _, _, viewed => by
    simp only [LayoutNode.view] at viewed
    cases viewed
  | .node (.own _ _) _ _ _, _, _, _, viewed | .node (.perform _ _ _ _ _) _ _ _, _, _, _, viewed
  | .node (.shared _) _ _ _, _, _, _, viewed | .node (.send _ _ _) _ _ _, _, _, _, viewed
  | .node (.sendTo _ _ _ _) _ _ _, _, _, _, viewed
  | .node (.sendOracle _ _ _ _) _ _ _, _, _, _, viewed
  | .node (.coin _ _) _ _ _, _, _, _, viewed | .node (.tell _ _ _) _ _ _, _, _, _, viewed
  | .node (.invoke _ _ _ _ _ _ _ _) _ _ _, _, _, _, viewed => by
    simp only [LayoutNode.view] at viewed
    repeat' split at viewed
    all_goals first
      | (cases viewed; simp [StepsCounted, StepCounted])
      | (obtain ⟨_, _, final⟩ := Check.of_bind viewed
         cases final
         simp [StepsCounted, StepCounted])
      | (obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
         obtain ⟨_, _, final⟩ := Check.of_bind viewed
         cases final
         simp [StepsCounted, StepCounted])
termination_by structural node => node

/-- The local steps of nodes are counted. -/
theorem nodeViews_counted (has : Nat → Bool) :
    (nodes : List LayoutNode) → ∀ (names : GroupLevels) (steps : List Local)
      (after : GroupLevels), LayoutNode.views has nodes names = .ok (steps, after) →
      StepsCounted steps
  | [], _, _, _, viewed => by
    simp only [LayoutNode.views, pure, Except.pure] at viewed
    cases viewed
    exact stepsCounted_nil
  | node :: rest, names, steps, after, viewed => by
    simp only [LayoutNode.views] at viewed
    obtain ⟨⟨first, middle⟩, nodeViewed, viewed⟩ := Check.of_bind viewed
    obtain ⟨⟨others, last⟩, restViewed, final⟩ := Check.of_bind viewed
    cases final
    exact stepsCounted_append first others (nodeView_counted has node names first middle nodeViewed)
      (nodeViews_counted has rest middle others last restViewed)
termination_by structural nodes => nodes

/-- The views of the arms of a branch each yield as many values as the marks that hold. -/
theorem blockViews_counted (has : Nat → Bool) (marks : List Bool) :
    (blocks : List LayoutBlock) → ∀ (names : GroupLevels) (arms : List LocalBlock),
      LayoutBlock.views has marks names blocks = .ok arms →
      ArmsCounted (marks.filter id).length arms
  | [], _, _, viewed => by
    simp only [LayoutBlock.views, pure, Except.pure] at viewed
    cases viewed
    rw [ArmsCounted]
    trivial
  | .mk nodes positions :: rest, names, arms, viewed => by
    simp only [LayoutBlock.views] at viewed
    obtain ⟨block, blockViewed, viewed⟩ := Check.of_bind viewed
    obtain ⟨later, restViewed, final⟩ := Check.of_bind viewed
    cases final
    obtain ⟨steps, _, results, bodyViewed, rfl⟩ := blockView_ok blockViewed
    rw [ArmsCounted]
    exact ⟨blockView_length blockViewed, nodeViews_counted has nodes names steps _ bodyViewed,
      blockViews_counted has marks rest names later restViewed⟩
termination_by structural blocks => blocks

end

/-- **The view of a group is counted**: every block of it yields as many values as its step
names. -/
theorem view_counted {d : Description} {group : List Nat} {view : View}
    (viewed : d.view group = .ok view) : StepsCounted view.body.steps := by
  unfold Description.view at viewed
  obtain ⟨layout, _, viewed⟩ := Check.of_bind viewed
  unfold Layout.view at viewed
  obtain ⟨block, blockViewed, rfl⟩ := Except.map_eq_ok.mp viewed
  cases body : layout.body with
  | mk nodes positions =>
    rw [body] at blockViewed
    obtain ⟨mine, _, _, bodyViewed, rfl⟩ := blockView_ok blockViewed
    exact nodeViews_counted group.contains nodes _ mine _ bodyViewed

end

end Demonstrandum.Source
