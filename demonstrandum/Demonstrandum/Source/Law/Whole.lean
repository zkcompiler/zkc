module

public import Demonstrandum.Source.Law.Whole.Frames
import Demonstrandum.Source.Law.Whole.Transfer
import Demonstrandum.Theory.Interaction.Through

/-!
# The joint meaning of nodes over one scope

A description is run by groups of roles, and each group holds some of the values and not others. The
scope (`Scope`) has all of them, the latest first, with what is kept of the messages heard. A whole
(`Whole`) is the meaning of steps over it: from the scope before, a hearing that ends with the scope
after, whether the checks on the way hold, and what went on the wire (`Told`). No type of it depends
on the node, on the naturals or on the round.

`Follows` says that the steps of a group and of the reader, who is no role, follow a whole between
the levels at which the two hold the values. Here are the wholes of the leaves, each with its rule
(`follows_shared_whole`, `follows_hear_whole`, `follows_draw_whole`, `follows_check_whole`,
`follows_other_whole`), and one whole after another (`Whole.andThen`, `Follows.andThen`).
-/

namespace Demonstrandum.Source.Law

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- The joint values, the latest first, and what is kept. -/
abbrev Scope (I : Interpretation vocabulary) (Kept : Type) := List (Val I.carrier) × Kept

/-- What a whole ends with: the scope after, whether its checks hold, and its fields on the
wire. -/
structure Told (I : Interpretation vocabulary) (Kept : Type) where
  scope : Scope I Kept
  holds : Prop
  wire : List (Val I.carrier)

/-- The joint meaning of steps over the scope. -/
abbrev Whole (I : Interpretation vocabulary) (Message Kept : Type) :=
  Scope I Kept → Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Told I Kept)

/-- A whole as a part: accepted where its checks hold, and the frame after is its scope. -/
def Whole.part (whole : Whole I Message Kept) :
    Part I Message (Scope I Kept) (Told I Kept) (Scope I Kept) where
  hearing := whole
  accepts _ told after := after = told.scope ∧ told.holds

/-- **Steps follow a whole** between the levels of the two groups before and after. -/
def Follows (site : Site I Inner Message Kept) (group reader after readerAfter : List (Option Nat))
    (steps readerSteps : List Local) (whole : Whole I Message Kept) (scope : Scope I Kept) : Prop :=
  FollowsAt site (frameOf group reader) (frameOf after readerAfter) steps readerSteps whole.part
    (fun _ told => told.scope) (fun _ told => told.wire) scope

/-- A value put on the joint values. -/
def pushed (scope : Scope I Kept) (heard : Val I.carrier × Kept) : Scope I Kept :=
  (heard.1 :: scope.1, heard.2)

/-! ## The leaves -/

/-- A computation of everyone. -/
def sharedWhole (gives : Scope I Kept → Option (Val I.carrier)) : Whole I Message Kept :=
  fun scope => givenHearing ((gives scope).map fun value => ⟨(value :: scope.1, scope.2), True, []⟩)

theorem follows_shared_whole (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (first second : Nat) (mine theirs : Action)
    (gives : Scope I Kept → Option (Val I.carrier)) (scope : Scope I Kept)
    (lives : hearingOfBy I site.read (site.place.action site.indices (valuesOf group scope.1)
      mine) = givenHearing (gives scope))
    (shows : judgedBy I (site.keeping.answers scope.2)
      (actionMeaning site.bench site.indices (valuesOf reader scope.1) theirs) =
        OptionT.mk (some (gives scope))) :
    Follows site group reader (some first :: group) (some second :: reader)
      [.shared mine] [.shared theirs] (sharedWhole gives) scope := by
  refine FollowsAt.transfer
    (follows_shared site group reader first second mine theirs gives scope lives shows)
    _ _ _ scope (fun given => ⟨pushed scope given, True, []⟩) _ _ rfl rfl rfl ?_ ?_
  · simp only [Whole.part, sharedWhole, sharedPart]
    cases gives scope <;> rfl
  · intro path given _
    exact ⟨rfl, rfl, rfl, rfl, by simp [Whole.part, sharedPart, pushed]⟩

/-- A value heard or drawn. -/
def heardWhole (hearing : Kept → Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Kept)) : Whole I Message Kept :=
  fun scope => (hearing scope.2).map fun heard => ⟨pushed scope heard, True, [heard.1]⟩

theorem follows_hear_whole (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (first second : Nat) (type : Ty) (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      Core.receive.key ⟨[], [type]⟩ = some operation) (scope : Scope I Kept) :
    Follows site group reader (some first :: group) (some second :: reader) [.hear type]
      [.hear type]
      (heardWhole fun kept => site.keeping.hearing kept (nodeHearing site.read operation))
      scope := by
  refine FollowsAt.transfer
    (follows_hear site group reader first second type operation stands scope)
    _ _ _ scope (fun heard => ⟨pushed scope heard, True, [heard.1]⟩) _ _ rfl rfl rfl rfl ?_
  intro path heard _
  exact ⟨rfl, rfl, rfl, rfl, by simp [Whole.part, heardPart, pushed]⟩

theorem follows_draw_whole (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (first second : Nat) (type : Ty) (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals site.indices
      Core.coin.key ⟨[], [type]⟩ = some operation) (scope : Scope I Kept) :
    Follows site group reader (some first :: group) (some second :: reader) [.draw type]
      [.given type]
      (heardWhole fun kept => site.keeping.hearing kept (nodeHearing site.read operation))
      scope := by
  refine FollowsAt.transfer
    (follows_draw site group reader first second type operation stands scope)
    _ _ _ scope (fun heard => ⟨pushed scope heard, True, [heard.1]⟩) _ _ rfl rfl rfl rfl ?_
  intro path heard _
  exact ⟨rfl, rfl, rfl, rfl, by simp [Whole.part, heardPart, pushed]⟩

/-- A told check. -/
def checkWhole (holds : Scope I Kept → Prop) : Whole I Message Kept :=
  fun scope => .done ⟨scope, holds scope, []⟩

theorem follows_check_whole (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (slot : Nat) (naturals : List Size) (mine theirs : List Nat)
    (holds : Scope I Kept → Prop) (scope : Scope I Kept)
    (judged : Judges (judgedBy I (site.keeping.answers scope.2)
        (callMeaning site.bench.environment site.bench.naturals site.indices
          (valuesOf reader scope.1) slot naturals theirs >>= checked)) (holds scope) ()) :
    Follows site group reader group reader [.check slot naturals mine]
      [.check slot naturals theirs] (checkWhole holds) scope := by
  refine FollowsAt.transfer
    (follows_check site group reader slot naturals mine theirs holds scope judged)
    _ _ _ scope (fun _ => ⟨scope, holds scope, []⟩) _ _ rfl rfl rfl rfl ?_
  intro path given _
  exact ⟨rfl, rfl, rfl, rfl, by simp [Whole.part, checkPart]⟩

/-- A step in which neither group has a part. -/
def otherWhole (value : Val I.carrier) : Whole I Message Kept :=
  fun scope => .done ⟨(value :: scope.1, scope.2), True, []⟩

theorem follows_other_whole (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (value : Val I.carrier) (scope : Scope I Kept) :
    Follows site group reader (none :: group) (none :: reader) [] [] (otherWhole value) scope := by
  refine FollowsAt.transfer (follows_other site group reader value scope)
    _ _ _ scope (fun _ => ⟨(value :: scope.1, scope.2), True, []⟩) _ _ rfl rfl rfl rfl ?_
  intro path given _
  exact ⟨rfl, rfl, rfl, rfl, by simp [Whole.part, otherPart]⟩

/-! ## One whole after another -/

/-- A whole, and then another from the scope after it: both checks, and both wires in turn. -/
def Whole.andThen (first second : Whole I Message Kept) : Whole I Message Kept :=
  fun scope => (first scope).bind fun told =>
    (second told.scope).map fun last =>
      ⟨last.scope, told.holds ∧ last.holds, told.wire ++ last.wire⟩

theorem Follows.andThen {site : Site I Inner Message Kept}
    {group reader middle readerMiddle after readerAfter : List (Option Nat)}
    {steps readerSteps others readers : List Local} {first second : Whole I Message Kept}
    {scope : Scope I Kept}
    (left : Follows site group reader middle readerMiddle steps readerSteps first scope)
    (right : ∀ path told, (first scope).advance path = some (.done told) →
      Follows site middle readerMiddle after readerAfter others readers second told.scope) :
    Follows site group reader after readerAfter (steps ++ others) (readerSteps ++ readers)
      (first.andThen second) scope := by
  refine FollowsAt.transfer (FollowsAt.seq left right) _ _ _ scope
    (fun told => ⟨told.2.scope, told.1.holds ∧ told.2.holds, told.1.wire ++ told.2.wire⟩)
    _ _ rfl rfl rfl ?_ ?_
  · simp only [Whole.part, Whole.andThen, Interaction.seq]
    rw [Hearing.map_bind]
    refine congrArg _ (funext fun told => ?_)
    rw [Hearing.map_map]
    rfl
  · intro path told _
    exact ⟨rfl, rfl, rfl, rfl, by simp [Whole.part, Interaction.seq]⟩

end

end Demonstrandum.Source.Law
