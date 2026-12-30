module

public import Demonstrandum.Source.Law.Whole.Meaning
public import Demonstrandum.Source.Law.Whole.Positions
public import Demonstrandum.Source.Round
public import Demonstrandum.Source.Ties
public import Demonstrandum.Theory.Compose.Seq

/-!
# The other straight nodes, and nodes in turn, follow the joint meaning

The straight nodes beside a coin and a told check: a public send of a role outside the group, a step
of a role outside the group, a computation of everyone; and nodes in turn.

`follows_send`, `follows_own`, `follows_perform`, `follows_shared_node` and `follows_all` have one
conclusion: the two views follow the joint meaning, and the two groups stand at every scope that a
path reaches. Beside them: `follows_send_always` (the node need not stand), `follows_shared_iff` (no
weaker condition on a computation does), `follows_shared_quiet` (the condition as a check of the
text gives it) and `follows_all_reached` (each node owed at the scopes alone that the nodes before
it reach).
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-! ## Ends of a hearing -/

section Ends

variable {CoinType : Type} [DecidableEq CoinType] {Coin : CoinType → Type} {α β : Type}

/-- An end of a hearing through a function is the function of an end. -/
theorem end_of_map {hearing : Hearing Message CoinType Coin α} {change : α → β}
    {path : Path Message CoinType Coin} {last : β}
    (reached : (hearing.map change).advance path = some (.done last)) :
    ∃ value, hearing.advance path = some (.done value) ∧ change value = last := by
  rw [Hearing.advance_map] at reached
  cases found : hearing.advance path with
  | none => simp [found] at reached
  | some rest =>
    rw [found] at reached
    cases rest with
    | done value => exact ⟨value, rfl, by simpa [Hearing.map] using reached⟩
    | reject => simp [Hearing.map] at reached
    | hear _ => simp [Hearing.map] at reached
    | coin _ _ => simp [Hearing.map] at reached

/-- **An end of a hearing and then another** is an end of the first, and an end of the second from
the value there. -/
theorem end_of_bind {hearing : Hearing Message CoinType Coin α}
    {next : α → Hearing Message CoinType Coin β} {path : Path Message CoinType Coin} {last : β}
    (reached : (hearing.bind next).advance path = some (.done last)) :
    ∃ front rest value, path = front ++ rest ∧ hearing.advance front = some (.done value) ∧
      (next value).advance rest = some (.done last) := by
  cases found : hearing.seam path with
  | some cut =>
    obtain ⟨front, value, rest⟩ := cut
    obtain ⟨joined, first⟩ := Hearing.seam_eq_some.mp found
    rw [Hearing.advance_bind_of_seam hearing next found] at reached
    exact ⟨front, rest, value, joined, first, reached⟩
  | none =>
    rw [Hearing.advance_bind_of_seam_none hearing next found] at reached
    cases here : hearing.advance path with
    | none => simp [here] at reached
    | some rest =>
      rw [here] at reached
      cases rest with
      | done value => rw [Hearing.seam_of_advance here] at found; cases found
      | reject => simp [Hearing.bind] at reached
      | hear _ => simp [Hearing.bind] at reached
      | coin _ _ => simp [Hearing.bind] at reached

end Ends

/-- **An end of a whole after another** is an end of the first and an end of the second from its
scope: both checks, and both wires in turn. -/
theorem end_of_andThen {first second : Whole I Message Kept} {scope : Scope I Kept}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {last : Told I Kept}
    (reached : (first.andThen second scope).advance path = some (.done last)) :
    ∃ front rest told final, path = front ++ rest ∧
      (first scope).advance front = some (.done told) ∧
      (second told.scope).advance rest = some (.done final) ∧
      last = ⟨final.scope, told.holds ∧ final.holds, told.wire ++ final.wire⟩ := by
  obtain ⟨front, rest, told, joined, left, right⟩ := end_of_bind reached
  obtain ⟨final, right, same⟩ := end_of_map right
  exact ⟨front, rest, told, final, joined, left, right, same.symm⟩

/-- The one end of a hearing that is over is what it ends with. -/
theorem end_of_done {CoinType : Type} [DecidableEq CoinType] {Coin : CoinType → Type} {α : Type}
    {value last : α} {path : Path Message CoinType Coin}
    (reached : (Hearing.done value : Hearing Message CoinType Coin α).advance path =
      some (.done last)) : value = last := by
  cases path with
  | nil => simpa [Hearing.advance] using reached
  | cons step rest => simp [Hearing.advance] at reached

/-! ## A public send of a role outside -/

/-- **A public send of a role outside the group**: both groups hear the value, and both follow
the node's meaning and stand after it. -/
theorem follows_send (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (sender : Nat) (type bound : Ty) (value : Nat) (wire : List Ty)
    (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks).view has
      names = .ok (steps, after))
    (theirs : (LayoutNode.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (hears : has sender = false) (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals indices
      Core.receive.key ⟨[], [type]⟩ = some operation)
    (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks)
          indices) scope ∧
      ∀ path told,
        (meaning site children (.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks)
          indices scope).advance path = some (.done told) → Fits after readerAfter told.scope := by
  simp only [LayoutNode.view, hears, GroupLevels.bindAll, List.foldr_cons, List.foldr_nil,
    Holders.heldBy, GroupLevels.bind, ↓reduceIte, Bool.false_eq_true, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at mine theirs
  obtain ⟨rfl, rfl⟩ := mine
  obtain ⟨rfl, rfl⟩ := theirs
  have means : meaning site children (.node (.send sender type value) [⟨.everyone, bound⟩] wire
      blocks) indices =
        heardWhole fun kept => site.keeping.hearing kept (nodeHearing site.read operation) := by
    simp only [meaning, stands]
  rw [means]
  refine ⟨follows_hear_whole { site with indices := indices } names.levels reader.levels
    names.depth reader.depth type operation stands scope, ?_⟩
  intro path told reached
  obtain ⟨heard, _, rfl⟩ := end_of_map reached
  obtain ⟨numbered, long, readerNumbered, readerLong⟩ := fits
  exact ⟨⟨rfl, numbered⟩, by simp [pushed, long], ⟨rfl, readerNumbered⟩,
    by simp [pushed, readerLong]⟩

/-- **The node of a public send need not stand**: where no operation stands at it, the runs and
the meaning both reject at once, so the conclusion holds there too. -/
theorem follows_send_always (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (sender : Nat) (type bound : Ty) (value : Nat) (wire : List Ty)
    (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks).view has
      names = .ok (steps, after))
    (theirs : (LayoutNode.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (hears : has sender = false) (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks)
          indices) scope ∧
      ∀ path told,
        (meaning site children (.node (.send sender type value) [⟨.everyone, bound⟩] wire blocks)
          indices scope).advance path = some (.done told) → Fits after readerAfter told.scope := by
  cases stands : nodeAt (I := I) site.place.environment.families site.place.naturals indices
      Core.receive.key ⟨[], [type]⟩ with
  | some operation =>
    exact follows_send site children has sender type bound value wire blocks indices names reader
      after readerAfter steps readerSteps mine theirs hears operation stands scope fits
  | none =>
    have means : meaning site children (.node (.send sender type value) [⟨.everyone, bound⟩] wire
        blocks) indices = fun _ => .reject := by
      simp only [meaning, stands]
    simp only [LayoutNode.view, hears, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at mine theirs
    obtain ⟨rfl, rfl⟩ := mine
    obtain ⟨rfl, rfl⟩ := theirs
    rw [means]
    refine ⟨?_, fun path told reached => by cases path <;> simp [Hearing.advance] at reached⟩
    unfold Follows FollowsAt
    simp only [Local.runs, Local.run, LocalPlace.operation, map_eq_bind_pure_comp, bind_assoc,
      hearing_node, stands, Whole.part]
    exact .reject

/-! ## A step of a role outside -/

/-- Two groups stand where the scope has one more value that neither holds. -/
theorem Fits.other {names reader : GroupLevels} {scope : Scope I Kept}
    (fits : Fits names reader scope) (value : Val I.carrier) :
    Fits (names.bind false) (reader.bind false)
      ((value :: scope.1, scope.2) : Scope I Kept) := by
  obtain ⟨numbered, long, readerNumbered, readerLong⟩ := fits
  exact ⟨numbered, by simp [GroupLevels.bind, long], readerNumbered,
    by simp [GroupLevels.bind, readerLong]⟩

/-- **A computation of a role outside the group**: neither group has a step or the value. -/
theorem follows_own (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (role : Nat) (action : Action) (bound : Ty) (wire : List Ty)
    (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.own role action) [⟨.roles [role], bound⟩] wire blocks).view has
      names = .ok (steps, after))
    (theirs : (LayoutNode.node (.own role action) [⟨.roles [role], bound⟩] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (outside : has role = false) (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.own role action) [⟨.roles [role], bound⟩] wire blocks)
          indices) scope ∧
      ∀ path told,
        (meaning site children (.node (.own role action) [⟨.roles [role], bound⟩] wire blocks)
          indices scope).advance path = some (.done told) → Fits after readerAfter told.scope := by
  simp only [LayoutNode.view, outside, GroupLevels.bindAll, List.foldr_cons, List.foldr_nil,
    Holders.heldBy, List.any_cons, List.any_nil, Bool.or_false, ↓reduceIte, Bool.false_eq_true,
    pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at mine theirs
  obtain ⟨rfl, rfl⟩ := mine
  obtain ⟨rfl, rfl⟩ := theirs
  simp only [meaning]
  refine ⟨follows_other_whole { site with indices := indices } names.levels reader.levels _ scope,
    ?_⟩
  intro path told reached
  obtain rfl := end_of_done reached
  exact fits.other _

/-- **An operation that a role outside the group performs**: neither group has a step or the
value. -/
theorem follows_perform (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (role : Nat) (type : Ty) (key : OperationKey) (statics : StaticArgs)
    (arguments : List Nat) (bound : Ty) (wire : List Ty) (blocks : List LayoutBlock)
    (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.perform role type key statics arguments) [⟨.roles [role], bound⟩]
      wire blocks).view has names = .ok (steps, after))
    (theirs : (LayoutNode.node (.perform role type key statics arguments) [⟨.roles [role], bound⟩]
      wire blocks).view (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (outside : has role = false) (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.perform role type key statics arguments)
          [⟨.roles [role], bound⟩] wire blocks) indices) scope ∧
      ∀ path told,
        (meaning site children (.node (.perform role type key statics arguments)
          [⟨.roles [role], bound⟩] wire blocks) indices scope).advance path =
            some (.done told) → Fits after readerAfter told.scope := by
  simp only [LayoutNode.view, outside, GroupLevels.bindAll, List.foldr_cons, List.foldr_nil,
    Holders.heldBy, List.any_cons, List.any_nil, Bool.or_false, ↓reduceIte, Bool.false_eq_true,
    pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at mine theirs
  obtain ⟨rfl, rfl⟩ := mine
  obtain ⟨rfl, rfl⟩ := theirs
  simp only [meaning]
  refine ⟨follows_other_whole { site with indices := indices } names.levels reader.levels _ scope,
    ?_⟩
  intro path told reached
  obtain rfl := end_of_done reached
  exact fits.other _

/-! ## A computation of everyone -/

/-- **A computation gives the run what it gives the reader**: its hearing ends at once with the
reader's value, and is a rejection where the reader has none. -/
def GivesAlike (read : Reader I Inner) (known : Known I) (process : Process I (Val I.carrier)) :
    Prop :=
  (hearingOfBy I read process : Hearing Inner (CoinTypeOf vocabulary) (CoinOf I) _) =
    givenHearing (Round.valueOf I known process)

/-- A computation that is a value or an end gives alike, at every reader of messages and whatever
is known. -/
theorem GivesAlike.of_orEnd (read : Reader I Inner) (known : Known I)
    {process : Process I (Val I.carrier)} (quiet : ∃ outcome, process = orEnd outcome) :
    GivesAlike read known process := by
  obtain ⟨outcome, rfl⟩ := quiet
  cases outcome with
  | ok value => simp only [GivesAlike, Round.valueOf, orEnd, judgedBy_pure, hearingOfBy_pure]; rfl
  | error which =>
    simp only [GivesAlike, Round.valueOf, orEnd, judgedBy_exit, hearingOfBy_exit]
    rfl

/-- **One computation of everyone, followed by two actions that mean it.** The steps follow what
the reader's judged computation gives exactly where the computation gives alike: so no weaker
condition does. -/
theorem follows_shared_iff (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (first second : Nat) (mine theirs : Action) (process : Process I (Val I.carrier))
    (gives : Scope I Kept → Option (Val I.carrier)) (scope : Scope I Kept)
    (lives : site.place.action site.indices (valuesOf group scope.1) mine = process)
    (shows : actionMeaning site.bench site.indices (valuesOf reader scope.1) theirs = process)
    (given : gives scope = Round.valueOf I (site.keeping.answers scope.2) process) :
    Follows site group reader (some first :: group) (some second :: reader)
        [.shared mine] [.shared theirs] (sharedWhole gives) scope ↔
      GivesAlike site.read (site.keeping.answers scope.2) process := by
  constructor
  · intro follows
    unfold Follows FollowsAt at follows
    simp only [Local.runs, Local.run, frameOf, lives, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_apply, hearingOfBy_bind, hearingOfBy_pure, Whole.part, sharedWhole,
      given] at follows
    unfold GivesAlike
    cases found : Round.valueOf I (site.keeping.answers scope.2) process with
    | none =>
      rw [found] at follows
      generalize hearingOfBy I site.read process = heard at follows ⊢
      cases heard with
      | reject => rfl
      | done value => cases follows
      | hear next => cases follows
      | coin type next => cases follows
    | some value =>
      rw [found] at follows
      generalize hearingOfBy I site.read process = heard at follows ⊢
      cases heard with
      | reject => cases follows
      | done other =>
        cases follows with
        | done holds =>
          have same := congrArg (fun held => held.1.1) holds.1
          simp only [valuesOf, List.cons.injEq] at same
          exact congrArg Hearing.done same.1
      | hear next => cases follows
      | coin type next => cases follows
  · intro alike
    by_cases settled : Settled (judgedBy I (site.keeping.answers scope.2) process)
    · refine follows_shared_whole site group reader first second mine theirs gives scope ?_ ?_
      · rw [lives, given]
        exact alike
      · rw [shows, given]
        apply OptionT.ext
        obtain ⟨outcome, found⟩ := Option.ne_none_iff_exists'.mp settled
        simp only [Round.valueOf, found, Option.join_some, OptionT.run_mk]
    · have unknown : Round.valueOf I (site.keeping.answers scope.2) process = none := by
        have found : (judgedBy I (site.keeping.answers scope.2) process).run = none :=
          not_not.mp settled
        simp only [Round.valueOf, found, Option.join_none]
      unfold GivesAlike at alike
      rw [unknown] at alike
      unfold Follows FollowsAt
      simp only [Local.runs, Local.run, frameOf, lives, map_eq_bind_pure_comp, bind_assoc,
        hearingOfBy_bind, alike, Whole.part, sharedWhole, given, unknown]
      exact .reject

/-- **A computation of everyone**: both groups compute at their positions, and both follow the
node's meaning and stand after it. Asked beside the views: that the place and the bench have one
environment and the same naturals, and that the joint computation gives the run what it gives the
reader, at the scope and what is kept there. -/
theorem follows_shared_node (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (action : Action) (bound : Ty) (wire : List Ty)
    (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.shared action) [⟨.everyone, bound⟩] wire blocks).view has names =
      .ok (steps, after))
    (theirs : (LayoutNode.node (.shared action) [⟨.everyone, bound⟩] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (environment : site.place.environment = site.bench.environment)
    (naturals : site.place.naturals = site.bench.naturals)
    (scope : Scope I Kept) (fits : Fits names reader scope)
    (alike : GivesAlike site.read (site.keeping.answers scope.2)
      (actionMeaning site.bench indices scope.1 action)) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.shared action) [⟨.everyone, bound⟩] wire blocks) indices)
        scope ∧
      ∀ path told,
        (meaning site children (.node (.shared action) [⟨.everyone, bound⟩] wire blocks) indices
          scope).advance path = some (.done told) → Fits after readerAfter told.scope := by
  obtain ⟨numbered, long, readerNumbered, readerLong⟩ := fits
  cases found : action.local names with
  | error refusal => simp [LayoutNode.view, found, bind, Except.bind] at mine
  | ok held =>
    cases shown : action.local reader with
    | error refusal => simp [LayoutNode.view, shown, bind, Except.bind] at theirs
    | ok seen =>
      simp only [LayoutNode.view, found, shown, GroupLevels.bindAll, List.foldr_cons,
        List.foldr_nil, Holders.heldBy, GroupLevels.bind, ↓reduceIte, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq] at mine theirs
      obtain ⟨rfl, rfl⟩ := mine
      obtain ⟨rfl, rfl⟩ := theirs
      have lives : Along names.position scope.1 (valuesOf names.levels scope.1) :=
        (holds_valuesOf names.levels names.depth scope.1 numbered long).along
      have shows : Along reader.position scope.1 (valuesOf reader.levels scope.1) :=
        (holds_valuesOf reader.levels reader.depth scope.1 readerNumbered readerLong).along
      have there := actionMeaning_local site.bench indices shows shown
      have here := (action_same site.place site.bench indices environment naturals lives shows
        found shown).trans there
      simp only [meaning]
      refine ⟨(follows_shared_iff { site with indices := indices } names.levels reader.levels
        names.depth reader.depth held seen _ _ scope here there rfl).mpr alike, ?_⟩
      intro path told reached
      simp only [sharedWhole] at reached
      cases outcome : (judgedBy I (site.keeping.answers scope.2)
          (actionMeaning site.bench indices scope.1 action)).run.join with
      | none =>
        rw [outcome] at reached
        cases path <;> simp [givenHearing, Hearing.advance] at reached
      | some value =>
        rw [outcome] at reached
        obtain rfl := end_of_done reached
        exact ⟨⟨rfl, numbered⟩, by simp [long], ⟨rfl, readerNumbered⟩, by simp [readerLong]⟩

/-- **A computation of everyone that is a value or an end**, which names neither the reader of
messages nor what is kept: every computation of an expression is, and every call of a slot that
performs nothing. -/
theorem follows_shared_quiet (site : Site I Inner Message Kept)
    (children : Children I Message Kept) (has : Nat → Bool) (action : Action) (bound : Ty)
    (wire : List Ty) (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.shared action) [⟨.everyone, bound⟩] wire blocks).view has names =
      .ok (steps, after))
    (theirs : (LayoutNode.node (.shared action) [⟨.everyone, bound⟩] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (environment : site.place.environment = site.bench.environment)
    (naturals : site.place.naturals = site.bench.naturals)
    (scope : Scope I Kept) (fits : Fits names reader scope)
    (quiet : ∃ outcome, actionMeaning site.bench indices scope.1 action = orEnd outcome) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.shared action) [⟨.everyone, bound⟩] wire blocks) indices)
        scope ∧
      ∀ path told,
        (meaning site children (.node (.shared action) [⟨.everyone, bound⟩] wire blocks) indices
          scope).advance path = some (.done told) → Fits after readerAfter told.scope :=
  follows_shared_node site children has action bound wire blocks indices names reader after
    readerAfter steps readerSteps mine theirs environment naturals scope fits
    (.of_orEnd _ _ quiet)

/-! ## Nodes in turn -/

/-- No step of either group follows the whole that is over at once. -/
theorem follows_none (site : Site I Inner Message Kept) (group reader : List (Option Nat))
    (scope : Scope I Kept) :
    Follows site group reader group reader [] [] (fun scope => .done ⟨scope, True, []⟩)
      scope := by
  unfold Follows FollowsAt
  simp only [Local.runs, hearingOfBy_pure, Whole.part]
  refine .done ⟨rfl, fun before after => ?_⟩
  simp only [Local.decidesAll, List.append_nil]
  rw [judgedBy_pure]
  exact (Judges.pure _).congr (by simp)

/-- The views of nodes in turn: the view of the first, and the views of the rest from where the
projection stands after it. -/
theorem views_cons {has : Nat → Bool} {node : LayoutNode} {rest : List LayoutNode}
    {names after : GroupLevels} {steps : List Local}
    (viewed : LayoutNode.views has (node :: rest) names = .ok (steps, after)) :
    ∃ first middle others, node.view has names = .ok (first, middle) ∧
      LayoutNode.views has rest middle = .ok (others, after) ∧ steps = first ++ others := by
  simp only [LayoutNode.views, bind, Except.bind] at viewed
  cases here : node.view has names with
  | error refusal => simp [here] at viewed
  | ok stood =>
    obtain ⟨first, middle⟩ := stood
    simp only [here] at viewed
    cases there : LayoutNode.views has rest middle with
    | error refusal => simp [there] at viewed
    | ok last =>
      obtain ⟨others, final⟩ := last
      simp only [there, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at viewed
      obtain ⟨rfl, rfl⟩ := viewed
      exact ⟨first, middle, others, rfl, there, rfl⟩

/-- **The conclusion of every case at one scope and at levels of the two groups**: where both views
of the node exist and the groups stand, the views follow the node's meaning and the groups stand at
every scope that a path reaches. -/
def NodeFollowsAt (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (indices : List Nat) (node : LayoutNode) (names reader : GroupLevels)
    (scope : Scope I Kept) : Prop :=
  ∀ (after readerAfter : GroupLevels) (steps readerSteps : List Local),
    node.view has names = .ok (steps, after) →
    node.view (fun _ => false) reader = .ok (readerSteps, readerAfter) →
    Fits names reader scope →
      Follows { site with indices := indices } names.levels reader.levels after.levels
          readerAfter.levels steps readerSteps (meaning site children node indices) scope ∧
        ∀ path told, (meaning site children node indices scope).advance path =
          some (.done told) → Fits after readerAfter told.scope

/-- **The conclusion of every case at one scope**, whatever the levels. -/
def NodeFollows (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (indices : List Nat) (node : LayoutNode) (scope : Scope I Kept) : Prop :=
  ∀ names reader : GroupLevels, NodeFollowsAt site children has indices node names reader scope

/-- The conclusion at each node of a list, at the scopes alone that the nodes before it reach. -/
def FollowInTurn (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (indices : List Nat) : List LayoutNode → Scope I Kept → Prop
  | [], _ => True
  | node :: rest, scope => NodeFollows site children has indices node scope ∧
    ∀ path told, (meaning site children node indices scope).advance path = some (.done told) →
      FollowInTurn site children has indices rest told.scope

/-- **Nodes in turn**, each followed at the scopes that the nodes before it reach. -/
theorem follows_all_reached (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (indices : List Nat) :
    ∀ (nodes : List LayoutNode) (names reader after readerAfter : GroupLevels)
      (steps readerSteps : List Local) (scope : Scope I Kept),
      LayoutNode.views has nodes names = .ok (steps, after) →
      LayoutNode.views (fun _ => false) nodes reader = .ok (readerSteps, readerAfter) →
      Fits names reader scope → FollowInTurn site children has indices nodes scope →
        Follows { site with indices := indices } names.levels reader.levels after.levels
            readerAfter.levels steps readerSteps (meaningAll site children nodes indices) scope ∧
          ∀ path told, (meaningAll site children nodes indices scope).advance path =
            some (.done told) → Fits after readerAfter told.scope := by
  intro nodes
  induction nodes with
  | nil =>
    intro names reader after readerAfter steps readerSteps scope mine theirs fits _
    simp only [LayoutNode.views, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at mine theirs
    obtain ⟨rfl, rfl⟩ := mine
    obtain ⟨rfl, rfl⟩ := theirs
    simp only [meaningAll]
    refine ⟨follows_none _ _ _ scope, fun path told reached => ?_⟩
    obtain rfl := end_of_done reached
    exact fits
  | cons node rest ih =>
    intro names reader after readerAfter steps readerSteps scope mine theirs fits inTurn
    obtain ⟨first, middle, others, here, onward, rfl⟩ := views_cons mine
    obtain ⟨readerFirst, readerMiddle, readers, readerHere, readerOnward, rfl⟩ := views_cons theirs
    obtain ⟨atNode, later⟩ := inTurn
    obtain ⟨follows, stand⟩ := atNode names reader middle readerMiddle first readerFirst here
      readerHere fits
    have next := fun path told reached =>
      ih middle readerMiddle after readerAfter others readers told.scope onward readerOnward
        (stand path told reached) (later path told reached)
    simp only [meaningAll]
    refine ⟨follows.andThen fun path told reached => (next path told reached).1, ?_⟩
    intro path told reached
    obtain ⟨front, back, between, final, _, left, right, rfl⟩ := end_of_andThen reached
    exact (next front between left).2 back final right

/-- **Nodes in turn**, where every node of the list has the conclusion at all levels, steps and
scopes at which the groups stand. -/
theorem follows_all (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (nodes : List LayoutNode) (indices : List Nat)
    (each : ∀ node ∈ nodes, ∀ (names reader after readerAfter : GroupLevels)
      (steps readerSteps : List Local) (scope : Scope I Kept),
      node.view has names = .ok (steps, after) →
      node.view (fun _ => false) reader = .ok (readerSteps, readerAfter) →
      Fits names reader scope →
        Follows { site with indices := indices } names.levels reader.levels after.levels
            readerAfter.levels steps readerSteps (meaning site children node indices) scope ∧
          ∀ path told, (meaning site children node indices scope).advance path =
            some (.done told) → Fits after readerAfter told.scope)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : LayoutNode.views has nodes names = .ok (steps, after))
    (theirs : LayoutNode.views (fun _ => false) nodes reader = .ok (readerSteps, readerAfter))
    (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps (meaningAll site children nodes indices) scope ∧
      ∀ path told, (meaningAll site children nodes indices scope).advance path =
        some (.done told) → Fits after readerAfter told.scope := by
  refine follows_all_reached site children has indices nodes names reader after readerAfter steps
    readerSteps scope mine theirs fits ?_
  clear mine theirs fits
  induction nodes generalizing scope with
  | nil => trivial
  | cons node rest ih =>
    exact ⟨fun names reader after readerAfter steps readerSteps =>
        each node List.mem_cons_self names reader after readerAfter steps readerSteps scope,
      fun _ told _ => ih (fun other member => each other (List.mem_cons_of_mem _ member))
        told.scope⟩

end

end Demonstrandum.Source.Law
