module

public import Demonstrandum.Source.Law.Follows.Nodes
import Demonstrandum.Source.Decision.Loop
import Demonstrandum.Source.Law.Inside.Plain

/-!
# A loop follows the joint meaning

`follows_loop`: a loop that reads no sequence which one of the two groups holds is followed where
the nodes of its body are, at every round below the count and every state of as many carried values,
reached or not. Which values a group holds is a matter of its levels, so the rule is at given levels
(`NodeFollowsAt`, and `NodesFollowAt` of nodes in turn). `follows_loop_each`: the same from the fact
of each node of the body, at all indices and scopes.

What the rule asks of the node is computed: that it binds what a loop binds (`bindsLoop`), and that
the values that the group does not hold are in scope where a loop starts and yields them
(`reaches`). `checkStep_loop` says that the node which typing makes of a loop is so.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-! ## The checks -/

/-- **The values that a loop's node binds are held as the loop's own values are**, seen by a group:
the sequence of the rounds by everyone, and before it, the last first, each carried value by who
carries it. -/
def bindsLoop (has : Nat → Bool) (carried : List Carried) (binds : List Bound) : Bool :=
  binds.map (·.holders.heldBy has) == true :: (carried.map (·.holders.heldBy has)).reverse

/-- How many values nodes bind. -/
def boundBy (nodes : List LayoutNode) : Nat :=
  (nodes.map (·.binds.length)).sum

/-- Of the positions of carried values, each one whose value the group does not hold is below
`depth`. (One whose value it holds is, where the group has a view.) -/
def reaches (has : Nat → Bool) (depth : Nat) (carried : List Carried) (positions : List Nat) :
    Bool :=
  (carried.zip positions).all fun (value, position) =>
    value.holders.heldBy has || decide (position < depth)

/-! ## Levels of the carried values -/

/-- The levels that values get, the first bound first, by which of them the group holds. -/
def levelsFrom : Nat → List Bool → List (Option Nat)
  | _, [] => []
  | depth, true :: marks => some depth :: levelsFrom (depth + 1) marks
  | depth, false :: marks => none :: levelsFrom depth marks

theorem levelsFrom_length : ∀ (depth : Nat) (marks : List Bool),
    (levelsFrom depth marks).length = marks.length
  | _, [] => rfl
  | depth, true :: marks => congrArg (· + 1) (levelsFrom_length (depth + 1) marks)
  | depth, false :: marks => congrArg (· + 1) (levelsFrom_length depth marks)

theorem bindMarks_levels : ∀ (marks : List Bool) (names : GroupLevels),
    (marks.foldl GroupLevels.bind names).levels =
      (levelsFrom names.depth marks).reverse ++ names.levels
  | [], _ => rfl
  | true :: marks, names => by
    simp [bindMarks_levels marks, GroupLevels.bind, levelsFrom]
  | false :: marks, names => by
    simp [bindMarks_levels marks, GroupLevels.bind, levelsFrom]

theorem bindMarks_numbered : ∀ (marks : List Bool) {names : GroupLevels},
    Numbered names.levels names.depth →
      Numbered (marks.foldl GroupLevels.bind names).levels
        (marks.foldl GroupLevels.bind names).depth
  | [], _, numbered => numbered
  | mark :: marks, _, numbered => bindMarks_numbered marks (numbered.bind mark)

/-- A value that the group does not hold has no level. -/
theorem levelsFrom_unread (depth : Nat) (marks : List Bool) : ∀ over : List Nat,
    levelsFrom depth ((over.map fun _ => false) ++ marks) =
      over.map (fun _ => none) ++ levelsFrom depth marks
  | [] => rfl
  | _ :: rest => congrArg (none :: ·) (levelsFrom_unread depth marks rest)

/-- **Where the projection stands in a loop that reads sequences which the group does not hold**:
the levels of the carried values, and before them no level for each item. -/
theorem bindUnread_levels (over : List Nat) (marks : List Bool) (names : GroupLevels) :
    (((over.map fun _ => false) ++ marks).foldl GroupLevels.bind names).levels =
      (levelsFrom names.depth marks).reverse ++ (over.map (fun _ => none) ++ names.levels) := by
  rw [bindMarks_levels, levelsFrom_unread, List.reverse_append, List.append_assoc]
  simp

/-- The items of sequences that a group does not hold are bound as values that it does not hold. -/
theorem bindItems_unread {names : GroupLevels} : ∀ {over : List Nat} (inner : GroupLevels),
    (∀ position ∈ over, names.holds position = false) →
      over.foldl (fun inner joint => inner.bind (names.holds joint)) inner =
        (over.map fun _ => false).foldl GroupLevels.bind inner
  | [], _, _ => rfl
  | position :: rest, inner, unread => by
    rw [List.foldl_cons, unread position List.mem_cons_self]
    exact bindItems_unread _ fun other member => unread other (List.mem_cons_of_mem _ member)

/-- **Where the projection stands after a loop**: the level of the sequence, and before it the
levels of the carried values. -/
theorem bindAll_loop {has : Nat → Bool} {carried : List Carried} {binds : List Bound}
    (binding : bindsLoop has carried binds = true) (names : GroupLevels) :
    ∃ first, (names.bindAll has binds).levels =
      some first ::
        (levelsFrom names.depth (carried.map (·.holders.heldBy has))).reverse ++ names.levels := by
  have same := beq_iff_eq.mp binding
  have folded : names.bindAll has binds =
      (binds.map (·.holders.heldBy has)).foldr (fun held names => names.bind held) names := by
    rw [List.foldr_map]
    rfl
  rw [folded, same, List.foldr_cons, List.foldr_reverse]
  exact ⟨_, congrArg (_ :: ·) (bindMarks_levels _ names)⟩

/-! ## Values at the positions of a group -/

/-- Every position that has a value is in scope. -/
theorem below_of_valuesAt {α : Type} {values : List α} : ∀ {positions : List Nat} {found : List α},
    valuesAt values positions = some found → ∀ position ∈ positions, position < values.length
  | [], _, _, _, absent => nomatch absent
  | first :: rest, found, same, position, member => by
    rw [valuesAt] at same
    split at same
    · rename_i value others here later
      rcases List.mem_cons.mp member with rfl | inside
      · exact (List.getElem?_eq_some_iff.mp here).1
      · exact below_of_valuesAt later position inside
    · cases same

/-- **What a group has at its positions of marked values** is what it holds of the joint values
there. Asked of the joint positions: where the group does not hold the value, that it is in
scope. -/
theorem marked_values {α : Type} {names : GroupLevels} {joint : List α}
    (numbered : Numbered names.levels names.depth) (long : names.levels.length = joint.length) :
    ∀ (marks : List Bool) (positions : List Nat) (start : Nat) {renamed : List Nat},
      names.marked marks positions = .ok renamed →
      (∀ pair ∈ marks.zip positions, pair.1 = true ∨ pair.2 < joint.length) →
      ∃ found, valuesAt joint positions = some found ∧ found.length = marks.length ∧
        valuesAt (valuesOf names.levels joint) renamed =
          some (valuesOf (levelsFrom start marks) found)
  | [], [], _, _, marked, _ => by
    cases marked
    exact ⟨[], rfl, rfl, rfl⟩
  | true :: marks, position :: rest, start, _, marked, inside => by
    simp only [GroupLevels.marked] at marked
    obtain ⟨first, here, marked⟩ := ok_of_bind marked
    obtain ⟨others, later, marked⟩ := ok_of_bind marked
    cases marked
    obtain ⟨found, joined, counted, shown⟩ := marked_values numbered long marks rest (start + 1)
      later fun pair member => inside pair (List.mem_cons_of_mem _ member)
    have holds := holds_valuesOf names.levels names.depth joint numbered long
    have same := holds.along position first here
    have below := holds.below here
    rw [List.getElem?_eq_getElem below] at same
    refine ⟨(valuesOf names.levels joint)[first] :: found, ?_, congrArg (· + 1) counted, ?_⟩
    · simp only [valuesAt, ← same, joined]
    · simp only [valuesAt, List.getElem?_eq_getElem below, shown, levelsFrom, valuesOf]
  | false :: marks, position :: rest, start, _, marked, inside => by
    simp only [GroupLevels.marked] at marked
    obtain ⟨found, joined, counted, shown⟩ := marked_values numbered long marks rest start
      marked fun pair member => inside pair (List.mem_cons_of_mem _ member)
    have below : position < joint.length :=
      (inside (false, position) List.mem_cons_self).resolve_left Bool.false_ne_true
    refine ⟨joint[position] :: found, ?_, congrArg (· + 1) counted, ?_⟩
    · simp only [valuesAt, List.getElem?_eq_getElem below, joined]
    · simpa only [levelsFrom, valuesOf] using shown
  | [], _ :: _, _, _, marked, _ => by cases marked
  | true :: _, [], _, _, marked, _ => by cases marked
  | false :: _, [], _, _, marked, _ => by cases marked

/-- **With a value for each position that has none, nothing is asked of the positions**: what a
group has at its positions of marked values is what it holds of the joint values there, any value
standing where the scope has none. `meaning` takes `valuesAt … .getD []` instead, which drops all
the values where one is out of scope; only for that does `follows_loop` ask `reaches`. -/
theorem marked_values_or {α : Type} (other : α) {names : GroupLevels} {joint : List α}
    (numbered : Numbered names.levels names.depth) (long : names.levels.length = joint.length) :
    ∀ (marks : List Bool) (positions : List Nat) (start : Nat) {renamed : List Nat},
      names.marked marks positions = .ok renamed →
      (positions.map fun position => (joint[position]?).getD other).length = marks.length ∧
        valuesAt (valuesOf names.levels joint) renamed =
          some (valuesOf (levelsFrom start marks)
            (positions.map fun position => (joint[position]?).getD other))
  | [], [], _, _, marked => by
    cases marked
    exact ⟨rfl, rfl⟩
  | true :: marks, position :: rest, start, _, marked => by
    simp only [GroupLevels.marked] at marked
    obtain ⟨first, here, marked⟩ := ok_of_bind marked
    obtain ⟨others, later, marked⟩ := ok_of_bind marked
    cases marked
    obtain ⟨counted, shown⟩ := marked_values_or other numbered long marks rest (start + 1) later
    have holds := holds_valuesOf names.levels names.depth joint numbered long
    have same := holds.along position first here
    rw [List.getElem?_eq_getElem (holds.below here)] at same
    refine ⟨congrArg (· + 1) counted, ?_⟩
    simp only [valuesAt, List.getElem?_eq_getElem (holds.below here), shown, List.map_cons,
      ← same, Option.getD_some, levelsFrom, valuesOf]
  | false :: marks, _ :: rest, start, _, marked => by
    simp only [GroupLevels.marked] at marked
    obtain ⟨counted, shown⟩ := marked_values_or other numbered long marks rest start marked
    refine ⟨congrArg (· + 1) counted, ?_⟩
    simpa only [List.map_cons, levelsFrom, valuesOf] using shown
  | [], _ :: _, _, _, marked => by cases marked
  | true :: _, [], _, _, marked => by cases marked
  | false :: _, [], _, _, marked => by cases marked

/-- The positions that a view gives the carried values that the group holds are the positions of
marked values. -/
theorem marked_filter {α : Type} (names : GroupLevels) (holds : α → Bool) (place : α → Nat) :
    ∀ values : List α, names.marked (values.map holds) (values.map place) =
      (values.filter holds).mapM fun value => names.position (place value)
  | [] => rfl
  | value :: rest => by
    cases held : holds value with
    | true =>
      simp only [List.map_cons, held, GroupLevels.marked, List.filter_cons_of_pos,
        List.mapM_cons, marked_filter names holds place rest]
    | false =>
      simp only [List.map_cons, held, GroupLevels.marked, marked_filter names holds place rest,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]

theorem inside_of_reaches {has : Nat → Bool} {depth : Nat} {carried : List Carried}
    {positions : List Nat} (reached : reaches has depth carried positions = true) :
    ∀ pair ∈ (carried.map (·.holders.heldBy has)).zip positions,
      pair.1 = true ∨ pair.2 < depth := by
  intro pair member
  rw [List.zip_map_left] at member
  obtain ⟨⟨value, position⟩, found, rfl⟩ := List.mem_map.mp member
  have holds := List.all_eq_true.mp reached _ found
  simpa using holds

/-- A level more for each value that nodes bind. -/
theorem views_length {has : Nat → Bool} : ∀ {nodes : List LayoutNode} {names after : GroupLevels}
    {steps : List Local}, LayoutNode.views has nodes names = .ok (steps, after) →
      after.levels.length = names.levels.length + boundBy nodes
  | [], _, _, _, viewed => by
    cases viewed
    rfl
  | node :: rest, names, _, _, viewed => by
    obtain ⟨first, middle, others, here, later, rfl⟩ := views_cons viewed
    rw [views_length later, view_after here, bindAll_length]
    simp only [boundBy, List.map_cons, List.sum_cons]
    omega

/-! ## The loop -/

/-- **Nodes in turn are followed at a scope and at levels of the two groups**: where both views of
the nodes exist and the groups stand, the views follow the nodes' meaning and the groups stand at
every scope that a path reaches. `NodeFollowsAt` is the same of one node. -/
def NodesFollowAt (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (indices : List Nat) (nodes : List LayoutNode) (names reader : GroupLevels)
    (scope : Scope I Kept) : Prop :=
  ∀ (after readerAfter : GroupLevels) (steps readerSteps : List Local),
    LayoutNode.views has nodes names = .ok (steps, after) →
    LayoutNode.views (fun _ => false) nodes reader = .ok (readerSteps, readerAfter) →
    Fits names reader scope →
      Follows { site with indices := indices } names.levels reader.levels after.levels
          readerAfter.levels steps readerSteps (meaningAll site children nodes indices) scope ∧
        ∀ path told, (meaningAll site children nodes indices scope).advance path =
          some (.done told) → Fits after readerAfter told.scope

/-- **The rounds end with as many carried values as they start with**, where every round does. -/
theorem roundsFrom_width (body : Nat → Whole I Message Kept) (outer : Nat → List (Val I.carrier))
    (nextOf : Scope I Kept → List (Val I.carrier)) (width count : Nat)
    (keeps : ∀ round (state : Scope I Kept) path told, round < count → state.1.length = width →
      (body round (state.1.reverse ++ outer round, state.2)).advance path = some (.done told) →
        (nextOf told.scope).length = width) :
    ∀ (rounds first : Nat) (state : Scope I Kept) path last, first + rounds = count →
      state.1.length = width →
      (Whole.roundsFrom body outer nextOf rounds first state).advance path = some (.done last) →
        last.1.1.length = width := by
  intro rounds
  induction rounds with
  | zero =>
    intro first state path last _ long reached
    obtain rfl := end_of_done reached
    exact long
  | succ rounds ih =>
    intro first state path last total long reached
    obtain ⟨front, rest, told, _, left, right⟩ := end_of_bind reached
    obtain ⟨final, later, rfl⟩ := end_of_map right
    exact ih (first + 1) _ rest final (by omega)
      (keeps first state front told (by omega) long left) later

/-- What the view of a loop is made of that reads no sequence which the group holds: the positions
that its carried values start at, and the view of its body from the levels of the carried values,
where the items are values that the group does not hold. The step of the view reads no sequence. -/
theorem view_loop {has : Nat → Bool} {bound : Size} {carried : List Carried} {over : List Nat}
    {text : Protocol} {binds : List Bound} {wire : List Ty} {nodes : List LayoutNode}
    {positions : List Nat} {names after : GroupLevels} {steps : List Local}
    (unread : ∀ position ∈ over, names.holds position = false)
    (viewed : (LayoutNode.node (.loop bound carried over text) binds wire
      [.mk nodes positions]).view has names = .ok (steps, after)) :
    ∃ (shown : List (Ty × Nat)) (inner : List Local) (last : GroupLevels) (results : List Nat),
      steps = [.loop bound shown [] (.mk inner results)] ∧
      after = names.bindAll has binds ∧
      names.marked (carried.map (·.holders.heldBy has)) (carried.map (·.initial)) =
        .ok (shown.map (·.2)) ∧
      LayoutNode.views has nodes (((over.map fun _ => false) ++
        carried.map (·.holders.heldBy has)).foldl GroupLevels.bind names) = .ok (inner, last) ∧
      last.marked (carried.map (·.holders.heldBy has)) positions = .ok results ∧
      results.length = shown.length := by
  have idle : over.filter names.holds = [] :=
    List.filter_eq_nil_iff.mpr fun position member => by simp [unread position member]
  simp only [LayoutNode.view, idle, List.mapM_nil, bindItems_unread names unread] at viewed
  obtain ⟨initial, starts, viewed⟩ := ok_of_bind viewed
  obtain ⟨read, none, viewed⟩ := ok_of_bind viewed
  cases none
  obtain ⟨body, inside, viewed⟩ := ok_of_bind viewed
  cases viewed
  rw [LayoutBlock.view] at inside
  obtain ⟨⟨inner, last⟩, stepped, inside⟩ := ok_of_bind inside
  obtain ⟨results, yielded, inside⟩ := ok_of_bind inside
  cases inside
  rw [← marked_filter] at starts
  have count := (Demonstrandum.Source.Round.marked_ok _ _ starts).1
  have counted := (Demonstrandum.Source.Round.marked_ok _ _ yielded).1
  have width : ((carried.filter (·.holders.heldBy has)).map (·.type)).length = initial.length := by
    rw [count, List.length_map, List.filter_map, List.length_map]
    rfl
  have second : (((carried.filter (·.holders.heldBy has)).map (·.type)).zip initial).map (·.2) =
      initial := List.map_snd_zip width.ge
  refine ⟨_, inner, last, results, rfl, rfl, ?_, ?_, yielded, ?_⟩
  · rw [second]
    exact starts
  · rw [List.foldl_append, List.foldl_map (l := carried)]
    exact stepped
  · rw [counted, ← count, List.length_zip, width, Nat.min_self]

/-- **A loop that reads no sequence which one of the two groups holds.** The two views follow the
node's meaning and stand after it, where the nodes of its body are followed at every round and every
state of as many carried values, at the scope with the items of the round and at levels where
neither group holds an item. Asked beside that and the views: one list of naturals at the place and
the bench; that the node binds what a loop binds, for the group and for no role; and that a value
that the group does not hold starts at a value in scope and is yielded from one. -/
theorem follows_loop (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (bound : Size) (carried : List Carried) (over : List Nat) (text : Protocol)
    (binds : List Bound) (wire : List Ty) (nodes : List LayoutNode) (positions : List Nat)
    (indices : List Nat) (naturals : site.place.naturals = site.bench.naturals)
    (binding : bindsLoop has carried binds = true)
    (readerBinding : bindsLoop (fun _ => false) carried binds = true) (scope : Scope I Kept)
    (starts : reaches has scope.1.length carried (carried.map (·.initial)) = true)
    (yielded : reaches has (scope.1.length + over.length + carried.length + boundBy nodes) carried
      positions = true) (names reader : GroupLevels)
    (unread : ∀ position ∈ over, names.holds position = false)
    (readerUnread : ∀ position ∈ over, reader.holds position = false)
    (body : ∀ (count round : Nat) (state : Scope I Kept),
      sized site.bench.naturals indices bound = .ok count → round < count →
        state.1.length = carried.length →
          NodesFollowAt site children has (round :: (count - round - 1) :: indices) nodes
            (((over.map fun _ => false) ++
              carried.map (·.holders.heldBy has)).foldl GroupLevels.bind names)
            (((over.map fun _ => false) ++
              carried.map (·.holders.heldBy fun _ => false)).foldl GroupLevels.bind reader)
            (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2)) :
    NodeFollowsAt site children has indices
      (.node (.loop bound carried over text) binds wire [.mk nodes positions]) names reader
        scope := by
  intro after readerAfter steps readerSteps mine theirs fits
  obtain ⟨shown, inner, last, results, rfl, rfl, startsLive, stepped, given, width⟩ :=
    view_loop unread mine
  obtain ⟨readerShown, readerInner, readerLast, readerResults, rfl, rfl, startsShown,
    readerStepped, readerYields, _⟩ := view_loop readerUnread theirs
  obtain ⟨numbered, long, readerNumbered, readerLong⟩ := fits
  obtain ⟨start, startIs, startLong, live⟩ := marked_values numbered long _ _ names.depth
    startsLive (inside_of_reaches starts)
  obtain ⟨_, startAgain, _, shows⟩ := marked_values readerNumbered readerLong _ _ reader.depth
    startsShown fun pair member => .inr (below_of_valuesAt startIs _ (List.of_mem_zip member).2)
  obtain rfl := Option.some.inj (startAgain.symm.trans startIs)
  obtain ⟨first, levels⟩ := bindAll_loop binding names
  obtain ⟨second, readerLevels⟩ := bindAll_loop readerBinding reader
  rw [List.length_map] at startLong
  have standing : ∀ (round : Nat) (state : Scope I Kept), state.1.length = carried.length →
      Fits (((over.map fun _ => false) ++
          carried.map (·.holders.heldBy has)).foldl GroupLevels.bind names)
        (((over.map fun _ => false) ++
          carried.map (·.holders.heldBy fun _ => false)).foldl GroupLevels.bind reader)
        ((state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2) :
          Scope I Kept) := by
    intro round state wide
    refine ⟨bindMarks_numbered _ numbered, ?_, bindMarks_numbered _ readerNumbered, ?_⟩ <;>
      rw [bindUnread_levels] <;>
      simp [levelsFrom_length, itemsOf_length, long, readerLong, wide]
  have keeps : ∀ (count round : Nat) (state : Scope I Kept) path told,
      sized site.bench.naturals indices bound = .ok count → round < count →
      state.1.length = carried.length →
      (meaningAll site children nodes (round :: (count - round - 1) :: indices)
        (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2)).advance
          path = some (.done told) →
      ((valuesAt told.scope.1 positions).getD []).length = carried.length ∧
        valuesAt (valuesOf last.levels told.scope.1) results =
          some (valuesOf (levelsFrom names.depth (carried.map (·.holders.heldBy has)))
            ((valuesAt told.scope.1 positions).getD [])) ∧
        valuesAt (valuesOf readerLast.levels told.scope.1) readerResults =
          some (valuesOf (levelsFrom reader.depth
            (carried.map (·.holders.heldBy fun _ => false)))
              ((valuesAt told.scope.1 positions).getD [])) := by
    intro count round state path told counts below wide reached
    obtain ⟨lastNumbered, lastLong, readerLastNumbered, readerLastLong⟩ :=
      (body count round state counts below wide _ _ _ _ stepped readerStepped
        (standing round state wide)).2 path told reached
    have deep : told.scope.1.length =
        scope.1.length + over.length + carried.length + boundBy nodes := by
      rw [← lastLong, views_length stepped, bindUnread_levels]
      simp only [List.length_append, List.length_reverse, levelsFrom_length, List.length_map, long]
      omega
    obtain ⟨next, nextIs, nextLong, live⟩ := marked_values lastNumbered lastLong _ _ names.depth
      given (inside_of_reaches (deep ▸ yielded))
    obtain ⟨_, nextAgain, _, shows⟩ := marked_values readerLastNumbered readerLastLong _ _
      reader.depth readerYields fun pair member =>
        .inr (below_of_valuesAt nextIs _ (List.of_mem_zip member).2)
    obtain rfl := Option.some.inj (nextAgain.symm.trans nextIs)
    rw [nextIs]
    exact ⟨by simpa using nextLong, live, shows⟩
  cases counts : sized site.bench.naturals indices bound with
  | error which =>
    have means : meaning site children (.node (.loop bound carried over text) binds wire
        [.mk nodes positions]) indices = fun _ => .reject := by
      unfold meaning
      simp only [counts]
    rw [means]
    refine ⟨?_, fun path told reached => by cases path <;> simp [Hearing.advance] at reached⟩
    have sizedLive : sized site.place.naturals indices bound = .error which := naturals ▸ counts
    unfold Follows FollowsAt
    simp only [Local.runs, Local.run, frameOf, live, inScope, orEnd, pure_bind,
      loopMeaning_error List.getElem?_cons_zero sizedLive, bind_assoc, hearingOfBy_bind,
      hearingOfBy_exit, Whole.part]
    exact .reject
  | ok count =>
    have means : meaning site children (.node (.loop bound carried over text) binds wire
        [.mk nodes positions]) indices =
          Whole.rounds (fun round => meaningAll site children nodes
              (round :: (count - round - 1) :: indices))
            count over (fun scope => (valuesAt scope.1 (carried.map (·.initial))).getD [])
            (fun last => (valuesAt last.1 positions).getD []) := by
      unfold meaning
      simp only [counts, meaningBlock, yields]
    rw [means]
    constructor
    · rw [levels, readerLevels]
      refine Follows.rounds (site := { site with indices := indices }) (scope := scope)
        (held := levelsFrom names.depth (carried.map (·.holders.heldBy has)))
        (seen := levelsFrom reader.depth (carried.map (·.holders.heldBy fun _ => false)))
        (after := last.levels) (readerAfter := readerLast.levels)
        (startOf := fun scope => (valuesAt scope.1 (carried.map (·.initial))).getD [])
        first second
        (by rw [naturals]; exact counts) counts width (by simp [levelsFrom_length])
        (by simp [startIs, startLong, levelsFrom_length]) ?_ ?_ ?_ ?_
      · rw [startIs]; exact live
      · rw [startIs]; exact shows
      · intro round state below wide
        rw [levelsFrom_length, List.length_map] at wide
        have onward := (body count round state counts below wide _ _ _ _ stepped
          readerStepped (standing round state wide)).1
        rw [bindUnread_levels, bindUnread_levels] at onward
        exact onward
      · intro round state path told below wide reached
        rw [levelsFrom_length, List.length_map] at wide ⊢
        exact keeps count round state path told counts below wide reached
    · intro path told reached
      obtain ⟨final, ended, rfl⟩ := end_of_map reached
      have wide := roundsFrom_width _ _ _ carried.length count
        (fun round state path told below wide reached =>
          (keeps count round state path told counts below wide reached).1)
        count 0 _ path final (by omega) (by simp [startIs, startLong]) ended
      refine ⟨numbered.bindAll has binds, ?_, readerNumbered.bindAll _ binds, ?_⟩
      · rw [levels]
        simp [levelsFrom_length, long, wide]
      · rw [readerLevels]
        simp [levelsFrom_length, readerLong, wide]

/-- **A loop from the fact of each node of its body**: where every node of the body is followed at
all indices and scopes, the loop is followed at levels where neither group holds a sequence that it
reads. -/
theorem follows_loop_each (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (bound : Size) (carried : List Carried) (over : List Nat) (text : Protocol)
    (binds : List Bound) (wire : List Ty) (nodes : List LayoutNode) (positions : List Nat)
    (indices : List Nat) (naturals : site.place.naturals = site.bench.naturals)
    (binding : bindsLoop has carried binds = true)
    (readerBinding : bindsLoop (fun _ => false) carried binds = true) (scope : Scope I Kept)
    (starts : reaches has scope.1.length carried (carried.map (·.initial)) = true)
    (yielded : reaches has (scope.1.length + over.length + carried.length + boundBy nodes) carried
      positions = true) (names reader : GroupLevels)
    (unread : ∀ position ∈ over, names.holds position = false)
    (readerUnread : ∀ position ∈ over, reader.holds position = false)
    (each : ∀ node ∈ nodes, ∀ (indices : List Nat) (scope : Scope I Kept),
      NodeFollows site children has indices node scope) :
    NodeFollowsAt site children has indices
      (.node (.loop bound carried over text) binds wire [.mk nodes positions]) names reader scope :=
  follows_loop site children has bound carried over text binds wire nodes positions indices naturals
    binding readerBinding scope starts yielded names reader unread readerUnread
    fun count round _ _ _ _ after readerAfter steps readerSteps mine theirs fits =>
      follows_all site children has nodes (round :: (count - round - 1) :: indices)
        (fun node member names reader after readerAfter steps readerSteps scope =>
          each node member _ scope names reader after readerAfter steps readerSteps)
        _ _ after readerAfter steps readerSteps mine theirs _ fits

/-! ## What typing gives -/

section Typing

/-- **The node that typing makes of a loop**: it has one body, whose nodes typing made; it binds
what a loop binds, seen by any group; every carried value starts at a value of the context, and is
yielded from one of the context after the body. -/
theorem checkStep_loop {d : Description} {allowed : Holders} {indices : Nat} {bound : Size}
    {carried : List Carried} {over : List Nat} {steps : List Step} {positions : List Nat}
    {context : List Bound} {node : LayoutNode}
    (typed : Joint.checkStep d allowed indices (.loop bound carried over (.mk steps positions))
      context = .ok node) :
    ∃ binds wire nodes inner last,
      node = .node (.loop bound carried over (.mk steps positions)) binds wire
        [.mk nodes positions] ∧
      Joint.checkSteps d .everyone (indices + 2) steps inner = .ok (nodes, last) ∧
      inner.length = context.length + over.length + carried.length ∧
      (∀ has, bindsLoop has carried binds = true) ∧
      (∀ value ∈ carried, value.initial < context.length) ∧
      ∀ pair ∈ carried.zip positions, pair.2 < last.length := by
  simp only [Joint.checkStep] at typed
  obtain ⟨_, _, typed⟩ := ok_of_bind typed
  obtain ⟨inner, entered, typed⟩ := ok_of_bind typed
  obtain ⟨⟨nodes, last⟩, stepped, typed⟩ := ok_of_bind typed
  obtain ⟨_, _, typed⟩ := ok_of_bind typed
  obtain ⟨_, yielded, typed⟩ := ok_of_bind typed
  obtain ⟨_, _, typed⟩ := ok_of_bind typed
  cases typed
  unfold Joint.enterLoop at entered
  obtain ⟨_, _, entered⟩ := ok_of_bind entered
  obtain ⟨_, starts, entered⟩ := ok_of_bind entered
  obtain ⟨items, read, entered⟩ := ok_of_bind entered
  cases entered
  refine ⟨_, _, nodes, _, last, rfl, stepped, ?_, fun has => ?_, fun value member => ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_map,
      Demonstrandum.Source.Round.mapM_length read]
    omega
  · simp [bindsLoop, Holders.heldBy, Function.comp_def]
  · have passed := Demonstrandum.Source.Round.forM_ok starts value member
    obtain ⟨_, _, passed⟩ := ok_of_bind passed
    obtain ⟨_, _, passed⟩ := ok_of_bind passed
    obtain ⟨_, held, _⟩ := ok_of_bind passed
    have holds := demand_ok held
    unfold Joint.heldBy at holds
    split at holds
    · next here => exact (List.getElem?_eq_some_iff.mp here).1
    · cases holds
  · rintro ⟨value, position⟩ member
    have swapped : (position, value) ∈ positions.zip carried := by
      rw [← List.zip_swap]
      exact List.mem_map.mpr ⟨_, member, rfl⟩
    have holds := List.all_eq_true.mp (demand_ok yielded) _ swapped
    simp only [Joint.matchesAt] at holds
    split at holds
    · next here => exact (List.getElem?_eq_some_iff.mp here).1
    · cases holds

end Typing

end

end Demonstrandum.Source.Law
