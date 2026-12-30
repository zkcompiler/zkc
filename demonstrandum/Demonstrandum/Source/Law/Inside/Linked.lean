module

public import Demonstrandum.Source.Law.Follows.Call
public import Demonstrandum.Source.Law.Follows.Straight
public import Demonstrandum.Source.Law.Inside.Plain
import Demonstrandum.Source.Law.Whole.Transfer
import Demonstrandum.Source.Round.Steps

/-!
# The interaction of a description that calls linked protocols is inside its whole

The public steps of the description are straight nodes, calls of linked protocols and loops of
these, to any depth.

`follows_built`: the induction over nodes and loops, for a kind of node that is followed at the
scopes of which something stands, not at every scope. It has one check of the nodes (`built`), at
who holds each value in scope, as typing counts them. So a loop may read sequences that neither
group holds.

`Whole.inside_start`: `Whole.inside_plain` with the body asked at the scopes that a claim starts,
and at no other.

`Whole.inside_linked`: the interaction of the export is inside the joint meaning of its nodes, from
one check of the nodes and from what a caller takes of the exports that the description calls
(`Callee`).
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum
open Demonstrandum.Source.Round (startOf layout_root view_root marked_ok filter_verifiers)

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-! ## Who holds the values in scope -/

/-- Who holds the value at a position of a scope: everyone where the scope has none there. -/
def holdersAt (context : List Holders) (position : Nat) : Holders :=
  context[position]?.getD .everyone

/-- **A group holds no value at some positions** of a scope. It is asked of the group alone: a value
that the group does not hold is not everyone's (`heldBy_none`), so the view of no role does not hold
it either. -/
def unheld (has : Nat → Bool) (context : List Holders) (over : List Nat) : Bool :=
  over.all fun position => !(holdersAt context position).heldBy has

/-- **Who holds the values in the body of a loop**, as typing has them (`Joint.enterLoop`): the
carried values, the last first; the items, the last first, each with the holders of its sequence;
and what stands around the loop. -/
def loopContext (carried : List Carried) (over : List Nat) (context : List Holders) :
    List Holders :=
  (carried.map (·.holders)).reverse ++ ((over.map (holdersAt context)).reverse ++ context)

theorem loopContext_length (carried : List Carried) (over : List Nat) (context : List Holders) :
    (loopContext carried over context).length =
      context.length + over.length + carried.length := by
  simp only [loopContext, List.length_append, List.length_reverse, List.length_map]
  omega

/-- What a group does not hold is not everyone's, so the view of no role does not hold it. -/
theorem heldBy_none {has : Nat → Bool} : ∀ {holders : Holders}, holders.heldBy has = false →
    holders.heldBy (fun _ => false) = false
  | .everyone, held => held
  | .roles _, _ => by simp [Holders.heldBy]

/-- **The two groups hold what the holders say**: a value has a level for the group just where one
of its roles holds it, and for the reader, who is no role, just where everyone does. -/
def Holding (has : Nat → Bool) (context : List Holders) (names reader : GroupLevels) : Prop :=
  names.levels.map Option.isSome = context.map (·.heldBy has) ∧
    reader.levels.map Option.isSome = context.map (·.heldBy fun _ => false)

theorem bindMarks_held (marks : List Bool) (names : GroupLevels) :
    (marks.foldl GroupLevels.bind names).levels.map Option.isSome =
      marks.reverse ++ names.levels.map Option.isSome := by
  rw [bindMarks_levels, List.map_append, List.map_reverse, levelsFrom_isSome]

theorem bindAll_held (has : Nat → Bool) (names : GroupLevels) : ∀ binds : List Bound,
    (names.bindAll has binds).levels.map Option.isSome =
      (binds.map (·.holders)).map (·.heldBy has) ++ names.levels.map Option.isSome
  | [] => rfl
  | bound :: rest => by
    show ((names.bindAll has rest).bind (bound.holders.heldBy has)).levels.map Option.isSome = _
    have others := bindAll_held has names rest
    cases held : bound.holders.heldBy has <;> simp [GroupLevels.bind, others, held]

/-- A group holds a value just where it has a level. -/
theorem holds_of_isSome {has : Nat → Bool} {context : List Holders} {names : GroupLevels}
    (same : names.levels.map Option.isSome = context.map (·.heldBy has)) {position : Nat}
    (without : (holdersAt context position).heldBy has = false) : names.holds position = false := by
  have here : (names.levels[position]?).map Option.isSome =
      (context[position]?).map (·.heldBy has) := by
    rw [← List.getElem?_map, ← List.getElem?_map, same]
  unfold holdersAt at without
  unfold GroupLevels.holds
  cases found : names.levels[position]? with
  | none => rfl
  | some level =>
    cases level with
    | none => rfl
    | some level =>
      rw [found] at here
      cases stands : context[position]? with
      | none => rw [stands] at here; cases here
      | some holders =>
        rw [stands] at here without
        exact (Option.some.inj here).trans without

section

variable {has : Nat → Bool} {context : List Holders} {names reader : GroupLevels}

theorem Holding.length (holding : Holding has context names reader) :
    names.levels.length = context.length := by
  simpa using congrArg List.length holding.1

/-- After a node each of its values is held as it says. -/
theorem Holding.binds (holding : Holding has context names reader) (binds : List Bound) :
    Holding has (binds.map (·.holders) ++ context) (names.bindAll has binds)
      (reader.bindAll (fun _ => false) binds) := by
  constructor <;> rw [bindAll_held, List.map_append]
  · rw [holding.1]
  · rw [holding.2]

/-- Neither group holds a sequence that the group does not hold. -/
theorem Holding.unread (holding : Holding has context names reader) {over : List Nat}
    (without : unheld has context over = true) :
    (∀ position ∈ over, names.holds position = false) ∧
      ∀ position ∈ over, reader.holds position = false := by
  have each : ∀ position ∈ over, (holdersAt context position).heldBy has = false :=
    fun position member => by simpa using List.all_eq_true.mp without position member
  exact ⟨fun position member => holds_of_isSome holding.1 (each position member),
    fun position member => holds_of_isSome holding.2 (heldBy_none (each position member))⟩

/-- In a loop that reads no sequence which the group holds, neither group holds an item. -/
theorem Holding.loop (holding : Holding has context names reader) {over : List Nat}
    (without : unheld has context over = true) (carried : List Carried) :
    Holding has (loopContext carried over context)
      (((over.map fun _ => false) ++
        carried.map (·.holders.heldBy has)).foldl GroupLevels.bind names)
      (((over.map fun _ => false) ++
        carried.map (·.holders.heldBy fun _ => false)).foldl GroupLevels.bind reader) := by
  have each : ∀ position ∈ over, (holdersAt context position).heldBy has = false :=
    fun position member => by simpa using List.all_eq_true.mp without position member
  have items : over.map (fun position => (holdersAt context position).heldBy has) =
      over.map fun _ => false := List.map_congr_left each
  have shown : over.map (fun position => (holdersAt context position).heldBy fun _ => false) =
      over.map fun _ => false := List.map_congr_left fun position member =>
        heldBy_none (each position member)
  constructor <;> rw [bindMarks_held] <;>
    simp only [loopContext, List.map_append, List.map_reverse, List.map_map, Function.comp_def,
      List.reverse_append, List.append_assoc]
  · rw [items, holding.1]
  · rw [shown, holding.2]

end

/-- **The two groups hold at the start what the bounds of the start say.** -/
theorem Holding.start (has : Nat → Bool) (bounds : List Bound) :
    Holding has (bounds.map (·.holders)) (GroupLevels.bindAll ⟨[], 0⟩ has bounds)
      (GroupLevels.bindAll ⟨[], 0⟩ (fun _ => false) bounds) := by
  constructor <;> rw [bindAll_held] <;> exact List.append_nil _

/-- A layout starts with what the signature says. -/
theorem start_of_layout {source : Description} {layout : Layout}
    (laid : source.layout = .ok layout) : layout.start = startOf source.signature := by
  obtain ⟨_, _, _, _, _, -, rfl, -, -⟩ := layout_root laid
  rfl

/-! ## One check of nodes and loops -/

mutual

/-- **A node built of covered nodes and loops**, at who holds each value in scope (`context`): one
that the check `covered` accepts at as many values, or a loop that reads no sequence which the group
holds, binds what a loop binds for the group and for no role, starts and yields the values that the
group does not hold in scope, and has one body, whose nodes are again built so. A loop may
read a sequence that neither group holds: the views of both then read none, and the item is in
neither. -/
def built (covered : Nat → LayoutNode → Bool) (has : Nat → Bool) (context : List Holders) :
    LayoutNode → Bool
  | .node step binds wire blocks =>
    covered context.length (.node step binds wire blocks) ||
      match step, blocks with
      | .loop _ carried over _, [body] =>
        unheld has context over && bindsLoop has carried binds &&
          bindsLoop (fun _ => false) carried binds &&
          reaches has context.length carried (carried.map (·.initial)) &&
          builtBlock covered has (loopContext carried over context) carried body
      | _, _ => false
termination_by structural node => node

/-- The same of nodes in turn, each at the values that those before it leave in scope. -/
def builtAll (covered : Nat → LayoutNode → Bool) (has : Nat → Bool) (context : List Holders) :
    List LayoutNode → Bool
  | [] => true
  | node :: rest =>
    built covered has context node &&
      builtAll covered has (node.binds.map (·.holders) ++ context) rest
termination_by structural nodes => nodes

/-- The same of the body of a loop, and of what it yields. -/
def builtBlock (covered : Nat → LayoutNode → Bool) (has : Nat → Bool) (context : List Holders)
    (carried : List Carried) : LayoutBlock → Bool
  | .mk nodes positions =>
    builtAll covered has context nodes &&
      reaches has (context.length + boundBy nodes) carried positions
termination_by structural block => block

end

/-- A node is a loop of one body, or the check takes it as it is. -/
theorem loop_or_built (covered : Nat → LayoutNode → Bool) (has : Nat → Bool)
    (context : List Holders) (node : LayoutNode) :
    (∃ bound carried over text binds wire nodes positions,
      node = .node (.loop bound carried over text) binds wire [.mk nodes positions]) ∨
    built covered has context node = covered context.length node := by
  obtain ⟨step, binds, wire, blocks⟩ := node
  by_cases loop : ∃ bound carried over text body, step = .loop bound carried over text ∧
      blocks = [body]
  · obtain ⟨bound, carried, over, text, ⟨nodes, positions⟩, rfl, rfl⟩ := loop
    exact .inl ⟨bound, carried, over, text, binds, wire, nodes, positions, rfl⟩
  · refine .inr ?_
    unfold built
    split
    · exact absurd ⟨_, _, _, _, _, rfl, rfl⟩ loop
    · exact Bool.or_false _

/-! ## The scope grows -/

/-- An end is no end of a rejection. -/
theorem no_end {CoinType : Type} [DecidableEq CoinType] {Coin : CoinType → Type} {α : Type}
    {path : Path Message CoinType Coin} {last : α}
    (reached : (Hearing.reject : Hearing Message CoinType Coin α).advance path =
      some (.done last)) : False := by
  cases path <;> simp [Hearing.advance] at reached

theorem end_of_given {α : Type} {given : Option α}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {last : α}
    (reached : (givenHearing given : Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α).advance
      path = some (.done last)) : given = some last := by
  cases given with
  | none => exact (no_end reached).elim
  | some value => exact congrArg some (end_of_done reached)

theorem end_of_heard {hearing : Kept → Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Kept)} {scope : Scope I Kept}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {told : Told I Kept}
    (reached : (heardWhole hearing scope).advance path = some (.done told)) :
    ∃ more, told.scope.1 = more ++ scope.1 := by
  obtain ⟨heard, _, rfl⟩ := end_of_map reached
  exact ⟨[heard.1], rfl⟩

/-- **A node puts values on the scope and changes none**: the scope at an end has the values of
the scope before, after more. -/
theorem meaning_grows (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (node : LayoutNode) (indices : List Nat) (scope : Scope I Kept)
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {told : Told I Kept}
    (reached : (meaning site children node indices scope).advance path = some (.done told)) :
    ∃ more, told.scope.1 = more ++ scope.1 := by
  obtain ⟨step, binds, wire, blocks⟩ := node
  unfold meaning at reached
  cases step <;> dsimp only at reached
  case own | perform =>
    obtain rfl := end_of_done reached
    exact ⟨[.tuple []], rfl⟩
  case shared action =>
    obtain ⟨value, _, rfl⟩ := Option.map_eq_some_iff.mp (end_of_given reached)
    exact ⟨[value], rfl⟩
  case send _ type _ =>
    cases stands : nodeAt (I := I) site.place.environment.families site.place.naturals indices
      Core.receive.key ⟨[], [type]⟩ with
    | none =>
      rw [stands] at reached
      exact (no_end reached).elim
    | some operation =>
      rw [stands] at reached
      exact end_of_heard reached
  case coin _ type =>
    cases stands : nodeAt (I := I) site.place.environment.families site.place.naturals indices
      Core.coin.key ⟨[], [type]⟩ with
    | none =>
      rw [stands] at reached
      exact (no_end reached).elim
    | some operation =>
      rw [stands] at reached
      exact end_of_heard reached
  case tell =>
    obtain rfl := end_of_done reached
    exact ⟨[], rfl⟩
  case loop bound carried over text =>
    rcases blocks with _ | ⟨body, _ | ⟨other, rest⟩⟩
    · exact (no_end reached).elim
    · cases counts : sized site.bench.naturals indices bound with
      | error which =>
        rw [counts] at reached
        exact (no_end reached).elim
      | ok count =>
        rw [counts] at reached
        obtain ⟨final, _, rfl⟩ := end_of_map reached
        exact ⟨.sequence final.2.2.toArray :: final.1.1.reverse, rfl⟩
    · exact (no_end reached).elim
  case invoke protocol naturals players claim witnesses output results transcript =>
    cases counts : naturals.mapM (sized site.bench.naturals indices) with
    | error which =>
      rw [counts] at reached
      exact (no_end reached).elim
    | ok sizes =>
      rw [counts] at reached
      dsimp only at reached
      cases found : children protocol sizes with
      | none =>
        rw [found] at reached
        exact (no_end reached).elim
      | some entry =>
        rw [found] at reached
        obtain ⟨child, played⟩ := entry
        dsimp only [Whole.called] at reached
        cases here : scope.1[claim]? with
        | none =>
          rw [here] at reached
          exact (no_end reached).elim
        | some value =>
          rw [here] at reached
          obtain ⟨packet, _, rfl⟩ := end_of_map reached
          exact ⟨(spread (.tuple []) played (resultsAt (played.count true) packet.1)).reverse ++
            [outputOf packet.1, wireOf packet.1], by simp⟩
  all_goals exact (no_end reached).elim

/-! ## The induction -/

section Induction

variable (site : Site I Inner Message Kept) (children : Children I Message Kept)
  (has : Nat → Bool) (stands : List (Val I.carrier) → Prop) (covered : Nat → LayoutNode → Bool)

mutual

/-- **A node built of covered nodes and loops is followed** at a scope of which `stands` holds and
at levels where the two groups hold what the check reads (`Holding`), where every covered node is
followed, and `stands` holds of more values where it holds of some. -/
theorem follows_built_node (grows : ∀ more values, stands values → stands (more ++ values))
    (fact : ∀ depth node, covered depth node = true → ∀ (indices : List Nat)
      (scope : Scope I Kept), scope.1.length = depth → stands scope.1 →
        NodeFollows site children has indices node scope)
    (naturals : site.place.naturals = site.bench.naturals) :
    ∀ (node : LayoutNode) (indices : List Nat) (scope : Scope I Kept) (context : List Holders)
      (names reader : GroupLevels), built covered has context node = true →
        Holding has context names reader → stands scope.1 →
          NodeFollowsAt site children has indices node names reader scope
  | node, indices, scope, context, names, reader, accepted, holding, standing => by
    intro after readerAfter steps readerSteps mine theirs fits
    have deep : scope.1.length = context.length := fits.2.1.symm.trans holding.length
    rcases loop_or_built covered has context node with
      ⟨bound, carried, over, text, binds, wire, nodes, positions, shape⟩ | same
    · have within := follows_built grows fact naturals nodes
      subst shape
      unfold built at accepted
      rcases Bool.or_eq_true_iff.mp accepted with known | looped
      · exact fact _ _ known indices scope deep standing _ _ _ _ _ _ mine theirs fits
      · simp only [Bool.and_eq_true, builtBlock, loopContext_length, ← deep] at looped
        obtain ⟨⟨⟨⟨without, binding⟩, readerBinding⟩, starts⟩, inside, yielded⟩ := looped
        obtain ⟨unread, readerUnread⟩ := holding.unread without
        exact follows_loop site children has bound carried over text binds wire nodes positions
          indices naturals binding readerBinding scope starts yielded names reader unread
          readerUnread (fun count round state _ _ _ => within _ _ _ _ _ inside
            (holding.loop without carried) (grows _ _ (grows _ _ standing))) _ _ _ _ mine theirs
          fits
    · exact fact _ _ (same.symm.trans accepted) indices scope deep standing _ _ _ _ _ _ mine theirs
        fits
termination_by node => sizeOf node
decreasing_by
  subst shape
  simp only [LayoutNode.node.sizeOf_spec, LayoutBlock.mk.sizeOf_spec, List.cons.sizeOf_spec]
  omega

/-- **Nodes built of covered nodes and loops are followed in turn** at a scope of which `stands`
holds and at levels where the two groups hold what the check reads, and the groups stand at every
end. -/
theorem follows_built (grows : ∀ more values, stands values → stands (more ++ values))
    (fact : ∀ depth node, covered depth node = true → ∀ (indices : List Nat)
      (scope : Scope I Kept), scope.1.length = depth → stands scope.1 →
        NodeFollows site children has indices node scope)
    (naturals : site.place.naturals = site.bench.naturals) :
    ∀ (nodes : List LayoutNode) (indices : List Nat) (scope : Scope I Kept)
      (context : List Holders) (names reader : GroupLevels),
      builtAll covered has context nodes = true → Holding has context names reader →
        stands scope.1 → NodesFollowAt site children has indices nodes names reader scope
  | [], indices, scope, _, names, reader, _, _, _ => by
    intro after readerAfter steps readerSteps mine theirs fits
    exact follows_all site children has [] indices (fun _ absent => nomatch absent) names reader
      after readerAfter steps readerSteps mine theirs scope fits
  | node :: rest, indices, scope, context, names, reader, accepted, holding, standing => by
    intro after readerAfter steps readerSteps mine theirs fits
    simp only [builtAll, Bool.and_eq_true] at accepted
    obtain ⟨first, middle, others, here, onward, rfl⟩ := views_cons mine
    obtain ⟨readerFirst, readerMiddle, readers, readerHere, readerOnward, rfl⟩ := views_cons theirs
    obtain ⟨follows, stand⟩ := follows_built_node grows fact naturals node indices scope context
      names reader accepted.1 holding standing middle readerMiddle first readerFirst here readerHere
      fits
    have held : Holding has (node.binds.map (·.holders) ++ context) middle readerMiddle :=
      view_after here ▸ view_after readerHere ▸ holding.binds node.binds
    have next := fun path told reached =>
      have fitted := stand path told reached
      have still : stands told.scope.1 := by
        obtain ⟨more, same⟩ := meaning_grows site children node indices scope reached
        exact same ▸ grows more _ standing
      follows_built grows fact naturals rest indices told.scope _ middle readerMiddle accepted.2
        held still after readerAfter others readers onward readerOnward fitted
    simp only [meaningAll]
    refine ⟨follows.andThen fun path told reached => (next path told reached).1, ?_⟩
    intro path told reached
    obtain ⟨front, back, between, final, _, left, right, rfl⟩ := end_of_andThen reached
    exact (next front between left).2 back final right
termination_by nodes => sizeOf nodes

end

end Induction

/-! ## The root, from the scopes that a claim starts -/

/-- **The interaction of an export is inside the whole of its body**, where the steps of the two
views of the body follow the whole from the scope that each claim starts, and the groups stand at
every end. It is `Whole.inside_plain` with less asked of the body: nothing is asked of it at a scope
that no claim starts. -/
theorem Whole.inside_start (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    {exported : Exported vocabulary} {sizes : List Nat} {layout : Layout}
    (laid : exported.description.source.layout = .ok layout)
    (runs : runsAt vocabulary exported.description exported.description.source.signature.verifiers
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
      ∀ claim : Val I.carrier,
        let scope : Scope I Unit :=
          (startScope exported.description.source.signature.roles.length claim, ())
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
  obtain ⟨follows, ends⟩ := body _ _ _ _ stepsViewed readerViewed claim (fits_start _ _ _ claim)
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

/-! ## The calls of a linked description -/

/-- Values that a description starts with, after more: the empty tuple a role and the claim. -/
def Started (roles : Nat) (values : List (Val I.carrier)) : Prop :=
  ∃ more claim, values = more ++ startScope roles claim

theorem Started.grows {roles : Nat} (more values : List (Val I.carrier))
    (started : Started roles values) : Started roles (more ++ values) := by
  obtain ⟨before, claim, rfl⟩ := started
  exact ⟨more ++ before, claim, (List.append_assoc ..).symm⟩

/-- **The witnesses that a group names in a call are among the witnesses that the description
starts with**, at `depth` values in scope. -/
def namesStart (has : Nat → Bool) (roles depth : Nat) : LayoutNode → Bool
  | .node (.invoke _ _ players _ witnesses _ _ _) _ _ _ =>
    ((players.map has).zip witnesses).all fun pair =>
      !pair.1 || (decide (depth ≤ pair.2 + (roles + 1)) && decide (pair.2 + 1 < depth))
  | _ => false

/-- A witness that the description starts with is the empty tuple. -/
theorem Started.witness {roles position : Nat} {values : List (Val I.carrier)}
    (started : Started roles values) (above : values.length ≤ position + (roles + 1))
    (below : position + 1 < values.length) : values[position]? = some (.tuple []) := by
  obtain ⟨more, claim, rfl⟩ := started
  simp only [List.length_append, startScope, List.length_reverse, List.length_cons,
    List.length_replicate] at above below
  rw [List.getElem?_append_right (by omega), startScope, List.reverse_cons,
    List.reverse_replicate, List.getElem?_append_left (by simp; omega),
    List.getElem?_replicate_of_lt (by omega)]

/-- What a group names in such a call is an empty tuple for each role that it plays. -/
theorem named_start {has : Nat → Bool} {roles : Nat} {players witnesses : List Nat}
    {values : List (Val I.carrier)} (started : Started roles values)
    (enough : players.length ≤ witnesses.length)
    (accepted : (((players.map has).zip witnesses).all fun pair => !pair.1 ||
      (decide (values.length ≤ pair.2 + (roles + 1)) &&
        decide (pair.2 + 1 < values.length))) = true) :
    namedBy (.tuple []) has players witnesses values =
      List.replicate ((players.map has).count true) (.tuple []) := by
  refine List.eq_replicate_iff.mpr ⟨namedBy_length _ enough _, fun value member => ?_⟩
  obtain ⟨pair, among, rfl⟩ := List.mem_map.mp member
  obtain ⟨inside, held⟩ := List.mem_filter.mp among
  have holds := List.all_eq_true.mp accepted pair inside
  simp only [held, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at holds
  rw [started.witness holds.1 holds.2]
  rfl

/-- The called protocols of a linked description, from the exports that it links and the leading
sizes of each: the interaction of the export at what is kept, and its public verifiers. -/
def childrenOf (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (exports : List (Exported vocabulary × List Nat)) : Children I Message Kept :=
  fun slot sizes => (exports[slot]?).map fun entry =>
    (entry.1.detailedAt I read keeping (entry.2 ++ sizes),
      (List.range entry.1.description.source.signature.roles.length).map
        entry.1.description.source.signature.verifiers.contains)

/-- **A node that calls a linked protocol**, for the public verifiers of the caller: it is a call;
its slot has an export, whose roles it names in order; the players are roles of the caller; the
roles that the caller's public verifiers play are the export's public verifiers; and the sizes are
as many as the export takes. -/
def callsLinked (signature : DescriptionSignature)
    (exports : List (Exported vocabulary × List Nat)) (node : LayoutNode) : Bool :=
  calls signature.verifiers.contains node && match node with
    | .node (.invoke protocol naturals players _ _ _ _ _) _ _ _ =>
      match exports[protocol]? with
      | some (child, leading) =>
        players == List.range child.description.source.signature.roles.length &&
          players.all (· < signature.roles.length) &&
          groupBelow signature.verifiers players ==
            child.description.source.signature.verifiers &&
          leading.length + naturals.length == naturalsOf child.description
      | none => false
    | _ => false

/-- **The exports that a linked description calls**: as many as its protocols, each with its
protocol's description and the values of its leading sizes. -/
abbrev Links (own : List Nat) (protocols : List (ResolvedDescription × List Size))
    (exports : List (Exported vocabulary × List Nat)) : Prop :=
  List.Forall₂ (fun link entry => link.1 = entry.1.description ∧
    link.2.mapM (sized own []) = .ok entry.2) protocols exports

section Linked

variable (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
  (source : Description) (own : Nat) (families : List Ty) (bindings : List (List OperationKey))
  (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
  (protocols : List (ResolvedDescription × List Size)) (given : List Nat)
  (counted : given.length = own + source.signature.naturals)
  (exports : List (Exported vocabulary × List Nat))
  (linked : Links (given.take own) protocols exports)
  (callee : ∀ entry ∈ exports, ∀ sizes : List Nat,
    (entry.2 ++ sizes).length = naturalsOf entry.1.description →
      ∀ claim, Callee (I := I) read keeping entry.1 (entry.2 ++ sizes) claim)

include counted linked callee

/-- **A call of a linked protocol is followed** at every list of indices and at a scope, where the
caller has of each export what it takes (`Callee`), and the export runs at the witnesses that the
scope has as at empty tuples (`reads`). -/
theorem follows_linked_at (protocol : Nat) (naturals : List Size) (players : List Nat)
    (claim : Nat) (witnesses : List Nat) (output : Ty) (results : List Ty) (transcript : Ty)
    (binds : List Bound) (wire : List Ty) (blocks : List LayoutBlock) (indices : List Nat)
    (scope : Scope I Kept)
    (accepted : callsLinked source.signature exports (.node (.invoke protocol naturals players
      claim witnesses output results transcript) binds wire blocks) = true)
    (reads : ∀ entry ∈ exports, (players.map source.signature.verifiers.contains).count true =
        entry.1.description.source.signature.verifiers.length →
      ∀ sizes : List Nat, (entry.2 ++ sizes).length = naturalsOf entry.1.description →
        ∀ value, entry.1.description.run I entry.1.description.source.signature.verifiers
            (entry.2 ++ (sizes ++
              List.range entry.1.description.source.signature.roles.length))
            (value :: namedBy (.tuple []) source.signature.verifiers.contains players witnesses
              scope.1) =
          entry.1.description.run I entry.1.description.source.signature.verifiers
            (entry.2 ++ (sizes ++
              List.range entry.1.description.source.signature.roles.length))
            (value :: entry.1.description.source.signature.verifiers.map fun _ => .tuple [])) :
    NodeFollows
      (siteOf I read keeping (.mk source own families bindings slots packages protocols) given)
      (childrenOf read keeping exports) source.signature.verifiers.contains indices
      (.node (.invoke protocol naturals players claim witnesses output results transcript) binds
        wire blocks) scope := by
  obtain ⟨call, known⟩ := Bool.and_eq_true_iff.mp accepted
  dsimp only at known
  split at known
  swap
  · cases known
  next child leading here =>
  simp only [Bool.and_eq_true, beq_iff_eq] at known
  obtain ⟨⟨⟨inOrder, roles⟩, below⟩, long⟩ := known
  obtain ⟨⟨_, leads⟩, link, rfl, evaluated⟩ : ∃ link : ResolvedDescription × List Size,
      protocols[protocol]? = some link ∧ link.1 = child.description ∧
        link.2.mapM (sized (given.take own) []) = .ok leading := by
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp here
    have within : protocol < protocols.length := linked.length_eq ▸ inside
    have both := List.Forall₂.get linked within inside
    simp only [List.get_eq_getElem, same] at both
    exact ⟨_, List.getElem?_eq_getElem within, both⟩
  have sameNaturals := (place_bench (I := I)
    (root := .mk source own families bindings slots packages protocols) (sizes := given) counted
    source.signature.verifiers (List.range source.signature.roles.length)).2
  refine follows_call _ (childrenOf read keeping exports) source.signature.verifiers.contains
    protocol naturals players claim witnesses output results transcript binds wire blocks indices
    sameNaturals call scope fun sizes counts =>
      ⟨child.detailedAt I read keeping (leading ++ sizes), ?_, fun value _ => ?_⟩
  · have marks := groupBelow_marks source.signature.verifiers players
    rw [below, show players.length = child.description.source.signature.roles.length by
      rw [inOrder, List.length_range]] at marks
    simp only [childrenOf, here, Option.map_some, marks]
  · have total : (leading ++ sizes).length = naturalsOf child.description := by
      rw [List.length_append, Demonstrandum.Source.Round.mapM_length counts, long]
    have among := List.mem_of_getElem? here
    have run := reads (child, leading) among (by rw [← groupBelow_length, below]) sizes total value
    exact CalledAt.linked (siteOf I read keeping
      (.mk source own families bindings slots packages protocols) given) source own families
      bindings slots packages protocols given rfl rfl counted protocol sizes players child leads
      leading (value, scope.2) link evaluated roles below _ (by
        rw [show leading ++ (sizes ++ players) = leading ++ (sizes ++
          List.range child.description.source.signature.roles.length) by rw [← inOrder]]
        exact run)
      (callee (child, leading) among sizes total _)

/-- **A call of a linked protocol is followed at a scope that begins with what the caller starts
with**, where the witnesses that its public verifiers name are the caller's own. Nothing is asked of
an export but what a caller takes of it. -/
theorem follows_linked (node : LayoutNode) (indices : List Nat) (scope : Scope I Kept)
    (accepted : callsLinked source.signature exports node = true)
    (named : namesStart source.signature.verifiers.contains source.signature.roles.length
      scope.1.length node = true)
    (started : Started source.signature.roles.length scope.1) :
    NodeFollows
      (siteOf I read keeping (.mk source own families bindings slots packages protocols) given)
      (childrenOf read keeping exports) source.signature.verifiers.contains indices node scope := by
  obtain ⟨step, binds, wire, blocks⟩ := node
  cases step
  case invoke protocol naturals players claim witnesses output results transcript =>
    have call := (Bool.and_eq_true_iff.mp accepted).1
    simp only [calls, Bool.and_eq_true, decide_eq_true_eq] at call
    refine follows_linked_at read keeping source own families bindings slots packages protocols
      given counted exports linked callee protocol naturals players claim witnesses output results
      transcript binds wire blocks indices scope accepted fun entry _ many sizes _ value => ?_
    rw [named_start started call.1.1.1 named, many, List.map_const']
  all_goals cases named

/-- **A call of a linked protocol is followed at every list of indices and every scope**, where the
public verifiers of each export run at any witnesses as at empty tuples (`unread`).
`Exported.CallableAt` does not say that of an export, and it is not true of each. -/
theorem follows_linked_anywhere
    (unread : ∀ entry ∈ exports, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ value witnesses,
        witnesses.length = entry.1.description.source.signature.verifiers.length →
          entry.1.description.run I entry.1.description.source.signature.verifiers
              (entry.2 ++ (sizes ++
                List.range entry.1.description.source.signature.roles.length))
              (value :: witnesses) =
            entry.1.description.run I entry.1.description.source.signature.verifiers
              (entry.2 ++ (sizes ++
                List.range entry.1.description.source.signature.roles.length))
              (value :: entry.1.description.source.signature.verifiers.map fun _ => .tuple []))
    (node : LayoutNode) (accepted : callsLinked source.signature exports node = true)
    (indices : List Nat) (scope : Scope I Kept) :
    NodeFollows
      (siteOf I read keeping (.mk source own families bindings slots packages protocols) given)
      (childrenOf read keeping exports) source.signature.verifiers.contains indices node scope := by
  obtain ⟨call, known⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨step, binds, wire, blocks⟩ := node
  cases step
  case invoke protocol naturals players claim witnesses output results transcript =>
    simp only [calls, Bool.and_eq_true, decide_eq_true_eq] at call
    exact follows_linked_at read keeping source own families bindings slots packages protocols
      given counted exports linked callee protocol naturals players claim witnesses output results
      transcript binds wire blocks indices scope accepted fun entry among many sizes total value =>
        unread entry among sizes total value _ ((namedBy_length _ call.1.1.1 _).trans many)
  all_goals cases known

end Linked

/-- What a description that calls linked protocols is built of, at `depth` values in scope: straight
nodes, and calls that pass on the witnesses that the description starts with. -/
def coveredBy (signature : DescriptionSignature)
    (exports : List (Exported vocabulary × List Nat)) (depth : Nat) (node : LayoutNode) : Bool :=
  straight signature.verifiers.contains node || (callsLinked signature exports node &&
    namesStart signature.verifiers.contains signature.roles.length depth node)

/-- **The root link of a description that calls linked protocols**, with answers fixed beforehand:
the interaction of its export is inside the joint meaning of its nodes from the claim, with the
exports that it calls in the places of its calls. Asked of the description: its layout, that the
two groups have views, and one check of its nodes: straight nodes, calls (`coveredBy`), and loops
of these to any depth. Asked of each export that it calls: what a caller takes of it, at every
claim, at sizes as many as it takes. -/
theorem Whole.inside_linked (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    {exported : Exported vocabulary} {given : List Nat}
    (counted : given.length = naturalsOf exported.description)
    {source : Description} {own : Nat} {families : List Ty} {bindings : List (List OperationKey)}
    {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)}
    (root : exported.description = .mk source own families bindings slots packages protocols)
    {exports : List (Exported vocabulary × List Nat)}
    (linked : Links (given.take own) protocols exports)
    (callee : ∀ entry ∈ exports, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
        Callee (I := I) read (fixedAnswers Message answers) entry.1 (entry.2 ++ sizes) claim)
    {layout : Layout} (laid : source.layout = .ok layout) {nodes : List LayoutNode}
    {position : Nat} {others : List Nat} (shape : layout.body = .mk nodes (position :: others))
    {group reader : View} (grouped : layout.view source.signature.verifiers = .ok group)
    (decided : layout.view [] = .ok reader)
    (accepted : builtAll (coveredBy source.signature exports) source.signature.verifiers.contains
      ((startOf source.signature).map (·.holders)) nodes = true) :
    (exported.interaction I read answers given).Inside
      (Whole.plain (meaningAll
        (siteOf I read (fixedAnswers Message answers) exported.description given)
        (childrenOf read (fixedAnswers Message answers) exports) nodes [])
        source.signature.roles.length position) := by
  obtain ⟨description, supported⟩ := exported
  dsimp only at root
  subst root
  obtain ⟨environment, naturals⟩ := place_bench (I := I) counted source.signature.verifiers
    (List.range source.signature.roles.length)
  refine Whole.inside_start (exported := ⟨_, supported⟩) (sizes := given) read answers laid
    (by simpa only [List.length_append, List.length_range, List.length_cons, List.length_map]
      using Demonstrandum.Source.Round.runsAt_verifiers (I := I) supported.1 counted (.tuple []))
    shape grouped decided _ fun steps readerSteps last readerLast mine theirs claim fits => ?_
  refine follows_built _ (childrenOf read (fixedAnswers Message answers) exports)
    source.signature.verifiers.contains (Started source.signature.roles.length)
    (coveredBy source.signature exports) Started.grows
    (fun depth node known indices scope deep started => ?_) naturals nodes [] _ _ _ _ accepted
    (start_of_layout laid ▸ .start _ _) ⟨[], claim, rfl⟩ last readerLast steps readerSteps mine
    theirs fits
  · subst deep
    rcases Bool.or_eq_true_iff.mp known with plain | call
    · exact follows_straight _ _ _ indices environment naturals (fun kept process => by
        show Settled (judgedBy I ((fixedAnswers Message answers).answers kept) process)
        rw [judgedBy_fixedAnswers]
        exact Option.some_ne_none _) node plain scope
    · exact follows_linked read (fixedAnswers Message answers) source own families bindings slots
        packages protocols given counted exports linked callee node indices scope
        (Bool.and_eq_true_iff.mp call).1 (Bool.and_eq_true_iff.mp call).2 started

end

end Demonstrandum.Source.Law
