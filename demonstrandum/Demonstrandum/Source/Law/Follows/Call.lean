module

public import Demonstrandum.Source.Law.Follows.Loop
public import Demonstrandum.Source.Round.Callable
import Demonstrandum.Source.Law.Inside.Plain
import Demonstrandum.Source.Law.Whole.Called

/-!
# A call follows the joint meaning

`follows_call`: a node that calls is followed at a scope, where the called protocol answers the call
at the claim and at the witnesses that the scope has (`CalledAt`).

`CalledAt.linked`: a protocol that a description links answers so, from what a caller takes of its
export (`Callee`): the output accepted is the packet's, the decision asks what is kept, and the
packet has its parts. These are of the run at the witnesses that a public verifier is given, the
empty tuples; that the run at the witnesses of the call is that one is asked beside them.

`checkStep_call`: the node that typing makes of a call passes the check of a node (`calls`).
`follows_call_anywhere`: a node that calls is followed at every scope, where the protocol answers at
any witnesses.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-! ## The check of a node -/

/-- **The values that a call's node binds are held as a call's are**, seen by a group: the wire and
the output by everyone, and after them the result of each role by who plays it. -/
def bindsCall (has : Nat → Bool) (players : List Nat) (binds : List Bound) : Bool :=
  binds.map (·.holders.heldBy has) == (players.map has).reverse ++ [true, true]

/-- **A node that calls**: it binds what a call binds, for the group and for no role, and has a
witness and a result type for each player. -/
def calls (has : Nat → Bool) : LayoutNode → Bool
  | .node (.invoke _ _ players _ witnesses _ results _) binds _ _ =>
    decide (players.length ≤ witnesses.length) && decide (players.length ≤ results.length) &&
      bindsCall has players binds && bindsCall (fun _ => false) players binds
  | _ => false

/-- What a group names as the witnesses of the roles of the called protocol that it plays: the
joint values at their positions. -/
def namedBy {α : Type} (other : α) (has : Nat → Bool) (players witnesses : List Nat)
    (values : List α) : List α :=
  (((players.map has).zip witnesses).filter (·.1)).map fun pair => (values[pair.2]?).getD other

/-! ## What a called protocol answers -/

/-- **A protocol answers a call** at a site, at the sizes of the call, its players, a claim with
what is kept there, and the values that the group names as witnesses.

- `returns`: what fills the slot of the protocol for these players, given the sizes, the addresses
  of the players, the claim and those witnesses, is heard as the child is at the claim.
- `judges`: the reader's decision at the slot asks at every packet reached what is kept there, and
  accepts what the child does.
- `selects`: an output that the child accepts is its packet's.
- `shaped`: a packet reached has its three parts, with `results` results. -/
structure CalledAt (site : Site I Inner Message Kept) (protocol : Nat) (sizes players : List Nat)
    (child : Child I Message Kept) (results : Nat) (claim : Val I.carrier × Kept)
    (witnesses : List (Val I.carrier)) : Prop where
  returns : ∃ filler addresses, site.place.child protocol players = some filler ∧
    players.mapM (site.place.addresses[·]?) = some addresses ∧
    site.keeping.hearing claim.2 (hearingOfBy I site.read
      (filler (sizes ++ addresses) (claim.1 :: witnesses))) = child.hearing claim
  judges : ∃ decides, site.bench.children[protocol]? = some decides ∧
    (∀ path packet, (child.hearing claim).advance path = some (.done packet) →
      Settled (judgedBy I (site.keeping.answers packet.2)
        (decides sizes claim.1 (wireOf packet.1)))) ∧
    ∀ packet result, judgedBy I (site.keeping.answers packet.2)
        (decides sizes claim.1 (wireOf packet.1)) = pure result.1 ∧ result.2 = packet.2 ↔
      child.accepts claim packet result
  selects : Selecting child (fun packet => (outputOf packet.1, packet.2)) claim
  shaped : ∀ path packet, (child.hearing claim).advance path = some (.done packet) →
    ∃ fields returned kept, packet.1 = .tuple [fields, returned, .tuple kept] ∧
      kept.length = results

/-! ## Levels and values of a call -/

theorem levelsFrom_isSome : ∀ (depth : Nat) (marks : List Bool),
    (levelsFrom depth marks).map Option.isSome = marks
  | _, [] => rfl
  | depth, true :: marks => congrArg (true :: ·) (levelsFrom_isSome (depth + 1) marks)
  | depth, false :: marks => congrArg (false :: ·) (levelsFrom_isSome depth marks)

theorem levelsFrom_none {marks : List Bool} (idle : ∀ mark ∈ marks, mark = false) :
    ∀ (depth : Nat), ∀ level ∈ levelsFrom depth marks, level = none := by
  induction marks with
  | nil => exact fun _ _ absent => nomatch absent
  | cons mark marks ih =>
    obtain rfl := idle mark List.mem_cons_self
    intro depth level member
    rcases List.mem_cons.mp member with rfl | inside
    · rfl
    · exact ih (fun other among => idle other (List.mem_cons_of_mem _ among)) depth level inside

/-- **Where the projection stands after a call**: the levels of the results that the group plays,
of the output and of the wire. -/
theorem bindAll_call {has : Nat → Bool} {players : List Nat} {binds : List Bound}
    (binding : bindsCall has players binds = true) (names : GroupLevels) :
    (names.bindAll has binds).levels =
      (levelsFrom (names.depth + 2) (players.map has)).reverse ++
        some (names.depth + 1) :: some names.depth :: names.levels := by
  have same := beq_iff_eq.mp binding
  have folded : names.bindAll has binds =
      (binds.map (·.holders.heldBy has)).foldr (fun held names => names.bind held) names := by
    rw [List.foldr_map]
    rfl
  rw [folded, same, List.foldr_append, List.foldr_reverse]
  exact bindMarks_levels (players.map has) ((names.bind true).bind true)

/-- **What a group has at its positions of the witnesses** is what it names of the joint values. -/
theorem marked_named {α : Type} (other : α) {names : GroupLevels} {joint : List α}
    (numbered : Numbered names.levels names.depth) (long : names.levels.length = joint.length) :
    ∀ (marks : List Bool) (positions : List Nat) {renamed : List Nat},
      names.marked marks positions = .ok renamed →
        valuesAt (valuesOf names.levels joint) renamed =
          some (((marks.zip positions).filter (·.1)).map fun pair =>
            (joint[pair.2]?).getD other)
  | [], [], _, marked => by
    cases marked
    rfl
  | true :: marks, position :: rest, _, marked => by
    simp only [GroupLevels.marked] at marked
    obtain ⟨first, here, marked⟩ := ok_of_bind marked
    obtain ⟨others, later, marked⟩ := ok_of_bind marked
    cases marked
    have holds := holds_valuesOf names.levels names.depth joint numbered long
    have same := holds.along position first here
    rw [List.getElem?_eq_getElem (holds.below here)] at same
    simp [valuesAt, List.getElem?_eq_getElem (holds.below here),
      marked_named other numbered long marks rest later, ← same]
  | false :: marks, _ :: rest, _, marked => by
    simp only [GroupLevels.marked] at marked
    simpa using marked_named other numbered long marks rest marked
  | [], _ :: _, _, marked => by cases marked
  | true :: _, [], _, marked => by cases marked
  | false :: _, [], _, marked => by cases marked

/-- The results that a call keeps are as many as the roles that the group plays. -/
theorem played_length {α : Type} : ∀ (marks : List Bool) (results : List α),
    marks.length ≤ results.length →
      (((marks.zip results).filter (·.1)).map (·.2)).length = marks.count true
  | [], _, _ => rfl
  | _ :: _, [], short => by simp at short
  | true :: marks, _ :: results, short => by
    simpa using played_length marks results (by simpa using short)
  | false :: marks, _ :: results, short => by
    simpa using played_length marks results (by simpa using short)

/-- What a group names is one value for each role that it plays. -/
theorem namedBy_length {α : Type} (other : α) {has : Nat → Bool} {players witnesses : List Nat}
    (enough : players.length ≤ witnesses.length) (values : List α) :
    (namedBy other has players witnesses values).length = (players.map has).count true := by
  have counted := played_length (players.map has) witnesses (by simpa using enough)
  simpa [namedBy] using counted

/-- A call whose sizes have no value ends the run. -/
theorem call_unsized (place : LocalPlace I) (indices : List Nat) (held : List (Val I.carrier))
    (protocol : Nat) (naturals : List Size) (players arguments : List Nat) {which : Ending}
    (unsized : naturals.mapM (sized place.naturals indices) = .error which) :
    ∃ ending, place.call indices held protocol naturals players arguments = exit ending := by
  unfold LocalPlace.call
  split
  · next chosen _ =>
    have all : (naturals ++ chosen.map Size.literal).mapM (sized place.naturals indices) =
        .error which := by
      rw [List.mapM_append, unsized]
      rfl
    unfold callMeaning
    rw [all]
    split
    · next found =>
      obtain ⟨_, _, found⟩ := ok_of_bind found
      cases found
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- What a node's view is made of where the node calls: the positions of the claim and of the
witnesses that the group names. -/
theorem view_call {has : Nat → Bool} {protocol : Nat} {naturals : List Size} {players : List Nat}
    {claim : Nat} {witnesses : List Nat} {output : Ty} {results : List Ty} {transcript : Ty}
    {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock} {names after : GroupLevels}
    {steps : List Local}
    (viewed : (LayoutNode.node (.invoke protocol naturals players claim witnesses output results
      transcript) binds wire blocks).view has names = .ok (steps, after)) :
    ∃ claimAt named, names.position claim = .ok claimAt ∧
      names.marked (players.map has) witnesses = .ok named ∧ after = names.bindAll has binds ∧
      steps = [.invoke protocol naturals players claimAt named (players.map has) output transcript
        ((((players.map has).zip results).filter (·.1)).map (·.2))] := by
  simp only [LayoutNode.view] at viewed
  obtain ⟨claimAt, claimed, viewed⟩ := ok_of_bind viewed
  obtain ⟨named, marked, viewed⟩ := ok_of_bind viewed
  cases viewed
  exact ⟨claimAt, named, claimed, marked, rfl, rfl⟩

/-! ## The call -/

/-- **A node that calls is followed at a scope.** The two views follow the node's meaning, and the
groups stand after it. Asked: one list of naturals at the place and the bench; that the node binds
what a call binds; and that, where the sizes of the call have values, `children` has a child there
whose played roles are those of the group, which answers the call at the claim in scope, what is
kept there and the witnesses that the group names. -/
theorem follows_call (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (protocol : Nat) (naturals : List Size) (players : List Nat) (claim : Nat)
    (witnesses : List Nat) (output : Ty) (results : List Ty) (transcript : Ty)
    (binds : List Bound) (wire : List Ty) (blocks : List LayoutBlock) (indices : List Nat)
    (same : site.place.naturals = site.bench.naturals)
    (accepted : calls has (.node (.invoke protocol naturals players claim witnesses output results
      transcript) binds wire blocks) = true) (scope : Scope I Kept)
    (called : ∀ sizes, naturals.mapM (sized site.bench.naturals indices) = .ok sizes →
      ∃ child, children protocol sizes = some (child, players.map has) ∧
        ∀ value, scope.1[claim]? = some value →
          CalledAt site protocol sizes players child ((players.map has).count true)
            (value, scope.2) (namedBy (.tuple []) has players witnesses scope.1)) :
    NodeFollows site children has indices
      (.node (.invoke protocol naturals players claim witnesses output results transcript) binds
        wire blocks) scope := by
  intro names reader after readerAfter steps readerSteps mine theirs fits
  simp only [calls, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨-, enough⟩, binding⟩, readerBinding⟩ := accepted
  obtain ⟨claimAt, named, claimed, marked, rfl, rfl⟩ := view_call mine
  obtain ⟨shownAt, readerNamed, shown, -, rfl, rfl⟩ := view_call theirs
  obtain ⟨numbered, long, readerNumbered, readerLong⟩ := fits
  cases counts : naturals.mapM (sized site.bench.naturals indices) with
  | error which =>
    have means : meaning site children (.node (.invoke protocol naturals players claim witnesses
        output results transcript) binds wire blocks) indices = fun _ => .reject := by
      unfold meaning
      simp only [counts]
    rw [means]
    refine ⟨?_, fun path told reached => by cases path <;> simp [Hearing.advance] at reached⟩
    obtain ⟨ending, ends⟩ := call_unsized site.place indices (valuesOf names.levels scope.1)
      protocol naturals players (claimAt :: named) (same ▸ counts)
    unfold Follows FollowsAt
    simp only [Local.runs, Local.run, frameOf, ends, bind_assoc, hearingOfBy_bind,
      hearingOfBy_exit, Whole.part]
    exact .reject
  | ok sizes =>
    obtain ⟨child, here, answers⟩ := called sizes counts
    have holds := holds_valuesOf names.levels names.depth scope.1 numbered long
    have readerHolds := holds_valuesOf reader.levels reader.depth scope.1 readerNumbered readerLong
    have live := holds.along claim claimAt claimed
    have seen := readerHolds.along claim shownAt shown
    rw [List.getElem?_eq_getElem (holds.below claimed)] at live
    obtain ⟨value, found⟩ : ∃ value, scope.1[claim]? = some value := ⟨_, live.symm⟩
    obtain ⟨⟨filler, addresses, filled, addressed, heard⟩, ⟨decides, linked, settled, judged⟩,
      selected, shaped⟩ := answers value found
    have means : meaning site children (.node (.invoke protocol naturals players claim witnesses
        output results transcript) binds wire blocks) indices =
          Whole.called child (players.map has) claim := by
      unfold meaning
      simp only [counts, here]
    have count := played_length (players.map has) results (by simpa using enough)
    rw [means]
    constructor
    · rw [bindAll_call binding, bindAll_call readerBinding]
      refine Follows.called (site := { site with indices := indices })
        (held := levelsFrom (names.depth + 2) (players.map has))
        (seen := levelsFrom (reader.depth + 2) (players.map fun _ => false))
        names.depth (names.depth + 1) reader.depth (reader.depth + 1) found
        (levelsFrom_isSome _ _) count (levelsFrom_none (by simp) _)
        (by simp [levelsFrom_length]) selected ?_ (by rw [count]; exact shaped) decides sizes
        linked counts (seen.trans found) settled judged
      rw [LocalPlace.call_filled site.place indices (valuesOf names.levels scope.1) protocol
        naturals players (claimAt :: named) filler sizes addresses
        (value :: namedBy (.tuple []) has players witnesses scope.1) filled (same ▸ counts)
        addressed ?_]
      · exact heard
      · have atClaim : (valuesOf names.levels scope.1)[claimAt]? = some value :=
          (holds.along claim claimAt claimed).trans found
        simp only [valuesAt, atClaim, marked_named (.tuple []) numbered long _ _ marked, namedBy]
    · intro path told reached
      simp only [Whole.called, found] at reached
      obtain ⟨packet, _, rfl⟩ := end_of_map reached
      refine ⟨numbered.bindAll has binds, ?_, readerNumbered.bindAll _ binds, ?_⟩
      · rw [bindAll_call binding]
        simp [levelsFrom_length, spread_length, long]
      · rw [bindAll_call readerBinding]
        simp [levelsFrom_length, spread_length, readerLong]

/-- **The same at every list of indices and every scope**, where the child answers the call at every
claim, everything kept and *every* list of as many witnesses as the group plays roles. That a
linked protocol does so is more than `Exported.CallableAt` says of one, and is not true of
each. -/
theorem follows_call_anywhere (site : Site I Inner Message Kept)
    (children : Children I Message Kept) (has : Nat → Bool)
    (same : site.place.naturals = site.bench.naturals)
    (answered : Nat → List Size → List Nat → Bool)
    (answers : ∀ protocol naturals players, answered protocol naturals players = true →
      ∀ sizes : List Nat, sizes.length = naturals.length →
        ∃ child, children protocol sizes = some (child, players.map has) ∧
          ∀ claim witnesses, witnesses.length = (players.map has).count true →
            CalledAt site protocol sizes players child ((players.map has).count true) claim
              witnesses)
    (node : LayoutNode)
    (accepted : (calls has node && match node with
      | .node (.invoke protocol naturals players _ _ _ _ _) _ _ _ =>
        answered protocol naturals players
      | _ => false) = true)
    (indices : List Nat) (scope : Scope I Kept) :
    NodeFollows site children has indices node scope := by
  obtain ⟨call, known⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨step, binds, wire, blocks⟩ := node
  cases step
  case invoke protocol naturals players claim witnesses output results transcript =>
    refine follows_call site children has protocol naturals players claim witnesses output results
      transcript binds wire blocks indices same call scope fun sizes counts => ?_
    obtain ⟨child, here, each⟩ := answers protocol naturals players known sizes
      (Demonstrandum.Source.Round.mapM_length counts)
    refine ⟨child, here, fun value _ => each (value, scope.2) _ (namedBy_length _ ?_ _)⟩
    simp only [calls, Bool.and_eq_true, decide_eq_true_eq] at call
    exact call.1.1.1
  all_goals cases known

/-! ## What typing gives -/

/-- **The node that typing makes of a call** is one that calls, for any group: the check
`calls` asks nothing of a typed description. -/
theorem checkStep_call {d : Description} {allowed : Holders} {indices protocol : Nat}
    {naturals : List Size} {players : List Nat} {claim : Nat} {witnesses : List Nat} {output : Ty}
    {results : List Ty} {transcript : Ty} {context : List Bound} {node : LayoutNode}
    (typed : Joint.checkStep d allowed indices (.invoke protocol naturals players claim witnesses
      output results transcript) context = .ok node) (has : Nat → Bool) :
    calls has node = true := by
  simp only [Joint.checkStep] at typed
  obtain ⟨_, _, typed⟩ := ok_of_bind typed
  obtain ⟨after, called, typed⟩ := ok_of_bind typed
  cases typed
  unfold Joint.invoke at called
  split at called
  swap
  · cases called
  obtain ⟨_, counts, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  obtain ⟨_, _, called⟩ := ok_of_bind called
  cases called
  have long := demand_ok counts
  simp only [Bool.and_eq_true, beq_iff_eq] at long
  obtain ⟨⟨_, witnessed⟩, resulted⟩ := long
  have binds : ∀ has : Nat → Bool, bindsCall has players
      (((players.zip results).reverse.map (fun (player, result) =>
        (⟨.roles [player], result⟩ : Bound)) ++ (⟨.everyone, output⟩ : Bound) ::
          (⟨.everyone, transcript⟩ : Bound) :: context).take (results.length + 2)) = true := by
    intro has
    have wide : ((players.zip results).reverse.map (fun (player, result) =>
        (⟨.roles [player], result⟩ : Bound))).length = results.length := by
      simp only [List.length_map, List.length_reverse, List.length_zip]
      omega
    have marks : (players.zip results).map (fun pair => has pair.1) = players.map has := by
      rw [show (fun pair : Nat × Ty => has pair.1) = has ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (by omega)]
    rw [List.take_append, List.take_of_length_le (wide.le.trans (Nat.le_add_right _ 2)), wide,
      Nat.add_sub_cancel_left]
    simp [bindsCall, Holders.heldBy, Function.comp_def, marks]
  simp only [calls, binds, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨witnessed.ge, resulted.ge⟩

/-! ## A linked protocol -/

/-- **What a caller takes of an export that it calls**, at a claim with what is kept there: the
last three parts of `Exported.CallableAt`. The first, how the hearing starts, is for an error and
not for this; it does not hold of an export whose first step is a call. -/
structure Callee (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (exported : Exported vocabulary) (sizes : List Nat) (claim : Val I.carrier × Kept) : Prop where
  selects : Selecting (exported.detailedAt I read keeping sizes)
    (fun packet => (outputOf packet.1, packet.2)) claim
  settled : exported.SettledAt I read keeping sizes claim
  shaped : ∀ path packet,
    ((exported.detailedAt I read keeping sizes).hearing claim).advance path =
        some (.done packet) →
      ∃ fields returned kept, packet.1 = .tuple [fields, returned, .tuple kept] ∧
        kept.length = exported.description.source.signature.verifiers.length

/-- An export that is callable at a claim (`Exported.CallableAt`) gives what a caller takes. -/
theorem Callee.of_callableAt {read : Reader I Inner} {keeping : Keeping I Inner Message Kept}
    {exported : Exported vocabulary} {sizes : List Nat} {claim : Val I.carrier × Kept}
    (callable : exported.CallableAt I read keeping sizes claim) :
    Callee read keeping exported sizes claim :=
  ⟨callable.selects, callable.settled, callable.shaped⟩

/-- The roles that a group plays below are as many as its marks. -/
theorem groupBelow_length (group players : List Nat) :
    (groupBelow group players).length = (players.map group.contains).count true := by
  have below : ∀ (players : List Nat) (start : Nat),
      (((players.zipIdx start).filter fun (player, _) => group.contains player).map
        Prod.snd).length = (players.map group.contains).count true := by
    intro players
    induction players with
    | nil => exact fun _ => rfl
    | cons player rest ih =>
      intro start
      have later := ih (start + 1)
      simp only [List.length_map] at later ⊢
      rw [List.zipIdx_cons, List.filter_cons, List.map_cons]
      cases group.contains player with
      | true => simpa using later
      | false => simpa using later
  exact below players 0

/-- The marks of a group's players are the roles below that it plays. -/
theorem groupBelow_marks (group players : List Nat) :
    (List.range players.length).map (groupBelow group players).contains =
      players.map group.contains := by
  refine List.ext_getElem (by simp) fun role inside within => ?_
  have among : role < players.length := by simpa using inside
  simp only [List.getElem_map, List.getElem_range]
  rw [Bool.eq_iff_iff, List.contains_iff_mem, groupBelow, List.mem_map]
  constructor
  · rintro ⟨⟨player, position⟩, member, rfl⟩
    obtain ⟨found, held⟩ := List.mem_filter.mp member
    have at_ := List.mem_zipIdx_iff_getElem?.mp found
    rw [List.getElem?_eq_getElem among] at at_
    have same : players[position] = player := Option.some.inj at_
    exact (congrArg _ same).trans held
  · intro held
    exact ⟨(players[role], role), List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem among), held⟩, rfl⟩

/-- **A linked protocol answers a call** of its caller. The site stands at the place and the bench
of the caller. Asked of the link: which protocol fills the slot, with its leading sizes; that the
players are roles of the caller; and that the roles of the protocol that the caller's public
verifiers play are the protocol's public verifiers. Asked of the call (`runs`): that the public
verifiers run at the players and the witnesses named as at the addresses `0, 1, …` and the empty
tuples, which is so as written where the call names its roles in order and the witnesses are empty
tuples. Asked of the protocol: what a caller takes of it at the claim. -/
theorem CalledAt.linked (site : Site I Inner Message Kept) (source : Description) (own : Nat)
    (families : List Ty) (bindings : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (protocols : List (ResolvedDescription × List Size)) (given : List Nat)
    (placed : site.place = placeOf I (.mk source own families bindings slots packages protocols)
      source.signature.verifiers (given ++ List.range source.signature.roles.length))
    (benched : site.bench =
      benchOf I (.mk source own families bindings slots packages protocols) given)
    (counted : given.length = own + source.signature.naturals) (protocol : Nat)
    (sizes players : List Nat) (child : Exported vocabulary) (leading : List Size)
    (leadingSizes : List Nat) (claim : Val I.carrier × Kept)
    (linked : protocols[protocol]? = some (child.description, leading))
    (leads : leading.mapM (sized (given.take own) []) = .ok leadingSizes)
    (roles : players.all (· < source.signature.roles.length) = true)
    (below : groupBelow source.signature.verifiers players =
      child.description.source.signature.verifiers)
    (witnesses : List (Val I.carrier))
    (runs : child.description.run I child.description.source.signature.verifiers
        (leadingSizes ++ (sizes ++ players)) (claim.1 :: witnesses) =
      child.description.run I child.description.source.signature.verifiers
        (leadingSizes ++ (sizes ++ List.range child.description.source.signature.roles.length))
        (claim.1 :: child.description.source.signature.verifiers.map fun _ => .tuple []))
    (callee : Callee site.read site.keeping child (leadingSizes ++ sizes) claim) :
    CalledAt site protocol sizes players
      (child.detailedAt I site.read site.keeping (leadingSizes ++ sizes))
      ((players.map source.signature.verifiers.contains).count true) claim witnesses := by
  have fits : own ≤ given.length := by omega
  have taken : (given ++ List.range source.signature.roles.length).take own = given.take own :=
    List.take_append_of_le_length fits
  have dropped : (given ++ List.range source.signature.roles.length).drop own =
      given.drop own ++ List.range source.signature.roles.length :=
    List.drop_append_of_le_length fits
  have held : (given.drop own).length = source.signature.naturals := by
    rw [List.length_drop]
    omega
  have addresses : site.place.addresses = List.range source.signature.roles.length := by
    rw [placed]
    simp only [placeOf, dropped, List.drop_left' held]
  refine ⟨⟨fun given values => child.description.run I
      (groupBelow source.signature.verifiers players) (leadingSizes ++ given) values,
      players, ?_, by rw [addresses]; exact addresses_range _ players roles, ?_⟩,
    ⟨fun given claim transcript =>
      linkedDecision I child.description (leadingSizes ++ given) claim transcript, ?_,
      callee.settled, fun _ _ => Iff.rfl⟩, callee.selects, ?_⟩
  · rw [placed]
    simp only [placeOf, taken,
      protocolRuns_at (I := I) (given.take own) protocols protocol child.description leading
        leadingSizes linked leads, Option.map_some]
  · simp only [Exported.detailedAt, below, runs, List.append_assoc]
  · rw [benched]
    exact linkedDecisions_at (I := I) (given.take own) protocols protocol child.description
      leading leadingSizes linked leads
  · rw [← groupBelow_length, below]
    exact callee.shaped

end

end Demonstrandum.Source.Law
