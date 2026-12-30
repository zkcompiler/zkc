module

public import Demonstrandum.Source.Law.Inside.Quiet
public import Demonstrandum.Source.Round.Spoken
public import Demonstrandum.Source.Unsized.Speaking.Nodes
import Demonstrandum.Source.Law.Whole.Called
import Demonstrandum.Source.Law.Whole.Transfer

/-!
# A protocol that speaks

`Speaking`: the speaking roles of an exported protocol, at a claim and a witness of each, pass
its interaction with no error, whatever answers the operations of their own and wherever their
addresses are. It returns the packet of the public verifiers' run, which the decision accepts, and
of the output and of the results holds what an author states.

`Talk.Speaks.speaking`: what a caller takes of it at a node that calls the protocol.
`Speaking.of_nodes`: it follows from what the group is owed at the nodes of the layout.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum OracleSpec OracleComp
open Demonstrandum.Source.Round (speakers speakingRoles speaking_records runsAt_speakers startOf
  view_root layout_root)

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} [∀ type, SampleableType (CoinOf I type)]

/-- **The speaking roles of an exported protocol pass its interaction** at a claim and a witness of
each, with no error: whatever answers the operations of their own, and at the addresses that a
caller gives. What they return is the wire that the public verifiers have, the output that the
decision gives, and a result of each role, of which `good` holds. -/
structure Speaking (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat)
    (claim : Val I.carrier) (witnesses : List (Val I.carrier))
    (good : Val I.carrier → List (Val I.carrier) → Prop) : Prop where
  passes : ∀ (answer : QueryImpl (signature I) (OptionT ProbComp)) (addresses : List Nat),
    addresses.length = exported.description.source.signature.roles.length →
    FailsAtMost answer uniformly
      ((exported.detailed I (decode I.carrier) answers sizes).hearing claim)
      (simulateQ (classify I) (exported.description.run I (speakers exported.description)
        (sizes ++ addresses) (claim :: witnesses)))
      (fun packet mine =>
        (exported.detailed I (decode I.carrier) answers sizes).accepts claim packet
          (outputOf packet) ∧
        ∃ results, mine = .tuple [wireOf packet, outputOf packet, .tuple results] ∧
          results.length = (speakers exported.description).length ∧ good (outputOf packet) results)
      0

/-- What holds of the output and the results may be weakened. -/
theorem Speaking.mono {answers : QueryImpl (Asks I) Id} {exported : Exported v} {sizes : List Nat}
    {claim : Val I.carrier} {witnesses : List (Val I.carrier)}
    {good better : Val I.carrier → List (Val I.carrier) → Prop}
    (spoken : Speaking answers exported sizes claim witnesses good)
    (weaker : ∀ output results, good output results → better output results) :
    Speaking answers exported sizes claim witnesses better where
  passes answer addresses long := (spoken.passes answer addresses long).mono (by
    rintro - packet mine - ⟨accepted, results, same, wide, known⟩
    exact ⟨accepted, results, same, wide, weaker _ _ known⟩) le_rfl

/-! ## The speaking group where a description runs -/

/-- **The speaking roles of a linked description**, where they run at sizes and at addresses, and
what they are heard by: the site of its public verifiers, with the interactions of the protocols
that it calls. -/
def talkOf (answers : QueryImpl (Asks I) Id) (root : ResolvedDescription)
    (callees : List (Exported v × List Nat)) (answer : QueryImpl (signature I) (OptionT ProbComp))
    (sizes addresses : List Nat) (counted : sizes.length = naturalsOf root) : Talk I where
  place := placeOf I root (speakers root) (sizes ++ addresses)
  site := siteOf I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) root sizes
  children := childrenOf (decode I.carrier) (fixedAnswers (Val I.carrier) answers) callees
  has := (speakers root).contains
  answer := answer
  environment := (place_bench counted _ _).1
  naturals := (place_bench counted _ _).2

omit [∀ type, SampleableType (CoinOf I type)] in
/-- The addresses that a place keeps are those that it is given after the sizes. -/
theorem place_addresses {root : ResolvedDescription} {sizes : List Nat}
    (counted : sizes.length = naturalsOf root) (group addresses : List Nat) :
    (placeOf I root group (sizes ++ addresses)).addresses = addresses := by
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  have many : sizes.length = own + source.signature.naturals := counted
  simp only [placeOf]
  rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by simp [many]),
    List.drop_drop, List.drop_eq_nil_of_le (by omega), List.nil_append]

/-- Players that are roles have addresses. -/
theorem addresses_found (addresses : List Nat) : ∀ players : List Nat,
    players.all (· < addresses.length) = true →
      ∃ found, players.mapM (addresses[·]?) = some found ∧ found.length = players.length
  | [], _ => ⟨[], rfl, rfl⟩
  | player :: rest, within => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at within
    obtain ⟨found, same, long⟩ := addresses_found addresses rest within.2
    exact ⟨addresses[player] :: found, by simp [List.mapM_cons, within.1, same],
      congrArg (· + 1) long⟩

variable {answers : QueryImpl (Asks I) Id} {root : ResolvedDescription}
  {callees : List (Exported v × List Nat)} {answer : QueryImpl (signature I) (OptionT ProbComp)}
  {sizes addresses : List Nat} {counted : sizes.length = naturalsOf root} {indices : List Nat}
  {node : LayoutNode} {rest : List LayoutNode} {joint : List (Val I.carrier)}
  {after : List (Val I.carrier) → Prop} {binds : List Bound} {wire : List Ty}
  {blocks : List LayoutBlock}

/-- **A call of a protocol that speaks.** What is asked beside it is closed, or is read of the
values in scope: which export the slot has, what fills it for the group, the sizes, and the claim
and the witnesses. -/
theorem Talk.Speaks.speaking {protocol : Nat} {naturals : List Size} {players : List Nat}
    {claimAt : Nat} {witnesses : List Nat} {output : Ty} {results : List Ty} {transcript : Ty}
    {given leading : List Nat} {exported : Exported v} {claim : Val I.carrier}
    {named : List (Val I.carrier)} {good : Val I.carrier → List (Val I.carrier) → Prop}
    (long : addresses.length = root.source.signature.roles.length)
    (shape : node = .node (.invoke protocol naturals players claimAt witnesses output results
      transcript) binds wire blocks)
    (covered : calls (speakers root).contains (.node (.invoke protocol naturals players claimAt
      witnesses output results transcript) binds wire blocks) = true)
    (size : naturals.mapM (sized (benchOf I root sizes).naturals indices) = .ok given)
    (found : callees[protocol]? = some (exported, leading))
    (filled : (placeOf I root (speakers root) (sizes ++ addresses)).child protocol players =
      some fun given values => exported.description.run I (speakers exported.description)
        (leading ++ given) values)
    (played : (players.all (· < root.source.signature.roles.length) &&
      decide (players.length = exported.description.source.signature.roles.length) &&
      decide ((players.map (speakers root).contains).count true =
        (speakers exported.description).length)) = true)
    (claims : joint[claimAt]? = some claim)
    (names : namedBy (.tuple []) (speakers root).contains players witnesses joint = named)
    (spoken : Speaking answers exported (leading ++ given) claim named good)
    (later : ∀ fields output kept, good output kept →
      (talkOf answers root callees answer sizes addresses counted).Speaks indices rest
        ((spread (.tuple []) (players.map (speakers root).contains) kept).reverse ++
          output :: fields :: joint) after) :
    (talkOf answers root callees answer sizes addresses counted).Speaks indices (node :: rest)
      joint after := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at played
  obtain ⟨⟨inside, many⟩, count⟩ := played
  obtain ⟨called, addressed, wide⟩ := addresses_found addresses players (long ▸ inside)
  refine Talk.Speaks.invoke (talk := talkOf answers root callees answer sizes addresses counted)
    (child := exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
      (leading ++ given)) shape covered size (by
        show (callees[protocol]?).map _ = _
        rw [found]
        rfl) (by simp [many]) filled (by
        show players.mapM ((placeOf I root (speakers root) (sizes ++ addresses)).addresses[·]?) = _
        rw [place_addresses counted]
        exact addressed) claims names ?_ later
  have passes := spoken.passes answer called (wide.trans many)
  rw [List.append_assoc] at passes
  refine (FailsAtMost.inStep (Exported.detailed_agree_fixed (decode I.carrier) answers exported
    (leading ++ given) claim) passes).mono ?_ le_rfl
  rintro - _ mine - ⟨packet, ⟨rfl, accepts⟩, accepted, kept, rfl, some, known⟩
  exact ⟨⟨_, (accepts _).mp accepted⟩, kept, rfl, some.trans count.symm, known⟩

/-! ## The root -/

section Root

variable {exported : Exported v} {source : Description} {own : Nat} {families : List Ty}
  {bindings : List (List OperationKey)} {slots : List (Resolved × List Size)}
  {packages : List (ResolvedPackage × List Size)}
  {protocols : List (ResolvedDescription × List Size)}

omit [∀ type, SampleableType (CoinOf I type)] in
/-- **What the whole of a description ends with, its checks held, the export accepts**: the root
link the other way. The detailed interaction hears what the whole does, and where the whole ends
with its checks held, the wire of the packet is that of the whole, its output is what stands at the
position of the output, and the decision gives it. -/
theorem Whole.accepted_whole (answers : QueryImpl (Asks I) Id)
    (counted : sizes.length = naturalsOf exported.description)
    (root : exported.description = .mk source own families bindings slots packages protocols)
    (linked : Links (sizes.take own) protocols callees)
    (callee : ∀ entry ∈ callees, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
        Callee (I := I) (decode I.carrier) (fixedAnswers (Val I.carrier) answers) entry.1
          (entry.2 ++ sizes) claim)
    (accepted : acceptsLinked callees exported.description = true) (claim : Val I.carrier) :
    Hearing.InStep (fun (told : Told I Unit) (packet : Val I.carrier) => told.holds →
        ∃ output, told.scope.1[source.outputAt]? = some output ∧
          wireOf packet = .tuple told.wire ∧ outputOf packet = output ∧
          (exported.detailed I (decode I.carrier) answers sizes).accepts claim packet output)
      (meaningAll (siteOf I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
          exported.description sizes)
        (childrenOf (decode I.carrier) (fixedAnswers (Val I.carrier) answers) callees)
        source.nodes [] (startScope source.signature.roles.length claim, ()))
      ((exported.detailed I (decode I.carrier) answers sizes).hearing claim) := by
  obtain ⟨description, supported⟩ := exported
  dsimp only at root
  subst root
  obtain ⟨layout, group, reader, laid, shape, grouped, decided, built⟩ :=
    of_acceptsLinked accepted
  have groupView : source.view source.signature.verifiers = .ok group := by
    simp only [Description.view, laid]
    exact grouped
  have readerView : source.view [] = .ok reader := by
    simp only [Description.view, laid]
    exact decided
  obtain ⟨_, _, _, _, _, -, rfl, -, -⟩ := layout_root laid
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using shape
  obtain ⟨last, named, kept, stepsViewed, results, ownAt, keptAt⟩ := view_root grouped
  obtain ⟨readerLast, shown, more, readerViewed, readerResults, shownAt, -⟩ := view_root decided
  have none : ([] : List Nat).contains = fun _ => false := rfl
  rw [none] at readerViewed
  have empty : Numbered (⟨[], 0⟩ : GroupLevels).levels (⟨[], 0⟩ : GroupLevels).depth := rfl
  have numbered := Numbered.views stepsViewed (empty.bindAll _ _)
  have readerNumbered := Numbered.views readerViewed (empty.bindAll _ _)
  obtain ⟨follows, ends⟩ := follows_body (decode I.carrier) answers supported counted linked callee
    built _ _ last readerLast _ _ (.start _ _) stepsViewed readerViewed claim
    (fits_start _ _ _ claim)
  let whole := meaningAll (siteOf I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
      (.mk source own families bindings slots packages protocols) sizes)
    (childrenOf (decode I.carrier) (fixedAnswers (Val I.carrier) answers) callees)
    source.nodes []
  have fromClaim : FollowsAt (siteOf I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        (.mk source own families bindings slots packages protocols) sizes)
      (claimFrame source.signature.verifiers) (filledFrame last.levels readerLast.levels)
      group.body.steps reader.body.steps (whole.fromClaim source.signature.roles.length)
      (fun _ told => told.scope) (fun _ told => told.wire) (claim, ()) := by
    refine FollowsAt.along follows _ _ _ _ _ _ ?_ ?_ rfl ?_
    · simp only [frameOf, claimFrame]
      rw [valuesOf_startOf, Demonstrandum.Source.Round.filter_verifiers, List.map_const']
    · simp only [frameOf, claimFrame]
      rw [valuesOf_startOf]
      simp
    · refine (Hearing.InStep.refl _).reached.weaken ?_
      rintro told _ ⟨rfl, path, reached, -⟩
      obtain ⟨-, long, -, readerLong⟩ := ends path told reached
      refine ⟨?_, ?_, rfl, rfl, Iff.rfl⟩
      · simp only [frameOf, filledFrame, filled_same long]
      · simp only [frameOf, filledFrame, filled_same readerLong]
  have runs : runsAt v (.mk source own families bindings slots packages protocols)
      source.signature.verifiers (sizes.length + source.signature.roles.length)
      (source.signature.verifiers.length + 1) = true := by
    have runs := Demonstrandum.Source.Round.runsAt_verifiers (I := I) supported.1 counted
      (.tuple [])
    simp only [List.length_append, List.length_range, List.length_cons, List.length_map] at runs
    exact runs
  have root := FollowsAt.exported (exported := ⟨_, supported⟩) (sizes := sizes) groupView
    readerView runs fromClaim rfl rfl rfl results
    (output := fun after =>
      (filled last.levels.length after.1)[source.outputAt]?.getD (.tuple []))
    (kept := fun after =>
      (valuesAt (valuesOf last.levels (filled last.levels.length after.1)) kept).getD [])
    (fun after => filled_at numbered ownAt after.1)
    (fun after => by
      obtain ⟨found, same⟩ := valuesAt_inside
        (values := valuesOf last.levels (filled last.levels.length after.1)) kept
        fun renamed member => by
          obtain ⟨joint, stands⟩ :=
            (Demonstrandum.Source.Round.marked_ok _ _ keptAt).2 renamed member
          exact (holds_filled numbered after.1).below stands
      simp only [filledFrame, same, Option.getD_some])
    readerResults
    (gives := fun after =>
      (filled readerLast.levels.length after.1)[source.outputAt]?.getD (.tuple []))
    (fun after => filled_at readerNumbered shownAt after.1)
  have joined := Hearing.InStep.trans
    (Exported.detailed_agree_fixed (decode I.carrier) answers ⟨_, supported⟩ sizes claim) root
    (fun packet kept told first second => (show
      packet = .tuple [.tuple told.wire,
          (filled last.levels.length told.scope.1)[source.outputAt]?.getD (.tuple []), .tuple
            ((valuesAt (valuesOf last.levels (filled last.levels.length told.scope.1)) _).getD
              [])] ∧
        (told.holds → (Exported.detailed I (decode I.carrier) answers ⟨_, supported⟩ sizes).accepts
          claim packet
          ((filled readerLast.levels.length told.scope.1)[source.outputAt]?.getD
            (.tuple []))) from by
      obtain ⟨rfl, accepts⟩ := first
      obtain ⟨same, judged⟩ := second
      exact ⟨congrArg Prod.fst same, fun holds =>
        (accepts _).mpr ((Exported.detailedAt_accepts judged).mpr ⟨⟨rfl, holds⟩, rfl⟩)⟩))
  refine joined.swap.reached.weaken ?_
  rintro told packet ⟨⟨rfl, accepted⟩, path, reached, -⟩ holds
  obtain ⟨-, long, -, readerLong⟩ := ends path told reached
  have stands : told.scope.1[source.outputAt]? =
      some (told.scope.1[source.outputAt]?.getD (.tuple [])) := by
    have along := (holds_filled numbered told.scope.1).along _ _ ownAt
    rw [filled_at numbered ownAt, filled_same long] at along
    exact along.symm
  have passed := accepted holds
  rw [filled_same readerLong] at passed
  rw [filled_same long] at passed ⊢
  exact ⟨_, stands, rfl, rfl, passed⟩

/-- Where a group and everyone stand at the start of a description: after the claim, and then a
witness of each role, which it has where it is in the group. -/
theorem levels_startOf (signature : DescriptionSignature) (has : Nat → Bool) :
    GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature) =
      ((List.range signature.roles.length).map has).foldl GroupLevels.bind
        ((⟨[], 0⟩ : GroupLevels).bind true) := by
  have folded : GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature) =
      ((startOf signature).map (·.holders.heldBy has)).foldr (fun held names => names.bind held)
        ⟨[], 0⟩ := by
    rw [List.foldr_map]
    rfl
  have marks : (startOf signature).map (·.holders.heldBy has) =
      ((List.range signature.roles.length).map has).reverse ++ [true] := by
    simp only [startOf, List.map_append, List.map_reverse, List.map_map, List.map_cons,
      List.map_nil, Holders.heldBy]
    congr 2
    rw [List.range_eq_range', ← List.zipIdx_map_snd 0 signature.roles, List.map_map]
    refine List.map_congr_left fun entry _ => ?_
    simp
  rw [folded, marks, List.foldr_append, List.foldr_reverse]
  rfl

/-- The values in scope at the start, for a group: the claim, and the witnesses that it has at the
places of its roles. -/
def spokenStart (has : Nat → Bool) (roles : Nat) (claim : Val I.carrier)
    (witnesses : List (Val I.carrier)) : List (Val I.carrier) :=
  (spread (.tuple []) ((List.range roles).map has) witnesses).reverse ++ [claim]

omit [∀ type, SampleableType (CoinOf I type)] in
/-- The group and everyone stand at the start, and the group holds the claim and its witnesses. -/
theorem stands_start (signature : DescriptionSignature) (has : Nat → Bool) (claim : Val I.carrier)
    (witnesses : List (Val I.carrier))
    (witnessed : witnesses.length = ((List.range signature.roles.length).map has).count true) :
    Stands (GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature))
        (GroupLevels.bindAll ⟨[], 0⟩ (fun _ => false) (startOf signature))
        (spokenStart has signature.roles.length claim witnesses)
        (startScope signature.roles.length claim) ∧
      valuesOf (GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature)).levels
        (spokenStart has signature.roles.length claim witnesses) =
          (claim :: witnesses).reverse := by
  have empty : Stands (I := I) ⟨[], 0⟩ ⟨[], 0⟩ [] [] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have idle : ∀ mark ∈ (List.range signature.roles.length).map fun _ => false, mark = false := by
    simp
  have long : ((List.range signature.roles.length).map has).length =
      (spread (.tuple []) ((List.range signature.roles.length).map has) witnesses).length :=
    (spread_length ..).symm
  rw [levels_startOf, levels_startOf]
  constructor
  · have stands := (empty.everyone claim).carried ((List.range signature.roles.length).map has)
      ((List.range signature.roles.length).map fun _ => false)
      (current := spread (.tuple []) ((List.range signature.roles.length).map has) witnesses)
      (hidden := List.replicate signature.roles.length (.tuple [])) long
      (by simp [spread_length]) (by simp [spread_length])
      ((valuesOf_none _ _ (levelsFrom_none idle _) (by simp [levelsFrom_length])).trans
        (valuesOf_none _ _ (levelsFrom_none idle _) (by
          simp [levelsFrom_length, spread_length])).symm)
    simpa [spokenStart, startScope] using stands
  · rw [spokenStart, valuesOf_bound _ _ long, valuesOf_spread _ _ _ witnesses
      (levelsFrom_isSome _ _) witnessed]
    simp [GroupLevels.bind, valuesOf]

/-- The roles that speak are as many as the marks of them among all roles. -/
theorem speakers_count (root : ResolvedDescription) :
    ((List.range root.source.signature.roles.length).map (speakers root).contains).count true =
      (speakers root).length := by
  have same : (List.range root.source.signature.roles.length).map (speakers root).contains =
      (List.range root.source.signature.roles.length).map fun role =>
        !((root.source.signature.roles[role]?.map (·.publicVerifier)).getD false) := by
    refine List.map_congr_left fun role member => ?_
    have within := List.mem_range.mp member
    rw [Bool.eq_iff_iff, List.contains_iff_mem, speakers, List.mem_filter]
    simp [within]
  rw [same, speakers, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr fun role _ => by simp)

/-- The records of the roles that speak are as many as their positions. -/
theorem speakingRoles_length (root : ResolvedDescription) :
    (speakingRoles root).length = (speakers root).length := by
  rw [← speaking_records, List.length_map]
  have counted := zipIdx_filter_length (speakers root).contains root.source.signature.roles 0
  rw [← List.range_eq_range'] at counted
  refine counted.trans ?_
  rw [← speakers_count, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr fun role _ => by simp)

/-- **From the nodes to the protocol**: where the speaking roles pass the nodes of the layout from
the claim and their witnesses, whatever answers them and wherever their addresses are, they pass the
interaction of the export. Asked of the description beside what its hearing asks: that the speaking
roles have a view. -/
theorem Speaking.of_nodes (answers : QueryImpl (Asks I) Id)
    (counted : sizes.length = naturalsOf exported.description)
    (root : exported.description = .mk source own families bindings slots packages protocols)
    (linked : Links (sizes.take own) protocols callees)
    (callee : ∀ entry ∈ callees, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
        Callee (I := I) (decode I.carrier) (fixedAnswers (Val I.carrier) answers) entry.1
          (entry.2 ++ sizes) claim)
    (accepted : acceptsLinked callees exported.description = true)
    (viewed : (source.view (speakers exported.description)).isOk = true) {claim : Val I.carrier}
    {witnesses : List (Val I.carrier)}
    (witnessed : witnesses.length = (speakers exported.description).length)
    {good : Val I.carrier → List (Val I.carrier) → Prop}
    (speaks : ∀ (answer : QueryImpl (signature I) (OptionT ProbComp)) (addresses : List Nat),
      addresses.length = exported.description.source.signature.roles.length →
        (talkOf answers exported.description callees answer sizes addresses counted).Speaks []
          source.nodes
          (spokenStart (speakers exported.description).contains source.signature.roles.length claim
            witnesses)
          fun last => ∃ output, last[source.outputAt]? = some output ∧
            good output (namedBy (.tuple []) (speakers exported.description).contains
              (List.range source.signature.roles.length) source.resultsAt last)) :
    Speaking answers exported sizes claim witnesses good := by
  refine ⟨fun answer addresses long => ?_⟩
  have whole := Whole.accepted_whole answers counted root linked callee accepted claim
  have count := speakers_count exported.description
  have started := speaks answer addresses long
  obtain ⟨description, supported⟩ := exported
  dsimp only at root
  subst root
  obtain ⟨layout, group, reader, laid, shape, -, decided, -⟩ := of_acceptsLinked accepted
  obtain ⟨view, spoken⟩ : ∃ view, source.view (speakers
      (.mk source own families bindings slots packages protocols)) = .ok view := by
    cases found : source.view (speakers
        (.mk source own families bindings slots packages protocols)) with
    | ok view => exact ⟨view, rfl⟩
    | error _ => rw [found] at viewed; cases viewed
  have projected := spoken
  simp only [Description.view, laid] at projected
  obtain ⟨_, _, _, _, _, -, rfl, wide, -⟩ := layout_root laid
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using shape
  obtain ⟨last, named, kept, stepsViewed, ends, ownAt, keptAt⟩ := view_root projected
  obtain ⟨readerLast, shown, more, readerViewed, -, shownAt, -⟩ := view_root decided
  have none : ([] : List Nat).contains = fun _ => false := rfl
  rw [none] at readerViewed
  have witnessed' : witnesses.length = ((List.range source.signature.roles.length).map
      (speakers (.mk source own families bindings slots packages protocols)).contains).count true :=
    witnessed.trans count.symm
  obtain ⟨stands, holds⟩ := stands_start source.signature
    (speakers (.mk source own families bindings slots packages protocols)).contains claim witnesses
    witnessed'
  have passed := started _ _ last readerLast _ _ _ stepsViewed readerViewed stands
  unfold Talk.Passes at passed
  rw [holds] at passed
  have runs := run_of_view (I := I)
    (.mk source own families bindings slots packages protocols) (speakers
      (.mk source own families bindings slots packages protocols)) (sizes ++ addresses)
    (claim :: witnesses) spoken (runsAt_speakers supported.1 counted long claim
      (witnessed.trans (speakingRoles_length _).symm))
  rw [runs, View.run, simulateQ_bind, ends]
  refine (FailsAtMost.inStep whole (passed.andThen (better := fun told mine => told.holds ∧
    ∃ output kept, told.scope.1[source.outputAt]? = some output ∧
      mine = .tuple [.tuple told.wire, output, .tuple kept] ∧
      kept.length = (speakers (.mk source own families bindings slots packages protocols)).length ∧
      good output kept) ?_)).mono ?_ le_rfl
  · rintro - told _ - ⟨held, final, ⟨output, outputAt, known⟩, after, rfl⟩
    have named' := (after.lives _ _ ownAt).trans outputAt
    have masked := (after.same shownAt).trans outputAt
    have keeps := marked_named (.tuple []) after.numbered after.long _ _ keptAt
    refine ⟨.tuple [.tuple told.wire, output, .tuple (namedBy (.tuple []) (speakers
      (.mk source own families bindings slots packages protocols)).contains
      (List.range source.signature.roles.length) source.resultsAt final)], ?_, held, output,
      _, masked, rfl, ?_, known⟩
    · dsimp only
      rw [keeps, named']
      exact simulateQ_pure _ _
    · rw [namedBy_length _ (by simp [wide])]
      exact count
  · rintro - packet _ - ⟨told, agrees, held, output, kept, outputAt, rfl, many, known⟩
    obtain ⟨_, here, wired, given, accepts⟩ := agrees held
    obtain rfl := Option.some.inj (here.symm.trans outputAt)
    rw [← given] at accepts known ⊢
    exact ⟨accepts, kept, by rw [wired], many, known⟩

end Root

end

end Demonstrandum.Source.Law
