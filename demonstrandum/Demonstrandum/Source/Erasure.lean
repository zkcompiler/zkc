module

public import Demonstrandum.Source.Blocks

/-!
# The blocks of a description from its projections

What the laws of blocks ask of a block, from the projections of a description.

**Where the frames of two parts align.** The hearer is the erasure of the view of the public
verifier (`Description.hearer`): each step of the view is one step of the hearer or none, and a
step that reads an entry of the transcript is one step (`Local.eraseStep_length`), so the
erasure of steps has as many steps as they read entries (`Local.eraseFrom_length`), and the
erasure of steps in two parts is the erasure of each, the second at a renaming
(`Local.eraseFrom_append`). The decision folds the view of no role, not the verifier's: the two
are views of the same nodes, and each node gives each of them as many steps (`Step.entriesAt`,
`LayoutNode.view_entries`); where the verifier's steps have an erasure, the verifier says
nothing in public, sends nothing in private and branches only among everyone, so the two read
the same entries, step by step (`LayoutNode.view_erased_entries`, `LayoutNode.views_entries`).
So the view of no role reads what the hearer hears (`Description.view_entries`), its body split
anywhere is aligned with the hearer split where the erasure splits it
(`Description.split_aligned`), and the law of two blocks in turn holds of it with nothing left to
discharge (`Description.split_agree`).

**That the claim of a call is held at the call.** A frame is coherent at a renaming
(`Frame.Coherent`) where each value of the decision that the renaming sends to a value of the
hearer is held by both, the same. The frame of a claim is coherent at the renaming of the claim
alone (`Frame.ofClaim_coherent`); at a coherent frame a call as the erasure writes it, its
hearer's claim the renamed position of the decision's, holds one claim for both
(`Frame.Coherent.claim`) and is the child carried in the frame (`Block.call_agreeAt_coherent`).
Each accepted block of one step keeps the frame coherent at the renaming that the erasure gives
after the step: a heard value (`Frame.Coherent.afterHear`), a shared computation
(`Frame.Coherent.afterShared`), a told check (`Frame.Coherent.afterCheck`) and a call whose
verifier's view has no result (`Frame.Coherent.afterInvoke`), from what each block's decision
puts in front of the decision's values (`Block.hear_accepts`, `Block.shared_accepts`,
`Block.check_accepts`, `Block.invoke_accepts`).

The renaming of the erasure is a renaming of the values of the verifier's view; the decision's
values are those of the view of no role, which are the values that every role holds. The two
are one where the verifier holds no value of its own: no witness at the start and no result of
a call. Where it holds one, the frame of a claim is not coherent at the erasure's first
renaming (`ofClaim_not_coherent_witness` in the tests), and a renaming of the decision's values
is to be read off the two views together; that is not stated here.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

/-! ## The length of an erasure -/

/-- The erasure of a step is one step of the hearer where the step reads an entry of the
transcript and none where it reads none. -/
theorem Local.eraseStep_length {protocols : List DescriptionSignature} {names : Renaming}
    {step : Local} {hears : List Hears} {after : Renaming}
    (erased : Local.eraseStep protocols names step = .ok (hears, after)) :
    hears.length = Local.entriesRead step := by
  cases step with
  | branch form subject amongEveryone results arms =>
    unfold Local.eraseStep at erased
    split at erased
    · split at erased
      · simp only [bind, Except.bind] at erased
        split at erased
        · cases erased
        · cases erased
          rfl
      · cases erased
    · cases erased
  | loop bound carried over body =>
    cases body
    unfold Local.eraseStep at erased
    simp only [bind, Except.bind] at erased
    split at erased
    · cases erased
    · cases erased
      rfl
  | invoke protocol naturals players claim witnesses played output transcript results =>
    unfold Local.eraseStep at erased
    split at erased
    · split at erased
      · cases erased
        rfl
      · cases erased
    · cases erased
  | hear | draw | hearHandle | shared | check =>
    unfold Local.eraseStep at erased
    cases erased
    rfl
  | given | say | sayHandle | sendTo | receiveFrom | pass | own | perform =>
    unfold Local.eraseStep at erased
    cases erased

/-- The erasure of steps has as many steps as the steps read entries of the transcript. -/
theorem Local.eraseFrom_length {protocols : List DescriptionSignature} :
    ∀ {names : Renaming} {steps : List Local} {hears : List Hears},
      Local.eraseFrom protocols names steps = .ok hears → hears.length = Local.reads steps
  | _, [], _, erased => by
    unfold Local.eraseFrom at erased
    cases erased
    rfl
  | names, step :: rest, hears, erased => by
    unfold Local.eraseFrom at erased
    simp only [bind, Except.bind] at erased
    split at erased
    · cases erased
    · rename_i result found
      split at erased
      · cases erased
      · rename_i others foundOthers
        cases erased
        rw [List.length_append, Local.eraseStep_length found, Local.eraseFrom_length foundOthers]
        simp [Local.reads]

/-- **The erasure of steps in two parts** is the erasure of the first part followed by the
erasure of the second, at a renaming. -/
theorem Local.eraseFrom_append {protocols : List DescriptionSignature} :
    ∀ {names : Renaming} {first second : List Local} {hears : List Hears},
      Local.eraseFrom protocols names (first ++ second) = .ok hears →
      ∃ middle hearsFirst hearsSecond, Local.eraseFrom protocols names first = .ok hearsFirst ∧
        Local.eraseFrom protocols middle second = .ok hearsSecond ∧ hears = hearsFirst ++ hearsSecond
  | names, [], _, _, erased => ⟨names, [], _, by unfold Local.eraseFrom; rfl, erased, rfl⟩
  | names, step :: rest, second, hears, erased => by
    rw [List.cons_append] at erased
    unfold Local.eraseFrom at erased
    simp only [bind, Except.bind] at erased
    split at erased
    · cases erased
    · rename_i result found
      split at erased
      · cases erased
      · rename_i others foundOthers
        cases erased
        obtain ⟨middle, hearsFirst, hearsSecond, firstPart, secondPart, joined⟩ :=
          Local.eraseFrom_append foundOthers
        refine ⟨middle, result.1 ++ hearsFirst, hearsSecond, ?_, secondPart, ?_⟩
        · unfold Local.eraseFrom
          simp only [bind, Except.bind, found, firstPart]
          rfl
        · rw [joined, List.append_assoc]

/-! ## The public view and the verifier's view read the same entries -/

/-- The entries of the transcript that the view of a group reads at a step of a description,
one number for each local step that the view gives. -/
def Step.entriesAt (has : Nat → Bool) : Step → List Nat
  | .own role _ => if has role then [0] else []
  | .perform role _ _ _ _ => if has role then [0] else []
  | .shared _ => [0]
  | .tell _ _ _ => [0]
  | .send sender _ _ => [if has sender then 0 else 1]
  | .sendOracle sender _ _ _ => [if has sender then 0 else 1]
  | .sendTo sender receiver _ _ => if has sender || has receiver then [0] else []
  | .coin _ _ => [1]
  | .loop _ _ _ _ => [1]
  | .invoke _ _ _ _ _ _ _ _ => [1]
  | .branch roles _ _ _ _ => if roles.heldBy has then [1] else []

/-- The view of a node of a group reads, step by step, the entries that its step gives the
group. -/
theorem LayoutNode.view_entries {has : Nat → Bool} {step : Step} {binds : List Bound}
    {wire : List Ty} {blocks : List LayoutBlock} {names after : GroupLevels}
    {steps : List Local}
    (viewed : (LayoutNode.node step binds wire blocks).view has names = .ok (steps, after)) :
    steps.map Local.entriesRead = Step.entriesAt has step := by
  cases step <;> unfold LayoutNode.view at viewed <;>
    simp only [bind, Except.bind, pure, Except.pure] at viewed <;>
    (repeat' split at viewed) <;>
    first
      | (obtain ⟨rfl, -⟩ := viewed; simp_all [Step.entriesAt, Local.entriesRead])
      | simp at viewed

/-- Where the steps that the view of a node of a group gives have an erasure, the view reads
the entries that the view of no role reads: the group says nothing in public, sends nothing in
private and branches only among everyone. -/
theorem LayoutNode.view_erased_entries {has : Nat → Bool} {step : Step} {binds : List Bound}
    {wire : List Ty} {blocks : List LayoutBlock} {names after : GroupLevels}
    {steps : List Local} {protocols : List DescriptionSignature} {start : Renaming}
    {hears : List Hears}
    (viewed : (LayoutNode.node step binds wire blocks).view has names = .ok (steps, after))
    (erased : Local.eraseFrom protocols start steps = .ok hears) :
    Step.entriesAt has step = Step.entriesAt (fun _ => false) step := by
  cases step with
  | branch roles form subject results arms =>
    cases roles with
    | everyone => simp [Step.entriesAt, Holders.heldBy]
    | roles members =>
      unfold LayoutNode.view at viewed
      simp only [bind, Except.bind, pure, Except.pure] at viewed
      (repeat' split at viewed) <;>
      first
        | (obtain ⟨rfl, -⟩ := viewed
           unfold Local.eraseFrom Local.eraseStep at erased
           cases erased)
        | simp_all [Step.entriesAt, Holders.heldBy]
  | _ =>
    unfold LayoutNode.view at viewed
    simp only [bind, Except.bind, pure, Except.pure] at viewed
    (repeat' split at viewed) <;>
    first
      | (obtain ⟨rfl, -⟩ := viewed
         try unfold Local.eraseFrom Local.eraseStep at erased
         simp_all [Step.entriesAt, bind, Except.bind])
      | simp at viewed

/-- **The view of no role reads the entries that the verifier's view reads**, step by step,
where the verifier's view has an erasure: of the same nodes, from any two places. -/
theorem LayoutNode.views_entries {hasPublic hasVerifier : Nat → Bool}
    (noRole : ∀ role, hasPublic role = false) {protocols : List DescriptionSignature} :
    ∀ {nodes : List LayoutNode} {namesPublic namesVerifier afterPublic afterVerifier : GroupLevels}
      {stepsPublic stepsVerifier : List Local} {start : Renaming} {hears : List Hears},
      LayoutNode.views hasPublic nodes namesPublic = .ok (stepsPublic, afterPublic) →
      LayoutNode.views hasVerifier nodes namesVerifier = .ok (stepsVerifier, afterVerifier) →
      Local.eraseFrom protocols start stepsVerifier = .ok hears →
      stepsPublic.map Local.entriesRead = stepsVerifier.map Local.entriesRead
  | [], _, _, _, _, _, _, _, _, viewedPublic, viewedVerifier, _ => by
    unfold LayoutNode.views at viewedPublic viewedVerifier
    cases viewedPublic
    cases viewedVerifier
    rfl
  | .node step binds wire blocks :: rest, _, _, _, _, _, _, _, _, viewedPublic, viewedVerifier,
      erased => by
    unfold LayoutNode.views at viewedPublic viewedVerifier
    simp only [bind, Except.bind, pure, Except.pure] at viewedPublic viewedVerifier
    split at viewedPublic
    · cases viewedPublic
    rename_i firstPublic nodePublic
    obtain ⟨stepsFirstPublic, middlePublic⟩ := firstPublic
    split at viewedPublic
    · cases viewedPublic
    rename_i othersPublic restPublic
    obtain ⟨stepsOthersPublic, _⟩ := othersPublic
    split at viewedVerifier
    · cases viewedVerifier
    rename_i firstVerifier nodeVerifier
    obtain ⟨stepsFirstVerifier, middleVerifier⟩ := firstVerifier
    split at viewedVerifier
    · cases viewedVerifier
    rename_i othersVerifier restVerifier
    obtain ⟨stepsOthersVerifier, _⟩ := othersVerifier
    cases viewedPublic
    cases viewedVerifier
    obtain ⟨_, _, _, erasedFirst, erasedOthers, _⟩ := Local.eraseFrom_append erased
    have noRoleIs : hasPublic = fun _ => false := funext noRole
    subst noRoleIs
    rw [List.map_append, List.map_append, LayoutNode.view_entries nodePublic,
      LayoutNode.view_entries nodeVerifier,
      LayoutNode.view_erased_entries nodeVerifier erasedFirst,
      LayoutNode.views_entries noRole restPublic restVerifier erasedOthers]

/-- The steps of the view of a layout of a group: the views of the layout's nodes. -/
theorem Layout.view_steps {layout : Layout} {group : List Nat} {view : View}
    (viewed : layout.view group = .ok view) :
    ∃ names after, LayoutNode.views group.contains (match layout.body with | .mk nodes _ => nodes)
      names = .ok (view.body.steps, after) := by
  rcases layout with ⟨start, ⟨nodes, results⟩⟩
  unfold Layout.view at viewed
  simp only [Functor.map, Except.map] at viewed
  split at viewed
  · cases viewed
  rename_i body found
  cases viewed
  unfold LayoutBlock.view at found
  simp only [bind, Except.bind, pure, Except.pure] at found
  split at found
  · cases found
  rename_i pair viewedNodes
  split at found
  · cases found
  cases found
  exact ⟨_, pair.2, viewedNodes⟩

/-- **The view of no role reads what the hearer hears**: where a description has a hearer and a
view of no role, the view's steps read, step by step, the entries that the steps of the
verifier's view read, and the hearer is their erasure. -/
theorem Description.view_entries {description : Description} {hears : List Hears} {view : View}
    (hearer : description.hearer = .ok hears) (viewed : description.view [] = .ok view) :
    ∃ (steps : List Local) (start : Renaming),
      Local.eraseFrom description.protocols start steps = .ok hears ∧
        view.body.steps.map Local.entriesRead = steps.map Local.entriesRead := by
  unfold Description.hearer at hearer
  unfold Description.view at viewed
  cases found : description.layout with
  | error refusal =>
    rw [found] at hearer
    cases hearer
  | ok layout =>
    rw [found] at hearer
    simp only [found, bind, Except.bind, Except.mapError] at hearer viewed
    split at hearer
    · rename_i verifierView verified
      obtain ⟨_, _, nodesPublic⟩ := Layout.view_steps viewed
      obtain ⟨_, _, nodesVerifier⟩ := Layout.view_steps verified
      exact ⟨_, _, hearer, LayoutNode.views_entries (fun _ => rfl) nodesPublic nodesVerifier hearer⟩
    · cases hearer

/-- **The body of a description split anywhere is aligned**: the hearer splits in two, the
first part as long as the first part of the view of no role reads entries. -/
theorem Description.split_aligned {description : Description} {hears : List Hears} {view : View}
    (hearer : description.hearer = .ok hears) (viewed : description.view [] = .ok view)
    (count : Nat) :
    ∃ hearsFirst hearsSecond, hears = hearsFirst ++ hearsSecond ∧
      Local.reads (view.body.steps.take count) = hearsFirst.length := by
  obtain ⟨steps, start, erased, same⟩ := Description.view_entries hearer viewed
  rw [← List.take_append_drop count steps] at erased
  obtain ⟨_, hearsFirst, hearsSecond, erasedFirst, _, joined⟩ := Local.eraseFrom_append erased
  refine ⟨hearsFirst, hearsSecond, joined, ?_⟩
  rw [Local.eraseFrom_length erasedFirst, Local.reads, Local.reads, List.map_take, List.map_take,
    same]

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-- **Two blocks in turn, from the projections**: the block of a description's body agrees with
the sequence of its two parts split anywhere, the hearer split where the erasure splits it. -/
theorem Description.split_agree [DecidableEq (CoinTypeOf v)] (place : Place I Message)
    (bench : Bench I) (answers : QueryImpl (Asks I) Id) (indices : List Nat)
    {description : Description} {hears : List Hears} {view : View}
    (hearer : description.hearer = .ok hears) (viewed : description.view [] = .ok view)
    (count : Nat) :
    ∃ hearsFirst hearsSecond, hears = hearsFirst ++ hearsSecond ∧
      (Block.interaction I place bench answers indices ⟨hears, view.body.steps⟩).Agree
        ((Block.interaction I place bench answers indices
            ⟨hearsFirst, view.body.steps.take count⟩).seq
          (Block.after I bench answers indices ⟨hearsFirst, view.body.steps.take count⟩)
          (Block.interaction I place bench answers indices
            ⟨hearsSecond, view.body.steps.drop count⟩)) := by
  obtain ⟨hearsFirst, hearsSecond, joined, aligned⟩ :=
    Description.split_aligned hearer viewed count
  refine ⟨hearsFirst, hearsSecond, joined, ?_⟩
  have whole := Block.append_agree place bench answers indices
    ⟨hearsFirst, view.body.steps.take count⟩ ⟨hearsSecond, view.body.steps.drop count⟩ aligned
  rwa [Block.append, List.take_append_drop, ← joined] at whole

/-! ## The claim of a call is held where the frame is coherent -/

/-- **A frame coherent at a renaming**: each value of the decision that the renaming sends to a
value of the hearer is held by both, the same. -/
def Frame.Coherent {carrier : Key → Type} (names : Renaming) (frame : Frame carrier) : Prop :=
  ∀ position held : Nat, names[position]? = some (some held) →
    ∃ value, frame.decision[position]? = some value ∧ frame.hearer[held]? = some value

/-- The frame of a claim is coherent at the renaming of the claim alone, the erasure's first
where the view starts with the claim alone. -/
theorem Frame.ofClaim_coherent {carrier : Key → Type} (claim : Val carrier) :
    (Frame.ofClaim claim).Coherent [some 0] := by
  intro position held named
  cases position with
  | zero =>
    cases named
    exact ⟨claim, rfl, rfl⟩
  | succ => cases named

/-- **A call of the erasure at a coherent frame** holds the same claim for the hearer and for
the decision. -/
theorem Frame.Coherent.claim {carrier : Key → Type} {names : Renaming} {frame : Frame carrier}
    (coherent : frame.Coherent names) {claim position : Nat}
    (named : names[claim]? = some (some position)) :
    ∃ value, frame.hearer[position]? = some value ∧ frame.decision[claim]? = some value := by
  obtain ⟨value, decided, held⟩ := coherent claim position named
  exact ⟨value, held, decided⟩

/-- **A call of a linked child as the erasure writes it**, at a frame coherent at the renaming:
the block agrees with the child's export carried in the frame, its claim read off the hearer's
values at the position that the renaming gives. -/
theorem Block.call_agreeAt_coherent [DecidableEq (CoinTypeOf v)] (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) {source : Description} {n : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)} (sizes indices : List Nat)
    {protocol : Nat} {naturals : List Size} {players playersDecided : List Nat} {claim : Nat}
    {transcript : Ty} {witnesses : List Nat} {played : List Bool}
    {outputType transcriptType : Ty} {results : List Ty} {child : Exported v}
    {leading : List Size} {lead callSizes : List Nat} {names : Renaming} {position : Nat}
    (found : protocols[protocol]? = some (child.description, leading))
    (leadSized : leading.mapM (sized (sizes.take n) []) = .ok lead)
    (callSized : naturals.mapM (sized (sizes.drop n) indices) = .ok callSizes)
    (named : names[claim]? = some (some position)) (frame : Frame I.carrier)
    (coherent : frame.Coherent names) :
    (Block.interaction I
        (linkedPlace I read (.mk source n families interfaces slots packages protocols) sizes)
        (linkedBench I (.mk source n families interfaces slots packages protocols) sizes)
        answers indices
        ⟨[.call protocol naturals players (names[claim]?).join transcript],
          [.invoke protocol naturals playersDecided claim witnesses played outputType
            transcriptType results]⟩).AgreeAt frame
      ((child.interaction I read answers (lead ++ callSizes)).inFrame (Frame.heldAt position)
        Frame.afterCall) := by
  obtain ⟨_, held, claimed⟩ := coherent.claim named
  rw [named]
  exact Block.call_agreeAt_linked read answers sizes indices found leadSized callSized frame held
    claimed

/-! ## Each step keeps the frame coherent at the erasure's renaming after it -/

section Steps

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat)

/-- The frame after a block of one heard value: the entry in front of both. -/
theorem Block.hear_accepts {hears : List Hears} {type : Ty} {frame after : Frame I.carrier}
    {entry : Val I.carrier}
    (accepted : (Block.interaction I place bench answers indices ⟨hears, [.hear type]⟩).accepts
      frame [entry] after) :
    after = ⟨entry :: frame.hearer, entry :: frame.decision⟩ := by
  obtain ⟨hearer, decided⟩ := accepted
  rcases after with ⟨hearerAfter, decisionAfter⟩
  simp only [Local.decidesAll, Local.decides, entryAt, List.getElem?_cons_zero, answeredBy_bind,
    answeredBy_map, answeredBy_orEnd_inScope, answeredBy_pure] at decided
  simp only [List.reverse_singleton, List.singleton_append] at hearer
  cases decided
  rw [hearer]

/-- A heard value keeps the frame coherent at the renaming after it. -/
theorem Frame.Coherent.hear {names : Renaming} {frame : Frame I.carrier}
    (coherent : frame.Coherent names) (entry : Val I.carrier) :
    (Frame.mk (entry :: frame.hearer) (entry :: frame.decision)).Coherent names.held := by
  intro position held named
  cases position with
  | zero =>
    cases named
    exact ⟨entry, rfl, rfl⟩
  | succ position =>
    simp only [Renaming.held, List.getElem?_cons_succ, List.getElem?_map] at named
    cases found : names[position]? with
    | none => simp [found] at named
    | some name =>
      cases name with
      | none => simp [found] at named
      | some heldBefore =>
        simp only [found, Option.map_some, Option.some.injEq] at named
        subst named
        obtain ⟨value, decided, heldThere⟩ := coherent position heldBefore found
        exact ⟨value, decided, heldThere⟩

/-- The frame after a block of one shared computation: one value in front of the decision's. -/
theorem Block.shared_accepts {hears : List Hears} {action : Action}
    {frame after : Frame I.carrier}
    (accepted : (Block.interaction I place bench answers indices ⟨hears, [.shared action]⟩).accepts
      frame [] after) :
    after.hearer = frame.hearer ∧ ∃ value, after.decision = value :: frame.decision := by
  obtain ⟨hearer, decided⟩ := accepted
  simp only [Local.decidesAll, Local.decides, answeredBy_bind, answeredBy_map,
    answeredBy_pure] at decided
  refine ⟨by simpa using hearer, ?_⟩
  cases found : answeredBy I answers (actionMeaning bench indices frame.decision action) with
  | none => simp [found] at decided
  | some value =>
    simp only [found] at decided
    exact ⟨value, by simpa using decided.symm⟩

/-- A value that the hearer does not hold keeps the frame coherent at the renaming after it. -/
theorem Frame.Coherent.computed {names : Renaming} {frame : Frame I.carrier}
    (coherent : frame.Coherent names) (value : Val I.carrier) :
    (Frame.mk frame.hearer (value :: frame.decision)).Coherent names.computed := by
  intro position held named
  cases position with
  | zero => cases named
  | succ position => exact coherent position held named

/-- The frame after a block of one told check: the frame before. -/
theorem Block.check_accepts {hears : List Hears} {slot : Nat} {naturals : List Size}
    {arguments : List Nat} {frame after : Frame I.carrier}
    (accepted : (Block.interaction I place bench answers indices
      ⟨hears, [.check slot naturals arguments]⟩).accepts frame [] after) :
    after = frame := by
  obtain ⟨hearer, decided⟩ := accepted
  simp only [Local.decidesAll, Local.decides, answeredBy_bind, answeredBy_map,
    answeredBy_pure] at decided
  rcases after with ⟨hearerAfter, decisionAfter⟩
  simp only [List.reverse_nil, List.nil_append] at hearer
  subst hearer
  cases found : answeredBy I answers (callMeaning bench.environment bench.naturals indices
    frame.decision slot naturals arguments) with
  | none => simp [found] at decided
  | some outcome =>
    cases checks : answeredBy I answers (checked outcome) with
    | none => simp [found, checks] at decided
    | some _ =>
      simp only [found, checks, Option.bind_some] at decided
      cases decided
      rfl

/-- The frame after a block of one call of the decision: the child's output and transcript in
front of the decision's values, the transcript in front of the hearer's. -/
theorem Block.invoke_accepts {hears : List Hears} {protocol : Nat} {naturals : List Size}
    {players : List Nat} {claimPosition : Nat} {witnesses : List Nat} {played : List Bool}
    {outputType transcriptType : Ty} {results : List Ty} {frame after : Frame I.carrier}
    {entry : Val I.carrier}
    (accepted : (Block.interaction I place bench answers indices
      ⟨hears, [.invoke protocol naturals players claimPosition witnesses played outputType
        transcriptType results]⟩).accepts frame [entry] after) :
    ∃ output, after = frame.afterCall entry output := by
  obtain ⟨hearer, decided⟩ := accepted
  simp only [Local.decidesAll, Local.decides, entryAt, List.getElem?_cons_zero, answeredBy_bind,
    answeredBy_orEnd_inScope, Option.bind_some] at decided
  rcases after with ⟨hearerAfter, decisionAfter⟩
  simp only [List.reverse_singleton, List.singleton_append] at hearer
  subst hearer
  split at decided
  · simp only [answeredBy_map, answeredBy_pure] at decided
    rename_i decision sizes claimed _ _ _
    cases found : answeredBy I answers (decision sizes claimed entry) with
    | none => simp [found] at decided
    | some output =>
      simp only [found] at decided
      cases decided
      exact ⟨output, rfl⟩
  · simp at decided

/-- A call keeps the frame coherent at the erasure's renaming after it, where the verifier's
view has no result of the call: the output, which the hearer does not hold, and the transcript,
which it holds latest. -/
theorem Frame.Coherent.afterCall {names : Renaming} {frame : Frame I.carrier}
    (coherent : frame.Coherent names) (entry output : Val I.carrier) :
    (frame.afterCall entry output).Coherent (Renaming.computed names.held) := by
  intro position held named
  cases position with
  | zero => cases named
  | succ position =>
    exact (Frame.Coherent.hear coherent entry) position held named

/-- **An accepted block of a heard value keeps the frame coherent** at the renaming that the
erasure gives after it (`Renaming.held`). -/
theorem Frame.Coherent.afterHear {names : Renaming} {frame after : Frame I.carrier}
    (coherent : frame.Coherent names) {hears : List Hears} {type : Ty} {entry : Val I.carrier}
    (accepted : (Block.interaction I place bench answers indices ⟨hears, [.hear type]⟩).accepts
      frame [entry] after) :
    after.Coherent names.held := by
  rw [Block.hear_accepts place bench answers indices accepted]
  exact coherent.hear entry

/-- **An accepted block of a shared computation keeps the frame coherent** at the renaming that
the erasure gives after it (`Renaming.computed`). -/
theorem Frame.Coherent.afterShared {names : Renaming} {frame after : Frame I.carrier}
    (coherent : frame.Coherent names) {hears : List Hears} {action : Action}
    (accepted : (Block.interaction I place bench answers indices ⟨hears, [.shared action]⟩).accepts
      frame [] after) :
    after.Coherent names.computed := by
  obtain ⟨hearer, value, decided⟩ := Block.shared_accepts place bench answers indices accepted
  rcases after with ⟨hearerAfter, decisionAfter⟩
  simp only at hearer decided
  subst hearer decided
  exact coherent.computed value

/-- **An accepted block of a told check keeps the frame coherent** at the same renaming, as the
erasure does. -/
theorem Frame.Coherent.afterCheck {names : Renaming} {frame after : Frame I.carrier}
    (coherent : frame.Coherent names) {hears : List Hears} {slot : Nat} {naturals : List Size}
    {arguments : List Nat}
    (accepted : (Block.interaction I place bench answers indices
      ⟨hears, [.check slot naturals arguments]⟩).accepts frame [] after) :
    after.Coherent names := by
  rw [Block.check_accepts place bench answers indices accepted]
  exact coherent

/-- **An accepted block of a call keeps the frame coherent** at the renaming that the erasure
gives after it where the verifier's view has no result of the call
(`Renaming.computed names.held`). -/
theorem Frame.Coherent.afterInvoke {names : Renaming} {frame after : Frame I.carrier}
    (coherent : frame.Coherent names) {hears : List Hears} {protocol : Nat}
    {naturals : List Size} {players : List Nat} {claimPosition : Nat} {witnesses : List Nat}
    {played : List Bool} {outputType transcriptType : Ty} {results : List Ty}
    {entry : Val I.carrier}
    (accepted : (Block.interaction I place bench answers indices
      ⟨hears, [.invoke protocol naturals players claimPosition witnesses played outputType
        transcriptType results]⟩).accepts frame [entry] after) :
    after.Coherent (Renaming.computed names.held) := by
  obtain ⟨output, rfl⟩ := Block.invoke_accepts place bench answers indices accepted
  exact coherent.afterCall entry output

end Steps

end

end Demonstrandum.Source
