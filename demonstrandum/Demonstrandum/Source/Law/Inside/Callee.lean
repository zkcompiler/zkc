module

public import Demonstrandum.Source.Law.Inside.Linked
public import Demonstrandum.Source.Law.Inside.Quiet
import Demonstrandum.Source.Law.Whole.Transfer
import Demonstrandum.Source.Round.Steps

/-!
# What a caller takes of a description that itself calls

`Callee` of a description whose steps call other protocols, from the steps of its body. With it the
hypothesis about the exports that a description calls is discharged one description at a time, from
the rounds that call nothing up.

`Whole.callee_start`: what a caller takes, where the steps of the two views follow a whole from the
scope that the claim starts.
`Whole.callee_linked`: the same from the check of nodes of `Whole.inside_linked`.
`Whole.callee_quiet`: the same at every claim, from the hypotheses of `Whole.inside_accepted`, for a
description whose public steps also have shared calls of functions.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum
open Demonstrandum.Source.Round (startOf layout_root view_root marked_ok filter_verifiers)

public section

section Linked

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- The roles of a group among those in order are as many as the public verifiers. -/
theorem marks_verifiers (signature : DescriptionSignature) :
    (((List.range signature.roles.length).map signature.verifiers.contains).filter id).length =
      signature.verifiers.length := by
  rw [List.filter_map, List.length_map]
  exact congrArg List.length (filter_verifiers signature)

/-- **What a caller takes of an export, from the root of its body**: where the steps of the two
views of the body follow a whole from the scope that the claim starts, and the groups stand at
every end. -/
theorem Whole.callee_start (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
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
            Fits last readerLast told.scope)
    (claim : Val I.carrier) :
    Callee read (fixedAnswers Message answers) exported sizes (claim, ()) := by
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
  refine ⟨Exported.detailedAt_selects
      (part := whole.fromClaim exported.description.source.signature.roles.length)
      (next := fun _ (told : Told I Unit) => told.scope)
      (fields := fun _ (told : Told I Unit) => told.wire)
      (output := fun after : Scope I Unit =>
        (filled last.levels.length after.1)[position]?.getD (.tuple []))
      (gives := fun after : Scope I Unit =>
        (filled readerLast.levels.length after.1)[position]?.getD (.tuple []))
      (kept := fun after : Scope I Unit =>
        (valuesAt (valuesOf last.levels (filled last.levels.length after.1)) kept).getD [])
      (keepsAt := (filledFrame last.levels readerLast.levels).kept)
      root fun path told reached _ => ?_,
    fun path packet reached => ?_, fun path packet reached => ?_⟩
  · obtain ⟨-, long, -, readerLong⟩ := ends path told reached
    show (filled readerLast.levels.length told.scope.1)[position]?.getD (.tuple []) =
      (filled last.levels.length told.scope.1)[position]?.getD (.tuple [])
    rw [filled_same long, filled_same readerLong]
  · obtain ⟨told, -, -, judged⟩ := root.swap.endAt path reached
    exact judged.settled
  · obtain ⟨fields, returned, held, found, count⟩ :=
      Exported.detailedAt_shaped groupView runs (claim, ()) path packet reached
    refine ⟨fields, returned, held, found, ?_⟩
    have marks := (marked_ok _ _ keptAt).1
    rw [marks_verifiers] at marks
    rw [results, List.length_cons, marks] at count
    omega

/-- **What a caller takes of a description that calls linked protocols**, at every claim: asked
of it and of the exports that it calls what `Whole.inside_linked` asks. -/
theorem Whole.callee_linked (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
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
      ((startOf source.signature).map (·.holders)) nodes = true)
    (claim : Val I.carrier) :
    Callee read (fixedAnswers Message answers) exported given (claim, ()) := by
  obtain ⟨description, supported⟩ := exported
  dsimp only at root
  subst root
  obtain ⟨environment, naturals⟩ := place_bench (I := I) counted source.signature.verifiers
    (List.range source.signature.roles.length)
  refine Whole.callee_start (exported := ⟨_, supported⟩) (sizes := given) read answers laid
    (by simpa only [List.length_append, List.length_range, List.length_cons, List.length_map]
      using Demonstrandum.Source.Round.runsAt_verifiers (I := I) supported.1 counted (.tuple []))
    shape grouped decided
    (meaningAll (siteOf I read (fixedAnswers Message answers)
        (.mk source own families bindings slots packages protocols) given)
      (childrenOf read (fixedAnswers Message answers) exports) nodes [])
    (fun steps readerSteps last readerLast mine theirs claim fits => ?_) claim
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

end Linked

section Quiet

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Message : Type}

/-- **What a caller takes of a description that calls linked protocols and functions**, at every
claim, with answers fixed beforehand: what `Whole.inside_accepted` asks is enough. -/
theorem Whole.callee_quiet (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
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
    (accepted : acceptsLinked exports exported.description = true) (claim : Val I.carrier × Unit) :
    Callee read (fixedAnswers Message answers) exported given claim := by
  obtain ⟨description, supported⟩ := exported
  dsimp only at root
  subst root
  obtain ⟨_, _, _, _, laid, shape, grouped, decided, built⟩ := of_acceptsLinked accepted
  exact Whole.callee_start (exported := ⟨_, supported⟩) (sizes := given) read answers laid
    (by simpa only [List.length_append, List.length_range, List.length_cons, List.length_map]
      using Demonstrandum.Source.Round.runsAt_verifiers (I := I) supported.1 counted (.tuple []))
    shape grouped decided _ (fun steps readerSteps last readerLast mine theirs claim =>
      follows_body read answers supported counted linked callee built _ _ last readerLast steps
        readerSteps (start_of_layout laid ▸ .start _ _) mine theirs claim) claim.1

end Quiet

end

end Demonstrandum.Source.Law
