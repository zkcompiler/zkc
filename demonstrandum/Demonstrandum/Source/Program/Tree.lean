module

public import Demonstrandum.Source.Program.View
public import Demonstrandum.Source.Program.Typed
public import Demonstrandum.Source.Meaning
public import Demonstrandum.Bridge.Program.Queries
public import Demonstrandum.Bridge.Program.Restrict

/-!
# The live code of a group means the group's local description

The program that projection gives for a group of roles of a linked description is the code of
the group's view, and its slots after the description's hold the programs of the children for
the groups below, in the order of the calls. So one level of the tree is the view's theorem
(`view_means`) where each child's program means the child for the group below, and the tree is
an induction over its instances.
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## What the generated code of a group is -/

/-- The views of the children of an instance are their emissions, in order. -/
theorem protocolViews_getElem? :
    (protocols : List (ResolvedDescription × List Size)) → (position : Nat) →
    (protocolViews protocols)[position]? =
      protocols[position]?.map fun entry => (entry.1.emit, entry.2)
  | [], _ => by simp [protocolViews]
  | (_, _) :: _, 0 => by simp [protocolViews]
  | (_, _) :: rest, position + 1 => by
    simpa [protocolViews] using protocolViews_getElem? rest position

/-- What links a child at a position: the child's run, its leading sizes first. -/
theorem protocolRuns_getElem? (own : List Nat) :
    (children : List (ResolvedDescription × List Size)) → (position : Nat) →
    (protocolRuns I own children)[position]? =
      children[position]?.map fun entry => fun group given values =>
        match entry.2.mapM (sized own []) with
        | .ok sizes => entry.1.run I group (sizes ++ given) values
        | .error which => exit which
  | [], _ => by simp [protocolRuns]
  | (_, _) :: _, 0 => by
    simp [protocolRuns]
    rfl
  | (_, _) :: rest, position + 1 => by
    simpa [protocolRuns] using protocolRuns_getElem? own rest position

/-- **The code that projection generates for a request**: the body of the request, with the
request's signature and a slot for each call of the body after the description's slots. -/
theorem generate_ok {request : Request} {d : Description} {result : Projection}
    (generated : request.generate d = .ok result) :
    ∃ layout sites,
      d.layout = .ok layout ∧ request.body d layout = .ok (result.code.body, sites) ∧
      sites.toList.mapM (request.child d) = .ok result.children ∧
      result.code.vocabulary = d.vocabulary ∧
      result.code.signature = request.signature d.signature ∧
      result.code.slots = d.slots ++ result.children.map (·.signature) := by
  unfold Request.generate at generated
  simp only [bind, Except.bind, pure, Except.pure] at generated
  cases typed : d.layout with
  | error _ => simp only [typed, Except.mapError] at generated; cases generated
  | ok layout =>
    simp only [typed, Except.mapError] at generated
    cases coded : request.body d layout with
    | error _ => simp only [coded] at generated; cases generated
    | ok pair =>
      obtain ⟨body, sites⟩ := pair
      simp only [coded] at generated
      cases called : sites.toList.mapM (request.child d) with
      | error _ => simp only [called] at generated; cases generated
      | ok children =>
        simp only [called] at generated
        cases generated
        exact ⟨layout, sites, rfl, coded, called, rfl, rfl, rfl⟩

/-- **The code that projection generates for a group**: the body of the group's view, with the
signature of the group's program and a slot for each call of the view after the description's
slots. -/
theorem generate_live {d : Description} {group : List Nat} {result : Projection}
    (generated : (Request.live group).generate d = .ok result) :
    ∃ layout view sites,
      d.layout = .ok layout ∧ layout.view group = .ok view ∧
      view.programBody d.signature (RoleSet.of d.signature group) d.slots.length =
        .ok (result.code.body, sites) ∧
      sites.toList.mapM ((Request.live group).child d) = .ok result.children ∧
      result.code.vocabulary = d.vocabulary ∧
      result.code.signature = d.signature.program (RoleSet.of d.signature group) ∧
      result.code.slots = d.slots ++ result.children.map (·.signature) := by
  obtain ⟨layout, sites, typed, coded, called, sameVocabulary, signed, slotted⟩ :=
    generate_ok generated
  simp only [Request.body, bind, Except.bind] at coded
  cases below : group.forM (roleBelow d.signature.roles.length) with
  | error _ => simp only [below] at coded; cases coded
  | ok _ =>
    simp only [below] at coded
    cases viewed : layout.view group with
    | error _ => simp only [viewed] at coded; cases coded
    | ok view =>
      simp only [viewed] at coded
      exact ⟨layout, view, sites, typed, viewed, coded, called, sameVocabulary, signed, slotted⟩

/-- The slot for a call of a request: the call's site, asked for the request below. -/
theorem child_ok {request : Request} {d : Description} {site : CallSite} {call : ProjectedCall}
    (made : request.child d site = .ok call) :
    call.site = site ∧ call.request = request.below site.players := by
  unfold Request.child at made
  simp only [bind, Except.bind, pure, Except.pure] at made
  repeat' split at made
  all_goals first
    | (cases made; done)
    | (rename_i wrong; cases wrong)
    | (cases made; exact ⟨rfl, rfl⟩)

/-! ## The values that a view starts with -/

/-- The values in scope at the start of a typed description: the claim, and the witness of
each role, the last role first. -/
theorem layout_start {d : Description} {layout : Layout} (typed : d.layout = .ok layout) :
    layout.start =
      (d.signature.roles.zipIdx.map fun (entry, role) =>
        (⟨.roles [role], entry.witness⟩ : Bound)).reverse ++ [⟨.everyone, d.signature.claim⟩] := by
  unfold Description.layout at typed
  simp only [bind, Except.bind, pure, Except.pure] at typed
  repeat' split at typed
  all_goals cases typed
  rfl

/-- **A view starts with the claim and the witness of each role of the group.** -/
theorem view_start_length {d : Description} {layout : Layout} {group : List Nat} {view : View}
    (typed : d.layout = .ok layout) (viewed : layout.view group = .ok view) :
    view.start.length = ((RoleSet.of d.signature group).inside d.signature).length + 1 := by
  unfold Layout.view at viewed
  cases blocked : layout.body.view group.contains
      (true :: (List.range (layout.start.length - 1)).map group.contains)
      (GroupLevels.bindAll ⟨[], 0⟩ group.contains layout.start) with
  | error _ => simp only [blocked] at viewed; cases viewed
  | ok body =>
    simp only [blocked] at viewed
    cases viewed
    simp only [layout_start typed, List.length_map, List.filter_append, List.filter_reverse,
      List.length_append, List.length_reverse, RoleSet.inside, RoleSet.records, List.filter_map]
    have here := zipIdx_filter_length (fun role => group.contains role) d.signature.roles 0
    have there := zipIdx_filter_length (RoleSet.of d.signature group).has d.signature.roles 0
    have alike : (List.range' 0 d.signature.roles.length).filter
          (RoleSet.of d.signature group).has =
        (List.range' 0 d.signature.roles.length).filter fun role => group.contains role := by
      refine List.filter_congr fun role within => ?_
      simp only [List.mem_range'_1] at within
      have inside : role < d.signature.roles.length := by omega
      simp [RoleSet.has, RoleSet.of, inside]
    rw [alike] at there
    simp only [Function.comp_def, Holders.heldBy, List.any_cons, List.any_nil, Bool.or_false,
      List.filter_cons, ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil] at *
    omega

/-! ## One level of the tree -/

/-- The meanings of fillers, at a position. -/
theorem meanings_getElem? (own : List Nat) (slots : List (Resolved × List Size))
    (position : Nat) :
    (meanings I own slots)[position]? = slots[position]?.map fun filler => fun given values =>
      match filler.2.mapM (sized own []) with
      | .ok sizes => meaning I filler.1 (sizes ++ given) values
      | .error which => exit which := by
  rw [meanings_eq_map]
  exact List.getElem?_map ..

/-- **One level of the tree.** The program that projection gives for a group of an instance
means the instance for the group, where the program of each child, for each group of the
child's roles, means the child for that group. -/
theorem level_run (d : Description) (own : Nat) (families : List Ty)
    (bindings : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size))
    (protocols : List (ResolvedDescription × List Size)) (group : List Nat) (program : Resolved)
    (emitted : (ResolvedDescription.mk d own families bindings slots packages protocols).emit
      (.live group) = .ok program)
    (checked : program.checked vocabulary = true)
    (children : ∀ (protocol : Nat) (child : ResolvedDescription) (leading : List Size),
      protocols[protocol]? = some (child, leading) →
      ∀ (below : List Nat) (code : Resolved), child.emit (.live below) = .ok code →
        code.checked vocabulary = true → meaning I code = child.run I below)
    (given : List Nat) (values : List (Val I.carrier)) :
    meaning I program given values =
      (ResolvedDescription.mk d own families bindings slots packages protocols).run I group given
        values := by
  simp only [ResolvedDescription.emit, Description.materialize, bind, Except.bind, pure,
    Except.pure] at emitted
  cases generated : (Request.live group).generate d with
  | error _ => simp only [generated] at emitted; cases emitted
  | ok result =>
    simp only [generated] at emitted
    cases bound : result.children.mapM (ProjectedCall.bind (protocolViews protocols)) with
    | error _ => simp only [bound] at emitted; cases emitted
    | ok calls =>
      simp only [bound] at emitted
      cases emitted
      obtain ⟨layout, view, sites, typed, viewed, coded, called, sameVocabulary, signed, slotted⟩ :=
        generate_live generated
      have viewOf : d.view group = .ok view := by
        simp only [Description.view, typed, Except.mapError, bind, Except.bind, viewed]
      simp only [Resolved.checked, Bool.and_eq_true] at checked
      obtain ⟨⟨⟨⟨_, _⟩, fits⟩, fillers⟩, _⟩ := checked
      have callsBound := List.mapM_eq_ok_iff_forall₂.mp bound
      have childrenCalled := List.mapM_eq_ok_iff_forall₂.mp called
      have slotsCount : slots.length = d.slots.length := by
        simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fits
        have total : (slots ++ calls).length = result.code.slots.length := fits.1.1.1.2
        rw [slotted, List.length_append, List.length_append, List.length_map,
          ← callsBound.length_eq] at total
        omega
      rw [meaning_mk]
      simp only [ResolvedDescription.run, viewOf]
      split
      · unfold eval
        have counts : (values.length == result.code.signature.parameters.length) =
            (values.length ==
              ((RoleSet.of d.signature group).inside d.signature).length + 1) := by
          rw [signed]
          simp [DescriptionSignature.program]
        have naturalCount : result.code.signature.naturals =
            d.signature.naturals + d.signature.roles.length := by rw [signed]; rfl
        rw [counts, naturalCount, sameVocabulary]
        split
        · rename_i passed
          simp only [Bool.and_eq_true, beq_iff_eq] at passed
          obtain ⟨⟨_, dropped⟩, valueCount⟩ := passed
          have taken : ((given.drop own).take d.signature.naturals).length =
              d.signature.naturals := by
            rw [List.length_take, dropped]
            omega
          let place : LocalPlace I :=
            { environment :=
                ⟨families.map (Ty.family (given.take own) [] []),
                  meanings I (given.take own) slots,
                  packageMeanings I (given.take own) packages⟩
              child := fun protocol players =>
                (protocolRuns I (given.take own) protocols)[protocol]?.map
                  (· (groupBelow group players))
              naturals := (given.drop own).take d.signature.naturals
              addresses := (given.drop own).drop d.signature.naturals }
          have whole : given.drop own = place.naturals ++ place.addresses :=
            (List.take_append_drop _ _).symm
          have linked : Linked d.place place
              ⟨families.map (Ty.family (given.take own) [] []),
                meanings I (given.take own) (slots ++ calls),
                packageMeanings I (given.take own) packages⟩ sites.toList := by
            refine ⟨taken, rfl, fun slot within => ?_, fun index site found => ?_⟩
            · change (meanings I (given.take own) (slots ++ calls))[slot]? =
                (meanings I (given.take own) slots)[slot]?
              rw [meanings_getElem?, meanings_getElem?,
                List.getElem?_append_left (by rw [slotsCount]; exact within)]
            · obtain ⟨call, callFound, childOf⟩ := forall₂_getElem? childrenCalled found
              obtain ⟨entry, entryFound, boundOf⟩ := forall₂_getElem? callsBound callFound
              obtain ⟨sited, asked⟩ := child_ok childOf
              obtain ⟨emit, viewFound, emitted⟩ := Provenance.view_of_bind boundOf
              rw [sited, protocolViews_getElem?] at viewFound
              rw [asked] at emitted
              obtain ⟨⟨child, leading⟩, childFound, paired⟩ :=
                Option.map_eq_some_iff.mp viewFound
              obtain ⟨rfl, led⟩ := Prod.mk.inj paired
              have same := children site.protocol child leading childFound
                (groupBelow group site.players) entry.1 emitted
                (checkedAll_iff.mp fillers entry
                  (List.mem_append_right _ (List.mem_of_getElem? entryFound)))
              change (meanings I (given.take own) (slots ++ calls))[d.slots.length + index]? =
                (protocolRuns I (given.take own) protocols)[site.protocol]?.map
                  (· (groupBelow group site.players))
              rw [meanings_getElem?, ← slotsCount,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                entryFound, protocolRuns_getElem?, childFound, Option.map_some, Option.map_some,
                Option.map_some, same, led]
          have key := view_means coded taken.symm linked (view_scoped viewOf) values
            (by rw [view_start_length typed viewed, valueCount])
          rw [← whole] at key
          exact key
        · rfl
      · rfl

/-! ## The tree -/

mutual

/-- **What a linked description emits for a group, where it is checked code, means the
description for the group.** -/
theorem emitted_run : (root : ResolvedDescription) → (group : List Nat) →
    (program : Resolved) → root.emit (.live group) = .ok program →
    program.checked vocabulary = true → meaning I program = root.run I group
  | .mk d own families bindings slots packages protocols, group, program, emitted, checked => by
    funext given values
    exact level_run d own families bindings slots packages protocols group program emitted
      checked (children_run protocols) given values
termination_by structural root => root

/-- The same of each child of an instance. -/
theorem children_run : (protocols : List (ResolvedDescription × List Size)) →
    ∀ (protocol : Nat) (child : ResolvedDescription) (leading : List Size),
      protocols[protocol]? = some (child, leading) →
      ∀ (below : List Nat) (code : Resolved), child.emit (.live below) = .ok code →
        code.checked vocabulary = true → meaning I code = child.run I below
  | [], _, _, _, found => by simp at found
  | (first, _) :: _, 0, child, leading, found => by
    rw [List.getElem?_cons_zero] at found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact emitted_run first
  | (_, _) :: rest, protocol + 1, child, leading, found =>
    children_run rest protocol child leading found
termination_by structural protocols => protocols

end

end

end Demonstrandum.Source

namespace Quod.Datum

open Demonstrandum Demonstrandum.Source

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- **The live code of a group means what the group's local description means.** The program
that projection gives for a group of roles of a linked description, at every list of naturals
and of values: its meaning is the meaning of the description for the group. Nothing is asked of
the naturals or the values: where they are not as the description declares, both sides end with
the same fault. The program is checked code, so every instance of the tree has a filler for
each slot that its description declares and no other, which is what puts the code of a child
at the slot that the code of a call names. -/
theorem ResolvedDescription.program_run {root : ResolvedDescription}
    {group : List Nat} {program : Resolved}
    (projected : root.program? vocabulary (.live group) = some program)
    (given : List Nat) (values : List (Val I.carrier)) :
    meaning I program given values = root.run I group given values := by
  obtain ⟨emitted, checked⟩ := ResolvedDescription.program_spec.mp projected
  rw [emitted_run root group program emitted checked]

/-- **The program of a group's roles means what the group's local description means.** The program
that a scheme runs is what projection gives restricted to what it reaches, and has its meaning
(`Demonstrandum.meaning_restrict`). -/
theorem ResolvedDescription.roleProgram_run {root : ResolvedDescription}
    {group : List Nat} {program : Resolved}
    (projected : root.roleProgram? vocabulary (.live group) = some program)
    (given : List Nat) (values : List (Val I.carrier)) :
    meaning I program given values = root.run I group given values := by
  obtain ⟨full, found, rfl⟩ := ResolvedDescription.roleProgram_spec.mp projected
  rw [meaning_restrict I (ResolvedDescription.program_spec.mp found).2]
  exact ResolvedDescription.program_run found given values

end

end Quod.Datum
