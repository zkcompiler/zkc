module

public import Demonstrandum.Source.Decision.Steps

/-!
# The decision's code is the decision fold

The decision that projection gives for a linked description is the code of the view of no
role, and its slots after the description's hold the decisions of the children, in the order of
the calls. So one level of the tree is the induction over the view (`view_decided`) where the
decision of each child decides as the linked child's fold, and the tree is an induction over its
instances. The two are one decision at every list of naturals (`decision_code`): at other than
the naturals of the description both end with a fault.

The code and the fold are compared as deciding (`decidingOf`): on every claim and every
transcript each asks what the other asks, fails where the other fails, and gives the output
that the other gives.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## The view -/

/-- **The body of the decision's code of a view decides as the fold of the view**, at the
claim and the transcript, where the steps of the view are written over the naturals of the
description, each block yields as many values as its step names, and the slots of the code
after the description's decide as the children that the view calls, in the order of its call
sites. -/
theorem view_decided {source : Place} {bench : Bench I} {environment : Environment I}
    {view : View} {body : Body} {sites : Array CallSite}
    (built : view.decisionBody source.slots.length = .ok (body, sites))
    (benched : Benched source bench environment sites.toList)
    (written : StepsScoped source view.body.steps 0) (counted : StepsCounted view.body.steps)
    (claim transcript : Val I.carrier) :
    decidingOf I (evalBody I environment bench.naturals body [] [transcript, claim]) =
      decidingOf I (View.decides bench view claim transcript) := by
  unfold View.decisionBody at built
  obtain ⟨⟨statements, last⟩, stepsBuilt, built⟩ := Check.of_bind built
  unfold View.decides
  cases whole : view.body with
  | mk steps results =>
  rw [whole] at stepsBuilt written counted
  simp only [whole] at built
  cases results with
  | nil => cases built
  | cons output others =>
  obtain ⟨result, placed, ended⟩ := Check.of_bind built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ended)
  have start : Reading { context := [0], depth := 2, source := 1 } [transcript, claim] [claim]
      transcript := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  have decided := decisions_decided benched steps [] written counted _ statements last
    [transcript, claim] [claim] transcript stepsBuilt (List.prefix_refl _) start [] result
    (fun out => decidingOf I (orEnd (inScope out.2[output]?)))
    (by
      intro later held reading
      obtain ⟨value, there, here⟩ := reading.tied.position placed
      rw [evalStatements_nil, here, there])
  rw [List.append_nil] at decided
  rw [evalBody_mk, decided, decidingOf_bind]

/-! ## One level of the tree -/

/-- **The code that projection generates for the decision**: the decision's body of the view of
no role, with the signature of the decision and a slot for each call of the view after the
description's slots. -/
theorem generate_decide {d : Description} {result : Projection}
    (generated : Request.decide.generate d = .ok result) :
    ∃ layout view sites,
      d.layout = .ok layout ∧ layout.view [] = .ok view ∧
      view.decisionBody d.slots.length = .ok (result.code.body, sites) ∧
      sites.toList.mapM (Request.decide.child d) = .ok result.children ∧
      result.code.vocabulary = d.vocabulary ∧
      result.code.signature = d.signature.decision ∧
      result.code.slots = d.slots ++ result.children.map (·.signature) := by
  obtain ⟨layout, sites, typed, coded, called, sameVocabulary, signed, slotted⟩ :=
    generate_ok generated
  simp only [Request.body, bind, Except.bind] at coded
  cases viewed : layout.view [] with
  | error _ => simp only [viewed] at coded; cases coded
  | ok view =>
    simp only [viewed] at coded
    exact ⟨layout, view, sites, typed, viewed, coded, called, sameVocabulary, signed, slotted⟩

/-- The decisions of the linked children of an instance, at a position. -/
theorem linkedDecisions_getElem? (own : List Nat) :
    (protocols : List (ResolvedDescription × List Size)) → (position : Nat) →
    (linkedDecisions I own protocols)[position]? =
      protocols[position]?.map fun entry => fun given claim transcript =>
        match entry.2.mapM (sized own []) with
        | .ok sizes => linkedDecision I entry.1 (sizes ++ given) claim transcript
        | .error which => exit which
  | [], _ => by simp [linkedDecisions]
  | (_, _) :: _, 0 => by
    rw [linkedDecisions]
    rfl
  | (_, _) :: rest, position + 1 => by
    rw [linkedDecisions]
    exact linkedDecisions_getElem? own rest position

/-- **One level of the tree.** The decision that projection gives for an instance decides as
the instance's decision fold, where the decision of each child decides as the child's fold. -/
theorem level_decides (d : Description) (own : Nat) (families : List Ty)
    (bindings : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size))
    (protocols : List (ResolvedDescription × List Size)) (decision : Resolved)
    (emitted : (ResolvedDescription.mk d own families bindings slots packages protocols).emit
      .decide = .ok decision)
    (checked : decision.checked vocabulary = true)
    (children : ∀ (protocol : Nat) (child : ResolvedDescription) (leading : List Size),
      protocols[protocol]? = some (child, leading) →
      ∀ (code : Resolved), child.emit .decide = .ok code → code.checked vocabulary = true →
        ∀ (sizes : List Nat) (claim transcript : Val I.carrier),
          decidingOf I (meaning I code sizes [claim, transcript]) =
            decidingOf I (linkedDecision I child sizes claim transcript))
    (given : List Nat) (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision given [claim, transcript]) =
      decidingOf I (linkedDecision I
        (ResolvedDescription.mk d own families bindings slots packages protocols) given claim
        transcript) := by
  simp only [ResolvedDescription.emit, Description.materialize, bind, Except.bind, pure,
    Except.pure] at emitted
  cases generated : Request.decide.generate d with
  | error _ => simp only [generated] at emitted; cases emitted
  | ok result =>
  simp only [generated] at emitted
  cases bound : result.children.mapM (ProjectedCall.bind (protocolViews protocols)) with
  | error _ => simp only [bound] at emitted; cases emitted
  | ok calls =>
  simp only [bound] at emitted
  cases emitted
  obtain ⟨layout, view, sites, typed, viewed, coded, called, sameVocabulary, signed, slotted⟩ :=
    generate_decide generated
  have viewOf : d.view [] = .ok view := by
    simp only [Description.view, typed, Except.mapError, bind, Except.bind, viewed]
  simp only [Resolved.checked, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨holds, _⟩, fits⟩, fillers⟩, _⟩ := checked
  have callsBound := List.mapM_eq_ok_iff_forall₂.mp bound
  have childrenCalled := List.mapM_eq_ok_iff_forall₂.mp called
  have slotsCount : slots.length = d.slots.length := by
    simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fits
    have total : (slots ++ calls).length = result.code.slots.length := fits.1.1.1.2
    rw [slotted, List.length_append, List.length_append, List.length_map,
      ← callsBound.length_eq] at total
    omega
  by_cases counted : given.length = own + d.signature.naturals
  swap
  · -- At other than the naturals of the description both end with a fault.
    rw [meaning_miscounted I _ _ (by
        change given.length ≠ own + result.code.signature.naturals
        rw [signed]
        exact counted),
      linkedDecision_miscounted _ claim transcript counted]
  have enough : own ≤ given.length := by omega
  have dropped : (given.drop own).length = d.signature.naturals := by
    rw [List.length_drop]
    omega
  have passes : (vocabulary.holds result.code.vocabulary &&
      (given.drop own).length == result.code.signature.naturals &&
      [claim, transcript].length == result.code.signature.parameters.length) = true := by
    rw [signed, holds, dropped]
    simp [DescriptionSignature.decision]
  have benched : Benched d.place
      (⟨given.drop own,
        ⟨families.map (Ty.family (given.take own) [] []), meanings I (given.take own) slots,
          packageMeanings I (given.take own) packages⟩,
        linkedDecisions I (given.take own) protocols⟩ : Bench I)
      ⟨families.map (Ty.family (given.take own) [] []),
        meanings I (given.take own) (slots ++ calls),
        packageMeanings I (given.take own) packages⟩ sites.toList := by
    refine ⟨dropped, rfl, fun slot within => ?_, fun index site found => ?_⟩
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
      obtain ⟨⟨child, leading⟩, childFound, paired⟩ := Option.map_eq_some_iff.mp viewFound
      obtain ⟨rfl, led⟩ := Prod.mk.inj paired
      replace led : leading = entry.2 := led
      subst led
      have same := children site.protocol child entry.2 childFound entry.1 emitted
        (checkedAll_iff.mp fillers entry
          (List.mem_append_right _ (List.mem_of_getElem? entryFound)))
      refine ⟨fun more values =>
          match entry.2.mapM (sized (given.take own) []) with
          | .ok sizes => meaning I entry.1 (sizes ++ more) values
          | .error which => exit which,
        fun more claimed heard =>
          match entry.2.mapM (sized (given.take own) []) with
          | .ok sizes => linkedDecision I child (sizes ++ more) claimed heard
          | .error which => exit which, ?_, ?_, ?_⟩
      · change (meanings I (given.take own) (slots ++ calls))[d.slots.length + index]? = some _
        rw [meanings_getElem?, ← slotsCount, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, entryFound]
        rfl
      · change (linkedDecisions I (given.take own) protocols)[site.protocol]? = some _
        rw [linkedDecisions_getElem?, childFound]
        rfl
      · intro sizes claimed heard
        dsimp only
        split
        · exact same _ _ _
        · rfl
  rw [meaning_mk, ite_eq_left_of_eq_true _ _ (eq_true enough)]
  unfold eval
  rw [ite_eq_left_of_eq_true _ _ (eq_true passes)]
  simp only [linkedDecision, viewOf]
  rw [ite_eq_left_of_eq_true _ _ (eq_true counted)]
  exact view_decided coded benched (view_scoped viewOf) (view_counted viewOf) claim transcript

/-! ## The tree -/

mutual

/-- **The decision that a linked description emits, where it is checked code, decides as the
description's decision fold.** -/
theorem emitted_decides : (root : ResolvedDescription) → (decision : Resolved) →
    root.emit .decide = .ok decision → decision.checked vocabulary = true →
    ∀ (sizes : List Nat) (claim transcript : Val I.carrier),
      decidingOf I (meaning I decision sizes [claim, transcript]) =
        decidingOf I (linkedDecision I root sizes claim transcript)
  | .mk d own families bindings slots packages protocols, decision, emitted, checked =>
    level_decides d own families bindings slots packages protocols decision emitted checked
      (children_decide protocols)
termination_by structural root => root

/-- The same of each child of an instance. -/
theorem children_decide : (protocols : List (ResolvedDescription × List Size)) →
    ∀ (protocol : Nat) (child : ResolvedDescription) (leading : List Size),
      protocols[protocol]? = some (child, leading) →
      ∀ (code : Resolved), child.emit .decide = .ok code → code.checked vocabulary = true →
        ∀ (sizes : List Nat) (claim transcript : Val I.carrier),
          decidingOf I (meaning I code sizes [claim, transcript]) =
            decidingOf I (linkedDecision I child sizes claim transcript)
  | [], _, _, _, found => by simp at found
  | (first, _) :: _, 0, child, leading, found => by
    rw [List.getElem?_cons_zero] at found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact emitted_decides first
  | (_, _) :: rest, protocol + 1, child, leading, found =>
    children_decide rest protocol child leading found
termination_by structural protocols => protocols

end

/-- **The decision that projection gives and the decision fold are one decision**, at every
list of naturals, every claim and every transcript: read as deciding, each asks what the other
asks, fails where the other fails, and gives the output that the other gives. Nothing is asked
of the naturals: at other than the naturals of the description both end with a fault. The
decision is checked code, so every instance of the tree has a filler for each slot that its
description declares and no other, which is what puts the decision of a child at the slot that
the code of a call names. -/
theorem decision_code {root : ResolvedDescription} {decision : Resolved}
    (projected : root.program? vocabulary .decide = some decision) {sizes : List Nat}
    (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision sizes [claim, transcript]) =
      decidingOf I (linkedDecision I root sizes claim transcript) := by
  obtain ⟨emitted, checked⟩ := ResolvedDescription.program_spec.mp projected
  exact emitted_decides root decision emitted checked sizes claim transcript

/-- **The decision that a scheme runs is the decision fold too.** It is the decision that projection
gives, restricted to what it reaches, and has its meaning (`Demonstrandum.meaning_restrict`). -/
theorem roleDecision_code {root : ResolvedDescription} {decision : Resolved}
    (projected : root.roleProgram? vocabulary .decide = some decision) {sizes : List Nat}
    (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision sizes [claim, transcript]) =
      decidingOf I (linkedDecision I root sizes claim transcript) := by
  obtain ⟨full, found, rfl⟩ := ResolvedDescription.roleProgram_spec.mp projected
  rw [meaning_restrict I (ResolvedDescription.program_spec.mp found).2]
  exact decision_code found claim transcript

end

end Demonstrandum.Source
