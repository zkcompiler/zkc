module

public import Quod.Datum.Check.Code

/-!
# Induction over code in hand

A definition in hand is filled with definitions and packages in hand, and so is a package in hand.
So what holds of either is proved of both at once (`inHand_induct`): of a definition in hand where
it holds of what fills it, and of a package in hand alike. What holds of checked code is proved
with what the check asks of the item at each step (`inHand_checked_induct`).

A step has what is known of each filler, and the functions that go over the lists of fillers ask
one thing of every one (`checkedPackages_iff`, beside `checkedAll_iff`).
-/

namespace Quod.Datum

public section

/-! ## What is asked of every filler -/

theorem fillersServeApart_iff {kinds : List Key} {fillers : List (Resolved × List Size)} :
    fillersServeApart kinds fillers = true ↔
      ∀ entry ∈ fillers, entry.1.servesApart kinds = true := by
  induction fillers <;> simp_all [fillersServeApart]

theorem packagesServeApart_iff {kinds : List Key} {fillers : List (ResolvedPackage × List Size)} :
    packagesServeApart kinds fillers = true ↔
      ∀ entry ∈ fillers, entry.1.servesApart kinds = true := by
  induction fillers <;> simp_all [packagesServeApart]

theorem checkedPackages_iff {vocabulary : Vocabulary} {statement : Bool}
    {fillers : List (ResolvedPackage × List Size)} :
    checkedPackages vocabulary statement fillers = true ↔
      ∀ entry ∈ fillers, entry.1.checked vocabulary statement = true := by
  induction fillers <;> simp_all [checkedPackages]

/-! ## The inductions -/

variable {definition : Resolved → Prop} {package : ResolvedPackage → Prop}

/-- **Induction over code in hand**: a property of definitions in hand and one of packages in hand
hold of all, where each holds of an item as soon as the two hold of what fills it. -/
theorem inHand_induct
    (ofDefinition : ∀ code naturals families interfaces slots packages,
      (∀ slot ∈ slots, definition slot.1) → (∀ slot ∈ packages, package slot.1) →
        definition (.mk code naturals families interfaces slots packages))
    (ofPackage : ∀ code naturals families interfaces slots packages,
      (∀ slot ∈ slots, definition slot.1) → (∀ slot ∈ packages, package slot.1) →
        package (.mk code naturals families interfaces slots packages)) :
    (∀ code, definition code) ∧ ∀ code, package code := by
  have more {Code : Type} {holds : Code → Prop} (first : Code × List Size) (rest) :
      holds first.1 → (∀ slot ∈ rest, holds slot.1) → ∀ slot ∈ first :: rest, holds slot.1 :=
    fun here there => List.forall_mem_cons.mpr ⟨here, there⟩
  exact
    ⟨@Resolved.rec definition package (∀ slot ∈ ·, definition slot.1)
      (∀ slot ∈ ·, package slot.1) (definition ·.1) (package ·.1) ofDefinition ofPackage
      (List.forall_mem_nil _) more (List.forall_mem_nil _) more (fun _ _ => id) fun _ _ => id,
    @ResolvedPackage.rec definition package (∀ slot ∈ ·, definition slot.1)
      (∀ slot ∈ ·, package slot.1) (definition ·.1) (package ·.1) ofDefinition ofPackage
      (List.forall_mem_nil _) more (List.forall_mem_nil _) more (fun _ _ => id) fun _ _ => id⟩

/-- **Induction over checked code in hand**: a property of definitions in hand and one of packages
in hand hold of all that are checked in a vocabulary, where each holds of a checked item as soon as
the two hold of what fills it. -/
theorem inHand_checked_induct {vocabulary : Vocabulary} {statement : Bool}
    (ofDefinition : ∀ code naturals families interfaces slots packages,
      vocabulary.holds code.vocabulary = true → passed (code.check statement) = true →
      code.toHeader.fits vocabulary naturals families interfaces slots packages = true →
      checkedAll vocabulary statement slots = true →
      checkedPackages vocabulary statement packages = true →
      (∀ slot ∈ slots, definition slot.1) → (∀ slot ∈ packages, package slot.1) →
        definition (.mk code naturals families interfaces slots packages))
    (ofPackage : ∀ code naturals families interfaces slots packages,
      vocabulary.holds code.vocabulary = true → passed (code.check statement) = true →
      code.toHeader.fits vocabulary naturals families interfaces slots packages = true →
      checkedAll vocabulary statement slots = true →
      checkedPackages vocabulary statement packages = true →
      (∀ slot ∈ slots, definition slot.1) → (∀ slot ∈ packages, package slot.1) →
        package (.mk code naturals families interfaces slots packages)) :
    (∀ code : Resolved, code.checked vocabulary statement = true → definition code) ∧
      ∀ code : ResolvedPackage, code.checked vocabulary statement = true → package code := by
  refine inHand_induct ?_ ?_
  all_goals
    intro code naturals families interfaces slots packages slotwise packagewise checked
    simp only [Resolved.checked, ResolvedPackage.checked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨held, passes⟩, fits⟩, filled⟩, packed⟩ := checked
    have slotwise := fun slot member => slotwise slot member (checkedAll_iff.mp filled slot member)
    have packagewise := fun slot member =>
      packagewise slot member (checkedPackages_iff.mp packed slot member)
  · exact ofDefinition _ _ _ _ _ _ held passes fits filled packed slotwise packagewise
  · exact ofPackage _ _ _ _ _ _ held passes fits filled packed slotwise packagewise

end

end Quod.Datum
