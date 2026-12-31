module

public import Quod.Datum.Resolved

/-!
# Induction over code in hand

A definition in hand is filled with definitions and packages in hand, and so is a package in hand.
So what holds of either is proved of both at once (`inHand_induct`): of a definition in hand where
it holds of what fills it, and of a package in hand alike.
-/

namespace Quod.Datum

section

variable {definition : Resolved → Prop} {package : ResolvedPackage → Prop}
  (ofDefinition : ∀ code naturals families interfaces slots packages,
    (∀ slot ∈ slots, definition slot.1) → (∀ slot ∈ packages, package slot.1) →
      definition (.mk code naturals families interfaces slots packages))
  (ofPackage : ∀ code naturals families interfaces slots packages,
    (∀ slot ∈ slots, definition slot.1) → (∀ slot ∈ packages, package slot.1) →
      package (.mk code naturals families interfaces slots packages))

include ofDefinition ofPackage

/-- **Induction over code in hand**: a property of definitions in hand and one of packages in hand
hold of all, where each holds of an item as soon as the two hold of what fills it. -/
public theorem inHand_induct : (∀ code, definition code) ∧ ∀ code, package code := by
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

end

end Quod.Datum
