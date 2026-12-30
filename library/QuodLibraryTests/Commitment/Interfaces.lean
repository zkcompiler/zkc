module

import QuodLibrary.Commitment.Interfaces

/-! The rules at the labels that no use serves, and rules with no commitment and one reply
(`absent`): every label of the first extracts, so they meet the premise of the interface's transfer
(`Rules.transfer`), which asks it of every label; the second present no label that has two
answers. -/

namespace QuodLibraryTests.Commitment.Interfaces

open Demonstrandum Demonstrandum.Opening OracleSpec QuodLibrary.Commitment

/-- Every label of the rules at the unserved labels extracts, at any types of commitments with no
value and of evidence. -/
example {ι L : Type} (prim : OracleSpec.{0, 0} ι) {C Y N R E : L → Type}
    (read : ∀ l, Y l → N l → R l) (noCom : ∀ l, C l → False) :
    ∃ extract : ∀ l, C l → OracleSpec.QueryLog prim → Y l,
      ∀ l, (unserved (E := E) prim read noCom).holding l = .extracts (extract l) :=
  ⟨fun l root _ => (noCom l root).elim,
    fun l => congrArg _ (funext fun root => (noCom l root).elim)⟩

/-- Rules with no commitment and one reply. -/
def absent {ι : Type} (prim : OracleSpec.{0, 0} ι) :
    Opening.Rules prim (fun _ : Unit => Empty) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
      (fun _ => Unit) where
  read _ _ _ := ()
  holding _ := .binds
  check _ := pure .pass

/-- The rules with no commitment and one reply present no label that has two answers. -/
example {ι : Type} (prim : OracleSpec.{0, 0} ι) :
    ¬ Nonempty (Presentation (C := fun _ : Unit => Empty) (E := fun _ => Empty)
      (Y := fun _ => Unit) (N := fun _ => Unit) (R := fun _ => Bool) (absent prim)
      (fun _ _ _ => true)) := by
  rintro ⟨across⟩
  exact Bool.false_ne_true (across.replies () (a₁ := false) (a₂ := true) rfl)

end QuodLibraryTests.Commitment.Interfaces
