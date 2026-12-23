module

import QuodLibrary.Commitment.Interfaces

/-! The rules at the labels that no use serves, and the rules with no commitment: every label of
the first extracts, so they meet the premise of the interface's transfer (`Rules.transfer`),
which asks it of every label; the second presents no label that has two answers. -/

namespace QuodLibraryTests.Commitment.Interfaces

open Demonstrandum Demonstrandum.Opening OracleSpec QuodLibrary.Commitment

/-- Every label of the rules at the unserved labels extracts. -/
example {ι L : Type} (prim : OracleSpec.{0, 0} ι) {Y N R : L → Type} (read : ∀ l, Y l → N l → R l) :
    ∃ extract : ∀ l, Empty → OracleSpec.QueryLog prim → Y l,
      ∀ l, (unserved prim read).holding l = .extracts (extract l) :=
  ⟨fun _ root _ => (nomatch root), fun _ => congrArg _ (funext fun root => (nomatch root))⟩

/-- The rules with no commitment present no label that has two answers. -/
example {ι : Type} (prim : OracleSpec.{0, 0} ι) :
    ¬ Nonempty (Presentation (C := fun _ : Unit => Empty) (E := fun _ => Empty)
      (Y := fun _ => Unit) (N := fun _ => Unit) (R := fun _ => Bool) (absent prim)
      (fun _ _ _ => true)) := by
  rintro ⟨across⟩
  exact Bool.false_ne_true (across.replies () (a₁ := false) (a₂ := true) rfl)

end QuodLibraryTests.Commitment.Interfaces
