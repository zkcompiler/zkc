module

public import Demonstrandum.Source.Supported
import Demonstrandum.Semantics.Checked.Larger

/-!
# A description of the class in a larger vocabulary

Whether a linked description is in the class is decided at a vocabulary, that of the units which
the description mentions. It is then in the class at every vocabulary that holds this one
(`Supported.of_holds`), so what is proved from the class reads the description where other units
stand beside them.
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

variable {whole part : Vocabulary}

mutual

/-- A linked description that is checked jointly at a vocabulary is so at every vocabulary that
holds it. -/
theorem typedTree_of_holds (held : whole.holds part = true) :
    (root : ResolvedDescription) → typedTree part root = true → typedTree whole root = true
  | .mk _ _ _ _ slots packages protocols, typed => by
    rw [typedTree] at typed ⊢
    simp only [Bool.and_eq_true] at typed ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨holds, joint⟩, fits⟩, filled⟩, packed⟩, quiet⟩, quietPackages⟩, children⟩ := typed
    exact ⟨⟨⟨⟨⟨⟨⟨Vocabulary.holds_trans held holds, joint⟩, Description.fits_of_holds held fits⟩,
      checkedAll_of_holds held slots filled⟩, checkedPackages_of_holds held packages packed⟩,
      quiet⟩, quietPackages⟩, typedTrees_of_holds held protocols children⟩

/-- The same of the descriptions that fill the slots of one. -/
theorem typedTrees_of_holds (held : whole.holds part = true) :
    (protocols : List (ResolvedDescription × List Size)) → typedTrees part protocols = true →
      typedTrees whole protocols = true
  | [], _ => by rw [typedTrees]
  | (child, _) :: rest, typed => by
    rw [typedTrees, Bool.and_eq_true] at typed ⊢
    exact ⟨typedTree_of_holds held child typed.1, typedTrees_of_holds held rest typed.2⟩

end

/-- **A linked description that is in the class at a vocabulary is in the class at every vocabulary
that holds it.** -/
theorem Supported.of_holds (held : whole.holds part = true) {root : ResolvedDescription}
    (supported : Supported part root) : Supported whole root :=
  ⟨typedTree_of_holds held root supported.1, supported.2⟩

end

end Demonstrandum.Source
