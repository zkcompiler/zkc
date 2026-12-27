module

public import QuodLibrary.Catalogue
public import QuodLibrary.Provers
public import QuodSchemes.OpenedEntry.Spec
import QuodLibrary.Transport.Chosen

/-!
# The deployment that the opened entry chooses

The text chooses the deployment as data (`QuodSchemes.OpenedEntry.choices`): the line at the
scheme's purpose, and the tree over a hash of its own as the commitment to the kind of the entries.
The library's catalogue places the transport and the tree (`units`), which declare the scheme's
vocabulary together (`vocabulary_placed`), and the tree gives the scheme's one use (`used`). So what
the catalogue makes of the choices, with the library's provers beside it, is the deployment that the
goals of the scheme are stated at (`overLine_chosen`).
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum

@[expose] public section

/-- What the deployment places: the transport and the tree. -/
def units : List PlacedUnit :=
  (choices.all.mapM (QuodLibrary.catalogue.place 3)).get (by decide +kernel)

end

public section

/-- The scheme's vocabulary is what the two units declare together. -/
theorem vocabulary_placed : PlacedUnit.vocabulary choices.kinds units = vocabulary := by
  decide +kernel

/-- The tree that the deployment names gives the scheme's one use, with what a prover runs of it. -/
theorem used : QuodLibrary.catalogue.committingUses QuodLibrary.provers vocabulary choices 3 =
    some (committingUses runs uses) := rfl

/-- What the catalogue makes of the choices is the deployment over the line with that use, however
many values a primitive type has. -/
theorem deployment_chosen (sizes : Key → Option Nat) :
    QuodLibrary.catalogue.deployment QuodLibrary.provers choices 3 sizes =
      QuodLibrary.Transport.committedDeployment vocabulary (committingUses runs uses) purpose 0 slot
        3 sizes := by
  have used := used
  rw [← vocabulary_placed] at used ⊢
  exact QuodLibrary.Transport.deployment_of_commitments (catalogue := QuodLibrary.catalogue)
    (provers := QuodLibrary.provers) rfl rfl (transport := lineUse) rfl rfl rfl
    (Option.some_get _).symm used (by simp [committingUses, uses]) sizes

/-- **The deployment that the goals are stated at is the one that the text chooses**: what the
library's catalogue makes of the choices at blocks of three coins. -/
theorem overLine_chosen : QuodLibrary.catalogue.deployment QuodLibrary.provers choices 3
    library.interpretation.ranks.sizes = overLine := deployment_chosen _

end

end QuodSchemes.OpenedEntry
