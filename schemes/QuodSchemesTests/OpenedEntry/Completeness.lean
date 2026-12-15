module

import QuodSchemes.OpenedEntry.Completeness
import Demonstrandum.Theory.Provider.Complete

/-! The controls of completeness of the opened entry at the ideal interaction. The record at the
scheme's table, with no error, is `QuodSchemes.OpenedEntry.Completeness.tableComplete`, in the form
that the route of completeness through a provider takes: the route applies to it at the tree
provider and the scheme's names.

The honest prover's vector of zeros with the true claim is decided with the empty tuple at every
two positions and natural drawn. The relation that some entry is zero would not admit a record
with no error: zero and then five at each other position would be a witness of the true claim,
and the honest prover that commits it is refused at the positions one and zero and the natural
zero.
-/

namespace QuodSchemesTests.OpenedEntry.Completeness

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Evidence
open QuodSchemes.OpenedEntry.Relation QuodSchemes.OpenedEntry.Completeness
open QuodSchemes.OpenedEntry.Soundness (L check_law coins)

attribute [local instance] coins

/- The hearer in hand is read through its equations; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.OpenedEntry.Generated.hearer

-- The record at the scheme's table, at the ideal interaction of the scheme's names at the tree
-- provider's reading, read with an output function of the view, with no error.
noncomputable example :
    Complete ((idealNames L 0).ideal (fun _ => Unit) (treeProvider L 0 1).read)
    (fun claim transcript =>
      (fun (_ : List UInt8 × El L.carrier .bool) (_ : Val L.carrier) =>
        (.tuple [] : Val L.carrier)) claim transcript.1)
    (fun tagged witness => inRelation L relationR [] .bool witnessType tagged.2 witness)
    (fun _ (_ : Unit) => True) 0 :=
  tableComplete

-- The record is in the form that the route of completeness through a provider takes: the route
-- applies to it at the tree provider and the scheme's names, and gives that the compiled honest
-- prover passes at a witness in the relation, where the payloads that the honest prover commits
-- have apart handles and the decision asks each label within the bound.
example (answers) (most : OracleLabel → Nat) (witness : El L.carrier witnessType)
    (related : inRelation L relationR [] .bool witnessType true witness) :=
  Provider.compile_spoken_passes (treeProvider L 0 1) (Provider.tree_opens _ _) answers most
    (idealNames L 0) (output := fun _ _ => (.tuple [] : Val L.carrier))
    (relationIn := fun tagged witness =>
      inRelation L relationR [] .bool witnessType tagged.2 witness)
    (relationOut := fun _ (_ : Unit) => True) tableComplete (claim := ([], true)) related

-- The vector of zeros with the true claim is decided with the empty tuple at every two positions
-- and natural drawn.
example (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts ([], true)
      (openedView first second drawn, [⟨entriesLabel, ((), witnessLeaves zeroVector)⟩])
      (.tuple []) :=
  (ideal_outputs_iff _ check_law 0 _ _ first second drawn).mpr
    ((passes_iff _ _ _).mpr (.inr ⟨rfl, witnessLeaves_readsBack _ _⟩))

/-- Zero, and then five at each other position. -/
def firstZero : El L.carrier witnessType :=
  fun place => if place.val = 0 then (0 : Nat) else (5 : Nat)

-- The control: zero and then fives has an entry zero, so it would be a witness of the true claim
-- under the relation that some entry is zero; its honest prover is refused at the positions one
-- and zero and the natural zero.
example : ∃ place, entryOf firstZero place = 0 := ⟨⟨0, by decide⟩, rfl⟩
example : ¬ ((idealNames L 0).ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts ([], true)
    (openedView ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
      [⟨entriesLabel, ((), witnessLeaves firstZero)⟩]) (.tuple []) := fun accepted => by
  have passed := (ideal_outputs_iff _ check_law 0 _ _ _ _ _).mp accepted
  have answer := witnessLeaves_readsBack firstZero (⟨1, by decide⟩ + ⟨0, by decide⟩)
  erw [answer] at passed
  exact absurd passed (by decide)

end QuodSchemesTests.OpenedEntry.Completeness
