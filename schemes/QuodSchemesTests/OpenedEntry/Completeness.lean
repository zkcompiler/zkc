module

import QuodSchemes.OpenedEntry.Completeness

/-! The controls of completeness of the opened entry at the ideal interaction.

At the scheme's table, the ideal decision accepts a related claim at the leaves of its witness,
at every two positions and natural drawn
(`QuodSchemes.OpenedEntry.Completeness.ideal_accepts_related`); the vector of zeros with the
true claim is the instance. The relation that some entry is zero would not do: zero and then
five at each other position would be a witness of the true claim, and the honest prover that
commits it is refused at the positions one and zero and the natural zero.
-/

namespace QuodSchemesTests.OpenedEntry.Completeness

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Evidence
open QuodSchemes.OpenedEntry.Relation QuodSchemes.OpenedEntry.Completeness
open QuodSchemes.OpenedEntry.Soundness (L check_law coins)

attribute [local instance] coins

/- The hearer in hand is read through its equations; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.OpenedEntry.Generated.hearer

-- A related claim is accepted at the leaves of its witness, at every two positions and natural
-- drawn: the tree provider reads back the leaves.
example (tagged : List UInt8 × El L.carrier .bool) (witness : El L.carrier witnessType)
    (related : inRelation L relationR [] .bool witnessType tagged.2 witness)
    (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts tagged
      (openedView first second drawn, [⟨entriesLabel, ((), witnessLeaves witness)⟩])
      (.tuple []) :=
  ideal_accepts_related (treeProvider L 0 1).read check_law 0 witnessLeaves
    witnessLeaves_readsBack tagged witness related first second drawn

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
-- under the relation that some entry is zero; the ideal decision refuses it at the leaves of
-- that vector, at the positions one and zero and the natural zero.
example : ∃ place, entryOf firstZero place = 0 := ⟨⟨0, by decide⟩, rfl⟩
example : ¬ ((idealNames L 0).ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts ([], true)
    (openedView ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
      [⟨entriesLabel, ((), witnessLeaves firstZero)⟩]) (.tuple []) := fun accepted => by
  have passed := (ideal_outputs_iff _ check_law 0 _ _ _ _ _).mp accepted
  have answer := witnessLeaves_readsBack firstZero (⟨1, by decide⟩ + ⟨0, by decide⟩)
  erw [answer] at passed
  exact absurd passed (by decide)

end QuodSchemesTests.OpenedEntry.Completeness
