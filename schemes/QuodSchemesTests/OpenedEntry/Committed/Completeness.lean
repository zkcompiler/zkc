module

import QuodSchemes.OpenedEntry.Committed.Completeness
import QuodSchemes.OpenedEntry.Committed.Stage

/-! The controls of completeness of the opened entry at the ideal interaction.

At the scheme's library, the ideal decision accepts a related claim at its witness, at every two
positions and natural drawn
(`QuodSchemes.OpenedEntry.Committed.Completeness.ideal_accepts_related`); the vector of zeros with
the true claim is the instance. The relation that some entry is zero would not do: zero and then
five at each other position would be a witness of the true claim, and the honest prover that commits
it is refused at the positions one and zero and the natural zero.
-/

namespace QuodSchemesTests.OpenedEntry.Committed.Completeness

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Committed QuodSchemes.OpenedEntry.Committed.Protocol
open QuodSchemes.OpenedEntry.Committed.Evidence QuodSchemes.OpenedEntry.Committed.Relation
open QuodSchemes.OpenedEntry.Committed.Completeness
open QuodSchemes.OpenedEntry.Committed.Stage (L)

/- The hearer in hand is read through its equations; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.OpenedEntry.Committed.Generated.hearer

/-- A vector as a payload of the kind: itself. -/
noncomputable def held (witness : El L.carrier witnessType) : PayloadOf L entriesLabel := witness

-- A related claim is accepted at its witness, at every two positions and natural drawn: the
-- interpretation reads each entry back.
example (tagged : List UInt8 × El L.carrier .bool) (witness : El L.carrier witnessType)
    (related : inRelation L relationR [] .bool witnessType tagged.2 witness)
    (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).ideal (fun _ => Unit) L.read).accepts tagged
      (openedView first second drawn, [⟨entriesLabel, ((), held witness)⟩])
      (.tuple []) :=
  ideal_accepts_related L.read 0 held (witness_readsBack L) tagged witness related first second
    drawn

-- The vector of zeros with the true claim is decided with the empty tuple at every two positions
-- and natural drawn.
example (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).ideal (fun _ => Unit) L.read).accepts ([], true)
      (openedView first second drawn, [⟨entriesLabel, ((), held zeroVector)⟩])
      (.tuple []) :=
  (ideal_outputs_iff _ 0 _ _ first second drawn).mpr
    ((passes_iff _ _ _).mpr (.inr ⟨rfl, witness_readsBack L _ _⟩))

/-- Zero, and then five at each other position. -/
def firstZero : El L.carrier witnessType :=
  fun place => if place.val = 0 then (0 : Nat) else (5 : Nat)

-- The control: zero and then fives has an entry zero, so it would be a witness of the true claim
-- under the relation that some entry is zero; the ideal decision refuses it at that vector, at the
-- positions one and zero and the natural zero.
example : ∃ place, entryOf firstZero place = 0 := ⟨⟨0, by decide⟩, rfl⟩
example : ¬ ((idealNames L 0).ideal (fun _ => Unit) L.read).accepts ([], true)
    (openedView ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
      [⟨entriesLabel, ((), held firstZero)⟩]) (.tuple []) := fun accepted => by
  have passed : passes (entryOf firstZero (⟨1, by decide⟩ + ⟨0, by decide⟩))
      (⟨0, by decide⟩ : Fin size) true = true :=
    (ideal_outputs_iff _ 0 _ _ _ _ _).mp accepted
  exact absurd passed (by decide)

end QuodSchemesTests.OpenedEntry.Committed.Completeness
