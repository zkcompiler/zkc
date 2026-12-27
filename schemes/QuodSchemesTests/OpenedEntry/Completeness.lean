module

import QuodSchemes.OpenedEntry.Completeness
import QuodSchemes.OpenedEntry.Speaker
import QuodSchemes.OpenedEntry.Stage

/-! The controls of completeness of the opened entry, at the ideal interaction and as a round.

At the scheme's library, the ideal decision accepts a related claim at its witness, at every two
positions and natural drawn
(`QuodSchemes.OpenedEntry.Completeness.ideal_accepts_related`); the vector of zeros with
the true claim is the instance. The relation that some entry is zero would not do: zero and then
five at each other position would be a witness of the true claim, and the honest prover that commits
it is refused at the positions one and zero and the natural zero.

The same of the round, whose prover is the speaking group by the library's theorem on its class.
What the scheme says of it is that the round completes at a related claim and witness
(`QuodSchemes.OpenedEntry.Speaker.opening_completes`). Zero and then fives commits as well as the
vector of zeros, and the round does not complete at it (`firstZero_incomplete`), whatever is asked
of what the prover returns.
-/

namespace QuodSchemesTests.OpenedEntry.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Completeness QuodSchemes.OpenedEntry.Speaker
open QuodSchemes.OpenedEntry (L)

/-! ## At the ideal interaction -/

/-- A vector as a payload of the kind: itself. -/
noncomputable def held (witness : El L.carrier witnessType) : PayloadOf L entriesLabel := witness

-- A related claim is accepted at its witness, at every two positions and natural drawn: the
-- interpretation reads each entry back.
example (tagged : List UInt8 × El L.carrier .bool) (witness : El L.carrier witnessType)
    (related : inRelation L Zero.linked [] .bool witnessType tagged.2 witness)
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

/-- At the positions one and zero and the natural zero the check of its entry fails. -/
theorem firstZero_fails : passes (entryOf firstZero (⟨1, by decide⟩ + ⟨0, by decide⟩))
    (⟨0, by decide⟩ : Fin size) true ≠ true := by decide

-- The control: zero and then fives has an entry zero, so it would be a witness of the true claim
-- under the relation that some entry is zero; the ideal decision refuses it at that vector, at the
-- positions one and zero and the natural zero.
example : ∃ place, entryOf firstZero place = 0 := ⟨⟨0, by decide⟩, rfl⟩
example : ¬ ((idealNames L 0).ideal (fun _ => Unit) L.read).accepts ([], true)
    (openedView ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
      [⟨entriesLabel, ((), held firstZero)⟩]) (.tuple []) := fun accepted =>
  firstZero_fails ((ideal_outputs_iff _ 0 _ _ _ _ _).mp accepted)

/-! ## As a round -/

/-- What the speaking role does: it commits to its witness, is given two positions and a natural,
passes the check and computes the output. -/
example : (Round.speakingView Opening.linked).body.steps =
    [.sayHandle entries.key ⟨[], []⟩ 0, .given position, .given position, .given target,
      .check 0 [] [3, 2, 1, 0, 5], .shared (.compute unit (.tuple []))] := rfl

-- It is of the class of the prover of a round, and it asks no sample.
example : Round.isSpoken Opening.linked = true ∧ Round.samples Opening.linked = false := by
  decide +kernel

-- The round completes at the true claim and the vector of zeros.
example : Round.Completes L openingExport [] true (zeroVector, ()) fun _ _ => True :=
  opening_completes true zeroVector relates_zeros

/-- **The round does not complete at zero and then fives**, whatever is asked of what the prover
returns: at the positions one and zero and the natural zero the check behind the handle fails. -/
theorem firstZero_incomplete (holds : El L.carrier (Round.outputType Opening.linked []) →
      ElAll L.carrier (Round.resultTypes Opening.linked []) → Prop) :
    ¬ Round.Completes L openingExport [] true (firstZero, ()) holds := by
  intro completes
  obtain ⟨payload, same, owed⟩ := completes.owed
  obtain rfl : firstZero = payload := Option.some.inj ((decode_encode L.carrier _ _).symm.trans
    ((congrArg (decode L.carrier _) (Option.some.inj same)).trans (decode_encode L.carrier _ _)))
  have checked := (owed (⟨1, by decide⟩ : Fin length) (⟨0, by decide⟩ : Fin length)
    (⟨0, by decide⟩ : Fin size)).1
  have judged := (opening_judged L.read true firstZero ⟨1, by decide⟩ ⟨0, by decide⟩
    ⟨0, by decide⟩).symm.trans (Round.valueOf_eq_some.mp checked)
  exact firstZero_fails (Val.bool.inj (Option.some.inj (Option.some.inj
    (congrArg OptionT.run judged))))

end QuodSchemesTests.OpenedEntry.Completeness
