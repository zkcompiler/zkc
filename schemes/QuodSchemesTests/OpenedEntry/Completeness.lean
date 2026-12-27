module

public import Demonstrandum.Bridge.Opening.Names
public import QuodSchemes.OpenedEntry.Evidence
import QuodSchemes.OpenedEntry.Speaker
import QuodSchemes.OpenedEntry.Stage

/-! Completeness of the opened entry at the ideal interaction and as a round, and its controls.

**At the ideal interaction.** The honest prover commits to the payload that a map of witnesses
gives. Where that payload answers each entry of the witness at its position (`ReadsBack`), the ideal
decision of the scheme accepts a related claim at every two positions and natural drawn
(`ideal_accepts_related`): a witness in the relation is the vector of zeros with a true claim, so
the answer at the sum of any two positions is zero and the check passes, and the decision gives the
empty tuple (`ideal_outputs_iff`). A payload of the kind is a vector, so the payload of a witness is
the witness itself, which the interpretation reads back (`witness_readsBack`). The goal of
completeness does not read this. The instance is the vector of zeros with the true claim, at the
scheme's library. The relation that some entry is zero would not do: zero and then five at each
other position would be a witness of the true claim, and the honest prover that commits it is
refused at the positions one and zero and the natural zero.

**As a round.** The speaking group is the prover of the round by the library's theorem on its class,
and what the scheme says is that the round completes at a related claim and witness
(`QuodSchemes.OpenedEntry.Speaker.opening_completes`). Zero and then fives commits as well as the
vector of zeros, and the round does not complete at it (`firstZero_incomplete`), whatever is asked
of what the prover returns.
-/

namespace QuodSchemesTests.OpenedEntry.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Speaker
open QuodSchemes.OpenedEntry (L)

/-! ## At the ideal interaction -/

@[expose] public section

variable {I : Interpretation vocabulary} {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- **The ideal decision gives the empty tuple exactly where the answer passes the check.** -/
theorem ideal_outputs_iff (profile : Nat)
    (tagged : List UInt8 × El I.carrier .bool) (held : Unit × Payload entriesLabel)
    (first second : Fin length) (drawn : Fin size) :
    ((idealNames I profile).ideal (fun _ => Unit) read).accepts tagged
        (openedView first second drawn, [⟨entriesLabel, held⟩]) (.tuple []) ↔
      passes (answerNat (read entriesLabel held.2 (positionAt (first + second)))) drawn
        tagged.2 = true := by
  change (simulateQ (reads read) (decideWith
    (byPosition ([⟨entriesLabel, held⟩] : Handles OracleLabel (Salted (fun _ => Unit) Payload)))
    (decidingOf I
      (meaning I decision [] [.bool tagged.2, openedView first second drawn]))).run).run =
        some (.tuple []) ↔ _
  rw [deciding_same, openedView,
    opening_deciding (show Bool from tagged.2) ⟨0⟩ first second drawn,
    decidingAt_queryNode (I := I) ⟨0⟩ (first + second)]
  simp [decideWith, OptionT.run_bind, Option.elimM, byPosition, reads]
  split
  · rename_i passed
    exact iff_of_true (by simp) passed
  · rename_i failed
    exact iff_of_false (by simp) failed

/-- A map of witnesses to payloads reads back: the payload of a witness answers its entry at each
position. -/
def ReadsBack (commit : El I.carrier witnessType → Payload entriesLabel) : Prop :=
  ∀ witness place, answerNat (read entriesLabel (commit witness) (positionAt place)) =
    entryOf witness place

/-- **The ideal decision accepts a related claim**, where the map of witnesses reads back: at the
witness's payload, any two positions and any natural drawn, the decision gives the empty tuple,
since a witness in the relation is zero at the sum of the positions and the claim is true. -/
theorem ideal_accepts_related (profile : Nat)
    (commit : El I.carrier witnessType → Payload entriesLabel) (readsBack : ReadsBack read commit)
    (tagged : List UInt8 × El I.carrier .bool) (witness : El I.carrier witnessType)
    (related : inRelation I Zero.linked [] .bool witnessType tagged.2 witness)
    (first second : Fin length) (drawn : Fin size) :
    ((idealNames I profile).ideal (fun _ => Unit) read).accepts tagged
      (openedView first second drawn, [⟨entriesLabel, ((), commit witness)⟩]) (.tuple []) := by
  obtain ⟨claimed, zero⟩ := (relates_iff _ _).mp related
  exact (ideal_outputs_iff read profile tagged ((), commit witness) first second drawn).mpr
    ((passes_iff _ _ _).mpr
      (.inr ⟨claimed, (readsBack witness (Fin.add first second)).trans (zero _)⟩))

/-- **The payload of a witness is the witness**: the interpretation reads each entry back at its
position. -/
theorem witness_readsBack (I : Interpretation vocabulary) :
    ReadsBack I.read fun witness => (witness : PayloadOf I entriesLabel) :=
  fun _ _ => rfl

end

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
