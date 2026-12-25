module

public import QuodSchemes.OpenedEntry.Committed.Evidence
public import Demonstrandum.Bridge.Opening.Names

/-!
# An entry opened: completeness at the ideal interaction

The honest prover of the stage says one oracle message, the vector of its witness, committed as
the payload that a map of witnesses gives. Where the map's payload answers each entry of the
witness at its position (`ReadsBack`), the ideal decision of the scheme accepts a related claim
at every two positions and natural drawn (`ideal_accepts_related`): a witness in the relation is
the vector of zeros with a true claim, so the answer at the sum of any two positions is zero and
the check passes, and the decision gives the empty tuple (`ideal_outputs_iff`).

A payload of the kind is a vector, so the payload of a witness is the witness itself, which the
interpretation reads back (`witness_readsBack`).
-/

namespace QuodSchemes.OpenedEntry.Committed.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Committed.Protocol QuodSchemes.OpenedEntry.Committed.Generated
open QuodSchemes.OpenedEntry.Committed.Evidence QuodSchemes.OpenedEntry.Committed.Relation

/- The hearer in hand is read through its equations; the elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer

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
    (related : inRelation I relationR [] .bool witnessType tagged.2 witness)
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

end QuodSchemes.OpenedEntry.Committed.Completeness
