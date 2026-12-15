module

public import QuodSchemes.OpenedEntry.Soundness
public import Demonstrandum.Theory.Compose.Complete

/-!
# An entry opened: completeness at the ideal interaction

The honest prover of the stage says one oracle message, the vector of its witness, committed as
the payload that a map of witnesses gives (`honestSays`). Where the map's payload answers each
entry of the witness at its position (`ReadsBack`), the ideal interaction of the scheme is
complete with no error (`idealComplete`): a witness in the relation is the vector of zeros with a
true claim, so the answer at the sum of any two positions is zero and the check passes at every
natural drawn, and the decision gives the empty tuple (`ideal_outputs_iff`). The record is in the
form that the route of completeness through a provider takes
(`Demonstrandum.Provider.compile_spoken_passes`): at the ideal interaction of the scheme's names at
the provider's reading, read with an output function of the view.

At the scheme's table the map writes each entry in the format of the profile at its leaf
(`witnessLeaves`), which the tree provider reads back (`witnessLeaves_readsBack`), and the record
is `tableComplete`. The scheme's goal of completeness is proved from this record through the law
of the prover's code, with the tie of the speaking group's program to this prover
(`QuodSchemes.OpenedEntry.Prover`).
-/

namespace QuodSchemes.OpenedEntry.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation

/- The hearer in hand is read through its equations; the elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer

@[expose] public section

variable {I : Interpretation vocabulary} {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- **The ideal decision gives the empty tuple exactly where the answer passes the check**, where
the interpretation applies the check's functions as their laws. -/
theorem ideal_outputs_iff (laws : CheckLaw I) (profile : Nat)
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
    opening_deciding laws (show Bool from tagged.2) ⟨0⟩ first second drawn,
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

/-- **The honest prover of the stage**: the oracle message of the witness's payload, at every
path. -/
def honestSays (commit : El I.carrier witnessType → Payload entriesLabel)
    (witness : El I.carrier witnessType) :
    Path (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload)) (CoinTypeOf vocabulary)
      (CoinOf I) → Option (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload)) :=
  fun _ => some (.oracle entriesLabel ((), commit witness))

/-- **The record of completeness at the ideal interaction, with no error**, where the
interpretation applies the check's functions as their laws and the map of witnesses reads back:
the honest run hears the witness's payload, draws two positions and a natural, and the decision
gives the empty tuple, since a witness in the relation is zero at the sum of the positions and the
claim is true. -/
noncomputable def idealComplete [∀ type, SampleableType (CoinOf I type)] (laws : CheckLaw I)
    (profile : Nat) (commit : El I.carrier witnessType → Payload entriesLabel)
    (readsBack : ReadsBack read commit) :
    Complete ((idealNames I profile).ideal (fun _ => Unit) read)
      (fun claim transcript =>
        (fun (_ : List UInt8 × El I.carrier .bool) (_ : Val I.carrier) =>
          (.tuple [] : Val I.carrier)) claim transcript.1)
      (fun tagged witness => inRelation I relationR [] .bool witnessType tagged.2 witness)
      (fun _ (_ : Unit) => True) 0 where
  speak _ witness := honestSays commit witness
  carry _ _ _ := some ()
  fails tagged witness related := by
    refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun ended inside failed => failed ?_)
    rw [idealNames_hearing] at inside
    simp only [idealHearing, positionHearing, secondHearing, targetHearing, Hearing.honest,
      honestSays] at inside
    simp at inside
    simp only [Hearing.honest] at inside
    simp at inside
    obtain ⟨first, second, drawn, -, rfl⟩ := inside
    obtain ⟨claimed, zero⟩ := (relates_iff laws.zero _ _).mp related
    refine ⟨(ideal_outputs_iff read laws profile tagged ((), commit witness) first second
      drawn).mpr ((passes_iff _ _ _).mpr (.inr ⟨claimed, ?_⟩)), (), rfl, trivial⟩
    exact (readsBack witness (Fin.add first second)).trans (zero _)

end

/-! ## At the scheme's table -/

@[expose] public section

open QuodSchemes.OpenedEntry.Soundness (L check_law coins nat_readsBack)

attribute [local instance] coins

/-- The leaves of the tree of a vector are as many as its entries. -/
theorem leaves_length : 2 ^ (treeLayout L 0).depth entriesLabel = length := by
  decide

/-- **The payload of a witness at the tree provider**: each entry in the format of the profile at
its leaf. -/
noncomputable def witnessLeaves (witness : El L.carrier witnessType) :
    Fin (2 ^ (treeLayout L 0).depth entriesLabel) → ByteArray :=
  fun leaf => itemBytes L 0 .nat (entryOf witness (Fin.cast leaves_length leaf))

/-- The tree provider reads back the payload of a witness. -/
theorem witnessLeaves_readsBack : ReadsBack (treeProvider L 0 1).read witnessLeaves := by
  intro witness place
  have read : readValue L.formats 0 .nat (writeValue L.formats 0 .nat (entryOf witness place)) =
      some (entryOf witness place, []) :=
    nat_readsBack (entryOf witness place)
  simp only [treeLayout, witnessLeaves, itemBytes, chunkReader, answerNat]
  have index : Fin.cast leaves_length (vectorIndex L entriesLabel (positionAt place)) = place :=
    Fin.ext (vectorIndex_of_nat (positionAt place) (index := place.val) rfl place.isLt)
  have entry : entryOf witness (Fin.cast leaves_length
      (vectorIndex L entriesLabel (positionAt place))) = entryOf witness place :=
    congrArg (entryOf witness) index
  erw [entry, read]
  rfl

/-- **The record of completeness at the scheme's table**, with no error: at the scheme's library
and the tree provider's reading, the honest prover commits the leaves of its witness. -/
noncomputable def tableComplete :=
  idealComplete (treeProvider L 0 1).read check_law 0 witnessLeaves witnessLeaves_readsBack

end

end QuodSchemes.OpenedEntry.Completeness
