module

public import DemonstrandumTests.Source.TwoCalls
public import Demonstrandum.Theory.Compose.Decided
public import Demonstrandum.Bridge.Coins
public import Demonstrandum.Theory.Interaction.Coinless
import DemonstrandumTests.Support.KernelRfl

/-!
# The records of a description with two calls, from its children's

The parent of `DemonstrandumTests.Source.TwoCalls` hears a bit, calls a first child at it,
checks its own claim and calls a second child at the bit; its output is the second child's. Its
export is built from exports of its children over their exported interactions, which the proofs
do not unfold, and from exports of its own steps, each an interaction whose acceptance settles
the relation (`Export.ofAccepts`): entering the frame, the bit heard, the shared computation, the
check and leaving. The children's exports enter the frame by `Export.inFrame`, the parts are put
in sequence by `Export.seq`, and the export of that sequence carries to the parent's
interaction, which agrees with it.

At the concrete children, the check of a bit is exported at the relation that its claim is the
bit true and the branch on a claim at the relation that its claim is a bit, so the parent's
export says that its claim is true and that some bit is both; the check of a bit has no export
at the relation that its claim is the bit false (`checker_not_sound_false`).

The first child's output is not the parent's, and no step after it says anything of it: so the
parent's export asks the first child's export at an output relation that every output meets,
a proof and not a reduction. The second child's output relation is the parent's.
-/

namespace DemonstrandumTests.Source.TwoCallsRecords

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources
  DemonstrandumTests.Source.TwoCalls OracleSpec OracleComp
open DemonstrandumTests.Source.Blocks (I V answers read checkerExport)

@[expose] public section

/-- The sampling of the descriptions: they have no primitive type, and their carriers have one
value each. -/
def sampling : Sampling I := ⟨fun _ _ => (inferInstance : SampleableType Unit)⟩

/-- The uniform sampler of every coin type. -/
noncomputable instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf I type) :=
  sampling.uniform type

variable (first second : Exported vocabulary)

/-! ## Soundness -/

section Soundness

variable {FirstWitness SecondWitness SecondOutputWitness : Type}
  (relationFirst : V → FirstWitness → Prop) (relationSecond : V → SecondWitness → Prop)
  (relationSecondOut : V → SecondOutputWitness → Prop)

/-- Before leaving: the second child's output relation at the value that the decision holds
first. -/
def soundLeave (frame : Frame I.carrier) (witness : SecondOutputWitness) : Prop :=
  relationSecondOut (Frame.decidedAt 0 frame) witness

/-- Before the check: the second child's relation at the bit that the hearer holds second, and
the claim, the decision's fifth value, true. -/
def soundCheck (frame : Frame I.carrier) (witness : Unit × SecondWitness) : Prop :=
  relationSecond (Frame.heldAt 1 frame) witness.2 ∧ frame.decision[4]? = some (.bool true)

/-- What the parent owes before the first call: the second child's relation at the bit that the
hearer holds first, and the claim, the decision's third value, true. -/
def soundOwed (frame : Frame I.carrier) (witness : Unit × SecondWitness) : Prop :=
  relationSecond (Frame.heldAt 0 frame) witness.2 ∧ frame.decision[2]? = some (.bool true)

/-- Before the shared computation: both children's relations at the bit that the hearer holds
first, and the claim, the decision's second value, true. -/
def soundShared (frame : Frame I.carrier) (witness : (Unit × SecondWitness) × FirstWitness) :
    Prop :=
  relationSecond (Frame.heldAt 0 frame) witness.1.2 ∧ frame.decision[1]? = some (.bool true) ∧
    relationFirst (Frame.heldAt 0 frame) witness.2

/-- Before the bit is heard: the claim, the decision's first value, true, and both children's
relations at some bit. -/
def soundHear (frame : Frame I.carrier) (witness : (Unit × SecondWitness) × FirstWitness) :
    Prop :=
  frame.decision[0]? = some (.bool true) ∧
    ∃ bit, relationSecond bit witness.1.2 ∧ relationFirst bit witness.2

/-- **What the parent's soundness says**: its claim is true, and some bit is in the relations of
both children. -/
def claimSound (claim : V) (witness : FirstWitness × SecondWitness) : Prop :=
  claim = .bool true ∧ ∃ bit, relationFirst bit witness.1 ∧ relationSecond bit witness.2

/-- Leaving with the decision's first value. -/
noncomputable def leaveExport : Export leave (soundLeave relationSecondOut) relationSecondOut :=
  Export.ofAccepts (fun _ _ witness => witness) fun frame _ _ output witness _ accepted related => by
    have found : frame.decision[0]? = some output := accepted
    simpa [soundLeave, Frame.decidedAt, found] using related

/-- The second child in the frame, its claim the bit that the hearer holds second. -/
noncomputable def secondFramedExport
    (secondExport : Export (second.interaction I read answers []) relationSecond relationSecondOut) :
    Export (secondInFrame second)
      (fun frame (witness : Unit × SecondWitness) => True ∧
        relationSecond (Frame.heldAt 1 frame) witness.2) (soundLeave relationSecondOut) :=
  secondExport.inFrame (Frame.heldAt 1) Frame.afterCall (Frame.decidedAt 0) (fun _ _ _ => rfl)
    (fun _ _ => True) (soundLeave relationSecondOut) (fun witness => ((), witness))
    fun _ _ _ _ related => ⟨trivial, related⟩

/-- The told check: where it accepts, the claim is true and the frame is unchanged. -/
noncomputable def checkExport :
    Export (blockOf first second checkBlock) (soundCheck relationSecond)
      (fun frame (witness : Unit × SecondWitness) => True ∧
        relationSecond (Frame.heldAt 1 frame) witness.2) :=
  Export.ofAccepts (fun _ _ witness => witness) fun frame _ entries after witness reached accepted
      related => by
    have none : entries = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second checkBlock reached)
    subst none
    obtain ⟨hearer, decided⟩ := accepted
    obtain ⟨result, answered, same⟩ := Option.map_eq_some_iff.mp decided
    obtain ⟨holds, rfl⟩ := check_decides_some first second answered
    simp only [List.reverse_nil, List.nil_append] at hearer
    refine ⟨?_, holds⟩
    simpa [Frame.heldAt, hearer] using related.2

/-- The first child in the frame, its claim the bit that the hearer holds first; its output is
not the parent's, so it is a proof: its output relation holds of every output. -/
noncomputable def firstFramedExport
    (firstExport : Export (first.interaction I read answers []) relationFirst
      (fun _ (_ : Unit) => True)) :
    Export (firstInFrame first)
      (fun frame (witness : (Unit × SecondWitness) × FirstWitness) =>
        soundOwed relationSecond frame witness.1 ∧ relationFirst (Frame.heldAt 0 frame) witness.2)
      (soundCheck relationSecond) :=
  firstExport.inFrame (Frame.heldAt 0) Frame.afterCall (Frame.decidedAt 0) (fun _ _ _ => rfl)
    (soundOwed relationSecond) (soundCheck relationSecond) (fun witness => (witness, ()))
    fun frame transcript output witness related => by
      refine ⟨?_, trivial⟩
      simpa [soundCheck, soundOwed, Frame.heldAt, Frame.afterCall] using related

/-- The shared computation: it puts one value in front of the decision's. -/
noncomputable def sharedExport :
    Export (blockOf first second sharedBlock) (soundShared relationFirst relationSecond)
      (fun frame (witness : (Unit × SecondWitness) × FirstWitness) =>
        soundOwed relationSecond frame witness.1 ∧ relationFirst (Frame.heldAt 0 frame) witness.2) :=
  Export.ofAccepts (fun _ _ witness => witness) fun frame _ entries after witness reached accepted
      related => by
    have none : entries = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second sharedBlock reached)
    subst none
    obtain ⟨hearer, decided⟩ := accepted
    rw [shared_decides] at decided
    simp only [Option.map_some, Option.some.injEq] at decided
    simp only [List.reverse_nil, List.nil_append] at hearer
    obtain ⟨⟨second', claimed⟩, firstRelated⟩ := related
    refine ⟨?_, ?_, ?_⟩
    · simpa [Frame.heldAt, hearer] using second'
    · simpa [← decided] using claimed
    · simpa [Frame.heldAt, hearer] using firstRelated

/-- The bit heard: it is put in front of the hearer's and the decision's values. -/
noncomputable def hearExport :
    Export (blockOf first second hearBlock) (soundHear relationFirst relationSecond)
      (soundShared relationFirst relationSecond) :=
  Export.ofAccepts (fun _ _ witness => witness) fun frame _ entries after witness reached accepted
      related => by
    obtain ⟨entry, rfl⟩ : ∃ entry, entries = [entry] := by
      have one := entries_reached first second hearBlock reached
      match entries, one with
      | [entry], _ => exact ⟨entry, rfl⟩
    obtain ⟨hearer, decided⟩ := accepted
    rw [hear_decides] at decided
    simp only [Option.map_some, Option.some.injEq] at decided
    simp only [List.reverse_singleton, List.singleton_append] at hearer
    obtain ⟨second', claimed, firstRelated⟩ := related
    refine ⟨by simpa [← decided] using claimed, Frame.heldAt 0 after, ?_, ?_⟩
    · exact second'
    · exact firstRelated

/-- Entering the frame of the claim. -/
noncomputable def enterExport :
    Export (Block.enter (Message := V) I) (claimSound relationFirst relationSecond)
      (soundHear relationFirst relationSecond) :=
  Export.ofAccepts (fun _ _ witness => (witness.2, witness.1.2))
    fun claim _ _ frame witness _ entered related => by
      have same : frame = Frame.ofClaim claim := entered
      subst same
      obtain ⟨claimed, bit, second', firstRelated⟩ := related
      simp only [Frame.ofClaim, List.getElem?_cons_zero, Option.some.injEq] at claimed
      exact ⟨claimed, bit, firstRelated, second'⟩

/-- **The export of the parent's sequence with each call the child in the frame**, from the
children's exports and the parent's own steps. -/
noncomputable def framedExport
    (firstExport : Export (first.interaction I read answers []) relationFirst
      (fun _ (_ : Unit) => True))
    (secondExport : Export (second.interaction I read answers []) relationSecond
      relationSecondOut) :
    Export (framed first second) (claimSound relationFirst relationSecond) relationSecondOut :=
  Export.seq (fun claim _ => Frame.ofClaim claim) (enterExport relationFirst relationSecond)
    (Export.seq (afterOf first second hearBlock) (hearExport first second relationFirst relationSecond)
      (Export.seq (afterOf first second sharedBlock)
        (sharedExport first second relationFirst relationSecond)
        (Export.seq (firstAfter first) (firstFramedExport first relationFirst relationSecond firstExport)
          (Export.seq (afterOf first second checkBlock) (checkExport first second relationSecond)
            (Export.seq (secondAfter second)
              (secondFramedExport second relationSecond relationSecondOut secondExport)
              (leaveExport relationSecondOut))))))

end Soundness

/-! ## The parent's records -/

section Parent

variable {FirstWitness SecondWitness SecondOutputWitness : Type}
  {relationFirst : V → FirstWitness → Prop} {relationSecond : V → SecondWitness → Prop}
  {relationSecondOut : V → SecondOutputWitness → Prop}
  (supported : Supported vocabulary (parent 5 first.description second.description))

/-- **The parent's export**, from its children's exports: where the parent accepts with an
output in the second child's output relation, its claim is true and some bit is in both
children's relations, at the errors of the children's records in the sequence. -/
noncomputable def parentExport
    (firstExport : Export (first.interaction I read answers []) relationFirst
      (fun _ (_ : Unit) => True))
    (secondExport : Export (second.interaction I read answers []) relationSecond
      relationSecondOut) :
    Export ((whole first second supported).interaction I read answers [])
      (claimSound relationFirst relationSecond) relationSecondOut :=
  (framedExport first second relationFirst relationSecond relationSecondOut firstExport
    secondExport).ofInside (whole_agree_framed first second supported).1

end Parent

/-! ## At the concrete children -/

/-- A hearing that is done reaches only its end, at the empty path. -/
theorem advance_done {ended transcript : V} {path : Path V (CoinTypeOf vocabulary) (CoinOf I)}
    (reached : (Hearing.done ended : Hearing V (CoinTypeOf vocabulary) (CoinOf I) V).advance path =
      some (.done transcript)) :
    transcript = ended ∧ path = [] := by
  cases path with
  | nil => simp_all [Hearing.advance]
  | cons step rest => cases step <;> simp [Hearing.advance] at reached

/-- What the check of a bit accepts: its claim is the bit true. -/
theorem checker_accepts {claim output : V}
    (accepted : (checkerExport.interaction I read answers []).accepts claim (.tuple []) output) :
    claim = .bool true := by
  cases claim with
  | bool value =>
    cases value
    · exact absurd (accepted.symm.trans rfl) (Option.some_ne_none output)
    · rfl
  | _ => exact absurd (accepted.symm.trans rfl) (Option.some_ne_none output)

/-- The check of a bit at the true claim accepts, with the claim as its output. -/
theorem checker_accepts_true :
    (checkerExport.interaction I read answers []).accepts (.bool true) (.tuple []) (.bool true) := by
  show answeredBy I answers (linkedDecision I checkerExport.description [] (.bool true) (.tuple [])) =
    some (.bool true)
  kernel_rfl

/-- **The first child's export**: where the check of a bit accepts, its claim is the bit true. -/
noncomputable def checkerSound :
    Export (checkerExport.interaction I read answers []) (fun claim (_ : Unit) => claim = .bool true)
      (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ _ => ()) fun claim _ _ _ _ reached accepted _ => by
    obtain ⟨rfl, -⟩ := advance_done (show (Hearing.done (.tuple [])).advance _ = _ from reached)
    exact checker_accepts accepted

/-- **The second child's export**: where the branch on a claim ends, the claim is a bit. Its
acceptance says nothing of its coin: a true claim accepts at either coin. -/
noncomputable def branchSound :
    Export (onClaimExport.interaction I read answers []) (fun claim (_ : Unit) => ∃ bit, claim = .bool bit)
      (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ _ => ()) fun claim path transcript _ _ reached _ _ => by
    cases claim with
    | bool value => exact ⟨value, rfl⟩
    | _ =>
      exfalso
      change (Hearing.reject : Hearing V (CoinTypeOf vocabulary) (CoinOf I) V).advance path =
        some (.done transcript) at reached
      cases path <;> simp [Hearing.advance] at reached

/-- **The parent's export at the concrete children**: where the parent accepts, its claim is the
bit true, and some bit is the bit true, which the first child checked, and is a bit, on which
the second branched. -/
noncomputable def concreteSound :
    Export (concrete.interaction I read answers [])
      (claimSound (fun claim (_ : Unit) => claim = .bool true)
        (fun claim (_ : Unit) => ∃ bit, claim = .bool bit)) (fun _ (_ : Unit) => True) :=
  parentExport checkerExport onClaimExport concreteSupported checkerSound branchSound

/-- **Control**: the first child has no export at the relation that its claim is the bit
false. The check of a bit accepts the true claim on a path with no coin, and a record of an
interaction gives, on an accepted path with no coin, a witness of the claim whatever its error;
so the parent's record would rest on a false fact of its first child. -/
theorem checker_not_sound_false :
    Export (checkerExport.interaction I read answers []) (fun claim (_ : Unit) => claim = .bool false)
      (fun _ (_ : Unit) => True) → False := fun evidence => by
  obtain ⟨_, wrong⟩ := evidence.record.coinless_perfect (.bool true) [] (.tuple []) (.bool true) ()
    rfl (fun _ member => nomatch member) checker_accepts_true trivial
  exact absurd wrong (by simp)

end

end DemonstrandumTests.Source.TwoCallsRecords
