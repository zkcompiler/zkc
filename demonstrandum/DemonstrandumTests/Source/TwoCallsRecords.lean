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

The parent's record of completeness is built alike from its children's records
(`parentComplete`): its own steps complete with no error (`Complete.ofDone` where nothing is
heard), the children's records in the frame (`Complete.inFrame`), the parts in sequence
(`Complete.seq`), and the record carried to the parent, whose output function selects. At the
concrete children, the check of a bit is complete at the true claim with nothing heard
(`checkerComplete`), and the branch on a claim at a bit with no error: at the bit true it draws
one coin and its decision gives an output at either (`branchComplete`); so the parent is complete
at the true claim and the bit true (`concreteComplete`). At the false claim its honest run fails
(`concrete_honest_false_fails`).

The first child's output is not the parent's, and no step after it says anything of it. The
parent takes the first child's export at its own output relation and closes that relation at the
child's accepted ends (`Export.changeOutput` in `parentExport`): the check of a bit keeps its
export at the relation that its output is the bit true (`checkerSound`), which every accepted end
gives (`checker_gives_output`). Its record of completeness is carried forward alike
(`Complete.changeOutput`, `checkerCompleteOut`). An output relation that some value meets and no
accepted end gives cannot be closed so: the output the bit false (`checker_false_not_dropped`,
`checker_read_not_false`), where an export that dropped it would be one that
`checker_not_sound_false` refutes (`checker_false_dropped_refuted`). The second child's output
relation is the parent's.
-/

namespace DemonstrandumTests.Source.TwoCallsRecords

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources
  DemonstrandumTests.Source.TwoCalls OracleSpec OracleComp
open DemonstrandumTests.Source.Blocks (I V answers read checkerExport boolCoin)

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
  secondExport.inFrame (Frame.heldAt 1) Frame.afterCall (fun _ => Frame.decidedAt 0)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => True) (soundLeave relationSecondOut)
    (fun witness => ((), witness)) fun _ _ _ _ _ _ _ related => ⟨trivial, related⟩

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
  firstExport.inFrame (Frame.heldAt 0) Frame.afterCall (fun _ => Frame.decidedAt 0)
    (fun _ _ _ _ _ _ => rfl) (soundOwed relationSecond) (soundCheck relationSecond)
    (fun witness => (witness, ())) fun frame _ transcript output witness _ _ related => by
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

/-- The honest run of the bit heard, the prover saying a bit: the one path that hears it. -/
theorem hear_honest (b : Bool) (frame : Frame I.carrier) :
    ((blockOf first second hearBlock).hearing frame).honest (fun _ => some (.bool b)) =
      pure (some (([.heard (.bool b)] : Path V (CoinTypeOf vocabulary) (CoinOf I)),
        [(.bool b : V)])) := by
  rfl

/-- The told check of the parent passes, with the values unchanged, where the value at four is
true. -/
theorem check_decides_true {values : List V} (holds : values[4]? = some (.bool true)) :
    answeredBy I answers (Local.decidesAll (bench first second) checkBlock.decides [] (.tuple []) 0
      values) = some (0, values) := by
  rcases values with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨c, rest⟩⟩⟩⟩⟩ <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
      reduceCtorEq, Option.some.injEq] at holds
  subst holds
  rfl


/-! ## Completeness -/

section Completeness

variable {FirstWitness SecondWitness FirstOutputWitness SecondOutputWitness : Type}
  (relationFirst : V → FirstWitness → Prop) (relationSecond : V → SecondWitness → Prop)
  (relationFirstOut : V → FirstOutputWitness → Prop)
  (relationSecondOut : V → SecondOutputWitness → Prop)

/-- **What the parent's completeness asks**: a true claim, and a bit with a witness of each
child's relation at it, which the prover says. -/
def claimComplete (claim : V) (witness : Bool × FirstWitness × SecondWitness) : Prop :=
  claim = .bool true ∧ relationFirst (.bool witness.1) witness.2.1 ∧
    relationSecond (.bool witness.1) witness.2.2

/-- Before the bit is heard: the claim, the decision's first value, true. -/
def completeHear (frame : Frame I.carrier) (witness : Bool × FirstWitness × SecondWitness) :
    Prop :=
  frame.decision[0]? = some (.bool true) ∧ relationFirst (.bool witness.1) witness.2.1 ∧
    relationSecond (.bool witness.1) witness.2.2

/-- Before the shared computation: the bit that the hearer holds first, and the claim, the
decision's second value, true. -/
def completeShared (frame : Frame I.carrier) (witness : Bool × FirstWitness × SecondWitness) :
    Prop :=
  frame.hearer[0]? = some (.bool witness.1) ∧ frame.decision[1]? = some (.bool true) ∧
    relationFirst (.bool witness.1) witness.2.1 ∧ relationSecond (.bool witness.1) witness.2.2

/-- What the parent owes before the first call: the bit that the hearer holds first, the claim,
the decision's third value, true, and the second child's relation at the bit. -/
def completeOwed (frame : Frame I.carrier) (witness : Bool × SecondWitness) : Prop :=
  frame.hearer[0]? = some (.bool witness.1) ∧ frame.decision[2]? = some (.bool true) ∧
    relationSecond (.bool witness.1) witness.2

/-- Before the check: the bit that the hearer holds second, the claim, the decision's fifth
value, true, and the second child's relation at the bit. -/
def completeCheck (frame : Frame I.carrier) (witness : Bool × SecondWitness) : Prop :=
  frame.hearer[1]? = some (.bool witness.1) ∧ frame.decision[4]? = some (.bool true) ∧
    relationSecond (.bool witness.1) witness.2

/-- Before leaving: a value that the decision holds first, in the second child's output
relation. -/
def completeLeave (frame : Frame I.carrier) (witness : SecondOutputWitness) : Prop :=
  ∃ output, frame.decision[0]? = some output ∧ relationSecondOut output witness

/-- Entering the frame of the claim. -/
noncomputable def enterComplete :
    Complete (Block.enter (Message := V) I) (fun claim _ => Frame.ofClaim claim)
      (claimComplete relationFirst relationSecond) (completeHear relationFirst relationSecond) 0 :=
  Complete.ofDone (fun _ => ()) (fun _ => rfl) (fun _ witness => witness)
    fun claim _ ⟨claimed, firstRelated, second'⟩ => by
      subst claimed
      exact ⟨rfl, rfl, firstRelated, second'⟩

/-- The bit heard: the prover says its bit. -/
noncomputable def hearComplete :
    Complete (blockOf first second hearBlock) (afterOf first second hearBlock)
      (completeHear relationFirst relationSecond) (completeShared relationFirst relationSecond) 0
    where
  speak _ witness _ := some (.bool witness.1)
  carry _ witness _ := some witness
  fails frame witness related := by
    obtain ⟨claimed, firstRelated, second'⟩ := related
    rw [hear_honest]
    simp [Interaction.passes, Block.after, Block.interaction, hear_decides, completeShared,
      claimed, firstRelated, second']

/-- The shared computation: it puts one value in front of the decision's. -/
noncomputable def sharedComplete :
    Complete (blockOf first second sharedBlock) (afterOf first second sharedBlock)
      (completeShared relationFirst relationSecond)
      (fun frame (witness : (Bool × SecondWitness) × FirstWitness) =>
        completeOwed relationSecond frame witness.1 ∧
          relationFirst (Frame.heldAt 0 frame) witness.2) 0 :=
  Complete.ofDone (fun _ => []) (fun _ => rfl)
    (fun _ witness => ((witness.1, witness.2.2), witness.2.1))
    fun frame _ ⟨held, claimed, firstRelated, second'⟩ => by
      simp [Block.interaction, Block.after, shared_decides, completeOwed, Frame.heldAt, held,
        claimed, firstRelated, second']

/-- The first child in the frame, its claim the bit that the hearer holds first. -/
noncomputable def firstFramedComplete {failure : ENNReal}
    (firstComplete : Complete (first.interaction I read answers []) (first.output answers [])
      relationFirst relationFirstOut failure) :
    Complete (firstInFrame first) (firstAfter first)
      (fun frame (witness : (Bool × SecondWitness) × FirstWitness) =>
        completeOwed relationSecond frame witness.1 ∧
          relationFirst (Frame.heldAt 0 frame) witness.2)
      (completeCheck relationSecond) failure :=
  firstComplete.inFrame (Frame.heldAt 0) Frame.afterCall (completeOwed relationSecond)
    (completeCheck relationSecond) (fun part _ => part)
    fun frame transcript output part _ owed _ => by
      obtain ⟨held, claimed, second'⟩ := owed
      exact ⟨by simpa [Frame.afterCall] using held, by simpa [Frame.afterCall] using claimed,
        second'⟩

/-- The told check: it passes at a true claim, and keeps the frame. -/
noncomputable def checkComplete :
    Complete (blockOf first second checkBlock) (afterOf first second checkBlock)
      (completeCheck relationSecond)
      (fun frame (witness : Unit × SecondWitness) => True ∧
        relationSecond (Frame.heldAt 1 frame) witness.2) 0 :=
  Complete.ofDone (fun _ => []) (fun _ => rfl) (fun _ witness => ((), witness.2))
    fun frame _ ⟨held, claimed, second'⟩ => by
      simp [Block.interaction, Block.after, check_decides_true first second claimed, Frame.heldAt,
        held, second']

/-- The second child in the frame, its claim the bit that the hearer holds second. -/
noncomputable def secondFramedComplete {failure : ENNReal}
    (secondComplete : Complete (second.interaction I read answers []) (second.output answers [])
      relationSecond relationSecondOut failure) :
    Complete (secondInFrame second) (secondAfter second)
      (fun frame (witness : Unit × SecondWitness) => True ∧
        relationSecond (Frame.heldAt 1 frame) witness.2)
      (completeLeave relationSecondOut) failure :=
  secondComplete.inFrame (Frame.heldAt 1) Frame.afterCall (fun _ _ => True)
    (completeLeave relationSecondOut) (fun _ witness => witness)
    fun _ _ output _ _ _ related => ⟨output, rfl, related⟩

/-- Leaving with the decision's first value. -/
noncomputable def leaveComplete :
    Complete leave (fun frame _ => Frame.decidedAt 0 frame) (completeLeave relationSecondOut)
      relationSecondOut 0 :=
  Complete.ofDone (fun _ => ()) (fun _ => rfl) (fun _ witness => witness)
    fun frame _ ⟨output, found, related⟩ => by
      simp only [Frame.decidedAt, found, Option.getD_some]
      exact ⟨found, related⟩

/-- **The record of completeness of the parent's sequence with each call the child in the
frame**, from the children's records and the parent's own steps. -/
noncomputable def framedComplete {failureFirst failureSecond : ENNReal}
    (firstComplete : Complete (first.interaction I read answers []) (first.output answers [])
      relationFirst relationFirstOut failureFirst)
    (secondComplete : Complete (second.interaction I read answers []) (second.output answers [])
      relationSecond relationSecondOut failureSecond) :=
  (Complete.seq (enterComplete relationFirst relationSecond)
    (Complete.seq (hearComplete first second relationFirst relationSecond)
      (Complete.seq (sharedComplete first second relationFirst relationSecond)
        (Complete.seq (firstFramedComplete first relationFirst relationSecond relationFirstOut
            firstComplete)
          (Complete.seq (checkComplete first second relationSecond)
            (Complete.seq (secondFramedComplete second relationSecond relationSecondOut
                secondComplete)
              (leaveComplete relationSecondOut))))))).mono
    (le_of_eq (show (0 : ENNReal) + (0 + (0 + (failureFirst + (0 + (failureSecond + 0))))) =
      failureFirst + failureSecond by simp))

end Completeness

section Parent

variable {FirstWitness SecondWitness SecondOutputWitness : Type}
  {relationFirst : V → FirstWitness → Prop} {relationSecond : V → SecondWitness → Prop}
  {relationSecondOut : V → SecondOutputWitness → Prop}
  (supported : Supported vocabulary (parent 5 first.description second.description))

/-- **The parent's export**, from its children's exports: where the parent accepts with an
output in the second child's output relation, its claim is true and some bit is in both
children's relations, at the errors of the children's records in the sequence. -/
noncomputable def parentExport {FirstOutputWitness : Type}
    {relationFirstOut : V → FirstOutputWitness → Prop}
    (firstExport : Export (first.interaction I read answers []) relationFirst relationFirstOut)
    (closeWith : V → Path V (CoinTypeOf vocabulary) (CoinOf I) → V → FirstOutputWitness)
    (closes : ∀ claim path transcript output,
      ((first.interaction I read answers []).hearing claim).advance path =
        some (.done transcript) →
      (first.interaction I read answers []).accepts claim transcript output →
        relationFirstOut output (closeWith claim path output))
    (secondExport : Export (second.interaction I read answers []) relationSecond
      relationSecondOut) :
    Export ((whole first second supported).interaction I read answers [])
      (claimSound relationFirst relationSecond) relationSecondOut :=
  (framedExport first second relationFirst relationSecond relationSecondOut
    (firstExport.changeOutput (fun claim path output _ => closeWith claim path output)
      fun claim path transcript output _ reached accepted _ =>
        closes claim path transcript output reached accepted)
    secondExport).ofInside (whole_agree_framed first second supported).1

/-- The parent's export has the error of the sequence of its parts, the first child's error the
one of its export at its own output relation. -/
theorem parentExport_error {FirstOutputWitness : Type}
    {relationFirstOut : V → FirstOutputWitness → Prop}
    (firstExport : Export (first.interaction I read answers []) relationFirst relationFirstOut)
    (closeWith : V → Path V (CoinTypeOf vocabulary) (CoinOf I) → V → FirstOutputWitness)
    (closes : ∀ claim path transcript output,
      ((first.interaction I read answers []).hearing claim).advance path =
        some (.done transcript) →
      (first.interaction I read answers []).accepts claim transcript output →
        relationFirstOut output (closeWith claim path output))
    (secondExport : Export (second.interaction I read answers []) relationSecond
      relationSecondOut) :
    (parentExport first second supported firstExport closeWith closes secondExport).error =
      (framedExport first second relationFirst relationSecond relationSecondOut
        (firstExport.changeOutput (fun claim path output _ => closeWith claim path output)
          fun claim path transcript output _ reached accepted _ =>
            closes claim path transcript output reached accepted)
        secondExport).error :=
  rfl

/-- **The parent's record of completeness**, from its children's: at a true claim and a bit in
both children's relations, the parent's honest run fails at most as often as the two children's
together, its output read by the parent's own output function. -/
noncomputable def parentComplete
    {FirstOutputWitness : Type} {relationFirstOut : V → FirstOutputWitness → Prop}
    {failureFirst failureSecond : ENNReal}
    (firstComplete : Complete (first.interaction I read answers []) (first.output answers [])
      relationFirst relationFirstOut failureFirst)
    (secondComplete : Complete (second.interaction I read answers []) (second.output answers [])
      relationSecond relationSecondOut failureSecond) :
    Complete ((whole first second supported).interaction I read answers [])
      ((whole first second supported).output answers [])
      (claimComplete relationFirst relationSecond) relationSecondOut
      (failureFirst + failureSecond) :=
  (framedComplete first second relationFirst relationSecond relationFirstOut relationSecondOut
    firstComplete secondComplete).ofInsideSelects
    (whole_agree_framed first second supported).2
    (Exported.output_fixes read answers (whole first second supported) []).selects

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

/-- What the check of a bit accepts at its end: its claim and its output are the bit true. -/
theorem checker_accepts_output {claim output : V}
    (accepted : (checkerExport.interaction I read answers []).accepts claim (.tuple []) output) :
    claim = .bool true ∧ output = .bool true := by
  obtain rfl := checker_accepts accepted
  exact ⟨rfl, Option.some_injective _ (accepted.symm.trans checker_accepts_true)⟩

/-- The check of a bit at the true claim accepts the output that it reads. -/
theorem checker_accepts_read :
    (checkerExport.interaction I read answers []).accepts (.bool true) (.tuple [])
      (checkerExport.output answers [] (.bool true) (.tuple [])) := by
  show answeredBy I answers (linkedDecision I checkerExport.description [] (.bool true) (.tuple [])) =
    some (checkerExport.output answers [] (.bool true) (.tuple []))
  kernel_rfl

/-- **The first child's export**: where the check of a bit accepts, its claim is the bit true,
and so is its output. -/
noncomputable def checkerSound :
    Export (checkerExport.interaction I read answers []) (fun claim (_ : Unit) => claim = .bool true)
      (fun output (_ : Unit) => output = .bool true) :=
  Export.ofAccepts (fun _ _ _ => ()) fun claim _ _ _ _ reached accepted _ => by
    obtain ⟨rfl, -⟩ := advance_done (show (Hearing.done (.tuple [])).advance _ = _ from reached)
    exact checker_accepts accepted

/-- The first child's export has no error. -/
theorem checkerSound_error : checkerSound.error = fun _ _ => 0 := rfl

/-- At every end that the check of a bit reaches, every output accepted there is the bit true:
where the parent drops the first child's output, it closes there the output relation of the
first child's export. -/
theorem checker_gives_output : ∀ claim path transcript output,
    ((checkerExport.interaction I read answers []).hearing claim).advance path =
      some (.done transcript) →
    (checkerExport.interaction I read answers []).accepts claim transcript output →
      output = .bool true := fun _ _ _ _ reached accepted => by
  obtain ⟨rfl, -⟩ := advance_done (show (Hearing.done (.tuple [])).advance _ = _ from reached)
  exact (checker_accepts_output accepted).2

/-- An export of the check of a bit at the relation that its claim is the bit false, and its
output too: no accepted end has the output false, so it asks nothing. -/
noncomputable def checkerFalse :
    Export (checkerExport.interaction I read answers []) (fun claim (_ : Unit) => claim = .bool false)
      (fun output (_ : Unit) => output = .bool false) :=
  Export.ofAccepts (fun _ _ _ => ()) fun _ _ _ _ _ reached accepted wrong => by
    obtain ⟨rfl, -⟩ := advance_done (show (Hearing.done (.tuple [])).advance _ = _ from reached)
    exact absurd ((checker_accepts_output accepted).2.symm.trans wrong) (by simp)

/-- **Control**: the output relation that the output is the bit false is met by a value, and no
accepted end of the check of a bit gives it; the rule's hypothesis fails at the true claim, whose
end accepts the output true. Were it to hold, the export `checkerFalse` with its output dropped
would be one at the relation that its claim is the bit false, which `checker_not_sound_false`
refutes. -/
theorem checker_false_not_dropped :
    ¬ ∀ claim path transcript output (_ : Unit),
      ((checkerExport.interaction I read answers []).hearing claim).advance path =
        some (.done transcript) →
      (checkerExport.interaction I read answers []).accepts claim transcript output → True →
        output = .bool false :=
  fun gives => absurd (gives (.bool true) [] (.tuple []) (.bool true) () rfl checker_accepts_true
    trivial) (by simp)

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
  parentExport checkerExport onClaimExport concreteSupported checkerSound (fun _ _ _ => ())
    checker_gives_output branchSound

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

/-- The export `checkerFalse` with its output dropped would be refuted by
`checker_not_sound_false`: so the rule's hypothesis there gives a contradiction. -/
theorem checker_false_dropped_refuted
    (gives : ∀ claim path transcript output (_ : Unit),
      ((checkerExport.interaction I read answers []).hearing claim).advance path =
        some (.done transcript) →
      (checkerExport.interaction I read answers []).accepts claim transcript output → True →
        output = .bool false) : False :=
  checker_not_sound_false (checkerFalse.changeOutput (fun _ _ _ _ => ()) gives)

/-! ## Completeness at the concrete children -/

/-- **The first child's record of completeness**: at the true claim the check of a bit hears
nothing and accepts, its output the claim. -/
noncomputable def checkerComplete :
    Complete (checkerExport.interaction I read answers []) (checkerExport.output answers [])
      (fun claim (_ : Unit) => claim = .bool true) (fun _ (_ : Unit) => True) 0 :=
  Complete.ofDone (fun _ => .tuple []) (fun _ => rfl) (fun _ _ => ()) fun claim _ claimed => by
    subst claimed
    exact ⟨checker_accepts_read, trivial⟩

/-- At every end that the check of a bit reaches at which it accepts the output read there,
that output is the bit true. -/
theorem checker_read_true : ∀ claim path transcript (_ : Unit),
    ((checkerExport.interaction I read answers []).hearing claim).advance path =
      some (.done transcript) →
    (checkerExport.interaction I read answers []).accepts claim transcript
      (checkerExport.output answers [] claim transcript) → True →
      checkerExport.output answers [] claim transcript = .bool true :=
  fun _ _ _ _ reached accepted _ => by
    obtain ⟨rfl, -⟩ := advance_done (show (Hearing.done (.tuple [])).advance _ = _ from reached)
    exact (checker_accepts_output accepted).2

/-- **The first child's record of completeness at its output**: the record at the output
relation that holds of every output, carried forward at the accepted ends to the relation that
the output is the bit true. Its prover says nothing, and it carries the empty witness. -/
noncomputable def checkerCompleteOut :
    Complete (checkerExport.interaction I read answers []) (checkerExport.output answers [])
      (fun claim (_ : Unit) => claim = .bool true) (fun output (_ : Unit) => output = .bool true)
      0 :=
  checkerComplete.changeOutput (fun _ _ _ => ()) checker_read_true

theorem checkerCompleteOut_speak_carry (claim : V) (path : Path V (CoinTypeOf vocabulary) (CoinOf I)) :
    checkerCompleteOut.speak claim () path = none ∧ checkerCompleteOut.carry claim () path = some () :=
  ⟨rfl, rfl⟩

/-- **Control**: no accepted end of the check of a bit has the output false, so a record of
completeness cannot be carried forward to that relation: the hypothesis fails at the true
claim. -/
theorem checker_read_not_false :
    ¬ ∀ claim path transcript (_ : Unit),
      ((checkerExport.interaction I read answers []).hearing claim).advance path =
        some (.done transcript) →
      (checkerExport.interaction I read answers []).accepts claim transcript
        (checkerExport.output answers [] claim transcript) → True →
        checkerExport.output answers [] claim transcript = .bool false := fun gives => by
  have wrong := gives (.bool true) [] (.tuple []) () rfl checker_accepts_read trivial
  rw [(checker_accepts_output checker_accepts_read).2] at wrong
  exact absurd wrong (by simp)

/-- The branch on a claim at the bit false hears nothing. -/
theorem branch_false_hearing :
    (onClaimExport.interaction I read answers []).hearing (.bool false) =
      .done (.tuple [.inject 0 (.tuple [])]) := by
  kernel_rfl

/-- The branch on a claim at the bit true draws a coin, its arm's transcript. -/
theorem branch_true_hearing :
    (onClaimExport.interaction I read answers []).hearing (.bool true) =
      .coin boolCoin fun coin => .done (.tuple [.inject 1 (.tuple [.bool coin])]) := by
  kernel_rfl

/-- **The second child's record of completeness**, with no error: at a bit, the branch hears
nothing at the bit false and draws one coin at the bit true, and its decision gives an output at
the end of each. The prover says nothing. -/
noncomputable def branchComplete :
    Complete (onClaimExport.interaction I read answers []) (onClaimExport.output answers [])
      (fun claim (_ : Unit) => ∃ bit, claim = .bool bit) (fun _ (_ : Unit) => True) 0 where
  speak _ _ _ := none
  carry _ _ _ := some ()
  fails claim _ related := by
    obtain ⟨bit, rfl⟩ := related
    refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun ended inside failed => failed ?_)
    cases bit with
    | false =>
      rw [branch_false_hearing] at inside
      simp only [Hearing.honest, support_pure, Set.mem_singleton_iff] at inside
      subst inside
      exact ⟨show answeredBy I answers (linkedDecision I onClaimExport.description [] (.bool false)
        (.tuple [.inject 0 (.tuple [])])) = some (onClaimExport.output answers [] (.bool false)
          (.tuple [.inject 0 (.tuple [])])) by kernel_rfl, (), rfl, trivial⟩
    | true =>
      rw [branch_true_hearing] at inside
      simp only [Hearing.honest, support_bind, support_map, support_pure, Set.mem_iUnion,
        Set.mem_image, Set.mem_singleton_iff] at inside
      obtain ⟨coin, -, _, rfl, rfl⟩ := inside
      refine ⟨?_, (), rfl, trivial⟩
      show answeredBy I answers (linkedDecision I onClaimExport.description [] (.bool true)
        (.tuple [.inject 1 (.tuple [.bool coin])])) = some (onClaimExport.output answers []
          (.bool true) (.tuple [.inject 1 (.tuple [.bool coin])]))
      cases coin <;> kernel_rfl

/-- **The parent's record of completeness at the concrete children**: at the true claim and
the bit true, which the check of a bit passes and the branch branches on, the parent's honest
run passes with no error. -/
noncomputable def concreteComplete :
    Complete (concrete.interaction I read answers []) (concrete.output answers [])
      (claimComplete (fun claim (_ : Unit) => claim = .bool true)
        (fun claim (_ : Unit) => ∃ bit, claim = .bool bit)) (fun _ (_ : Unit) => True) 0 :=
  (parentComplete checkerExport onClaimExport concreteSupported checkerCompleteOut
    branchComplete).mono (le_of_eq (add_zero 0))

/-- The parent's prover says the bit of its witness first, at either claim. -/
example : concreteComplete.speak (.bool true) (true, (), ()) [] = some (.bool true) := rfl
example : concreteComplete.speak (.bool false) (true, (), ()) [] = some (.bool true) := rfl

/-- **Control**: at the false claim, outside the relation, the honest run fails. Its prover says
the bit true, the first child hears nothing and the second draws one coin, so the run ends at a
coin path (`coinPath_run`); there the parent's own check of its claim fails at either coin
(`coinPath_rejects`), so the run does not pass. -/
theorem concrete_honest_false_fails (coin : Bool) :
    ¬ (concrete.interaction I read answers []).passes (concrete.output answers [])
      (fun _ (_ : Unit) => True) (concreteComplete.carry (.bool false) (true, (), ())) (.bool false)
      (some (coinPath coin, coinTranscript coin)) :=
  fun ⟨accepted, _⟩ => coinPath_rejects coin _ accepted

end

end DemonstrandumTests.Source.TwoCallsRecords
