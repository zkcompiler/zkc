module

public import Demonstrandum.Source.LoopCalls
public import DemonstrandumTests.Source.Blocks
public import DemonstrandumTests.Support.Sources
import DemonstrandumTests.Support.KernelRfl
import Demonstrandum.Semantics.Types.Size

/-!
# A loop of calls, from the laws

The parent checks its claim, then calls a child in each round of a loop: the value carried is
the claim at the start, each round calls the child at it and carries the child's output, and
after the loop a told check reads the last value carried. The parent is written at the witness
of its prover, which it passes to the child's prover in each round, and at the child's
signature. Over any child whose hearing does not turn on its claim, the parent's interaction
agrees with the sequence of its blocks (the laws of a description and of two blocks in turn),
and that agrees with the sequence in which the loop is the rounds of the child carried in each
round's frame (the law of a loop of calls, `Block.loop_agreeAt_callRounds`). At an end
at which the check of the claim accepts nothing, the hearing of the loop is in step with the
rounds whatever the frame holds (`Block.loop_inStep_roundsOf`).

Two concrete children. The check of a bit hears nothing. The check that hears a bit checks its
claim, hears the bit that its prover says and outputs it, so a round's end is reached only past
a heard value, and a bit false that a round outputs makes the next round reject: at two rounds
the parent accepts the bits true and true and rejects the bits false and true
(`says_true_true_accepts`, `says_false_true_rejects`). At both the parent is supported, the
child's hearing does not turn on its claim, and the parent agrees with the rounds, at two rounds
and at none.

A branch on its claim with a Boolean output reads its claim when hearing: its hearing at a claim
is not the one at none, and the parent that calls it at the value carried, at the branch's own
signature, is not supported, though the branch alone is (`branchOut_not_supported`).
-/
namespace DemonstrandumTests.Source.LoopCalls

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources OracleSpec
  OracleComp
open DemonstrandumTests.Source.Blocks (I V answers read checkBit holdsCode checker checkerExport
  branchExport check_unheard branch_not_unheard)

@[expose] public section

/-! ## The description -/

/-- A prover whose witness is of a type, which says values. -/
def proverOf (witness : Ty) : Role := ⟨false, witness, unit, ⟨[], []⟩, [Core.send.key], []⟩

/-- The parent, at the witness of its prover and the signature of its child: the claim checked;
a loop of a number of rounds, the value carried the claim at the start, each round a call of the
child at it with the prover's witness, its output carried; a told check of the last value
carried. -/
def loopCallsAt (witness : Ty) (protocol : DescriptionSignature) : Description :=
  described [proverOf witness, verifier] .bool
    (.tuple [.sequence (.tuple [protocol.transcript]) (.parameter 0)])
    [.tell 0 [] [2], .loop (.parameter 0) [⟨.everyone, .bool, 2⟩] []
        (.mk [.invoke 0 [] [0, 1] 0 [2, 1] .bool [unit, unit] protocol.transcript] [2]),
      .tell 0 [] [1], .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1)
    (slots := [holds.signature]) (protocols := [protocol])

/-- The parent linked with its check and a child. -/
def parent (witness : Ty) (protocol : DescriptionSignature) (child : ResolvedDescription) :
    ResolvedDescription :=
  .mk (loopCallsAt witness protocol) 0 [] [] [(holdsCode, [])] [] [(child, [])]

/-- The check of the claim. -/
def claimCheck : Block := ⟨[], [.check 0 [] [0]]⟩
/-- A round's body: the call of the child at the value carried. -/
abbrev body (transcript : Ty) : Block :=
  Block.callBody 0 [] [0, 1] transcript 0 [] [0, 1] [] [false, false] .bool transcript []
/-- The loop of calls. -/
abbrev loopBlock (transcript : Ty) : Block :=
  Block.loop (.parameter 0) [(.bool, 0)] [] (body transcript) [0]
/-- The check of the last value carried. -/
def lastCheck : Block := ⟨[], [.check 0 [] [1]]⟩
/-- The shared computation of the output. -/
def sharedBlock : Block := ⟨[], [.shared (.compute unit (.tuple []))]⟩

/-- The parent's blocks, one after the other. -/
abbrev parentBlock (transcript : Ty) : Block :=
  claimCheck.append ((loopBlock transcript).append (lastCheck.append sharedBlock))

/-! ## Over any child -/

section Child

variable (witness : Ty) (protocol : DescriptionSignature) (child : Exported vocabulary)
  (count : Nat)

/-- The parent's place, at the count of rounds. -/
abbrev place : Place I V := linkedPlace I read (parent witness protocol child.description) [count]

/-- The parent's bench, at the count of rounds. -/
abbrev bench : Bench I := linkedBench I (parent witness protocol child.description) [count]

/-- A block of the parent. -/
abbrev blockOf (block : Block) :=
  Block.interaction I (place witness protocol child count) (bench witness protocol child count)
    answers [] block

/-- The frame after a block of the parent. -/
abbrev afterOf (block : Block) := Block.after I (bench witness protocol child count) answers [] block

/-- The end of the parent. -/
abbrev leave := Block.leave (Message := V) I 0

/-- The parent, its hearer and its decision in hand. -/
def whole (supported : Supported vocabulary (parent witness protocol child.description)) :
    Exported vocabulary :=
  ⟨parent witness protocol child.description, supported⟩

/-- What follows the loop. -/
abbrev rest :=
  (blockOf witness protocol child count lastCheck).seq (afterOf witness protocol child count lastCheck)
    ((blockOf witness protocol child count sharedBlock).seq
      (afterOf witness protocol child count sharedBlock) leave)

/-- The parent's blocks in sequence, from the frame of its claim. -/
def blocks :=
  (Block.enter (Message := V) I).seq (fun claim _ => Frame.ofClaim claim)
    ((blockOf witness protocol child count claimCheck).seq
      (afterOf witness protocol child count claimCheck)
      ((blockOf witness protocol child count (loopBlock protocol.transcript)).seq
        (afterOf witness protocol child count (loopBlock protocol.transcript))
        (rest witness protocol child count)))

/-- The child carried in a round's frame, at the value carried. -/
abbrev childInFrame := Block.callInFrame (child.interaction I read answers [])

/-- The frame after the child: its output read off its decision. -/
abbrev childAfter := Block.callAfter (child.output answers [])

/-- The rounds of the child, each in its round's frame. -/
abbrev rounds := Block.callRounds (child.interaction I read answers []) (child.output answers [])
  count .bool

/-- The values carried into the loop. -/
def initial (frame : Frame I.carrier) : List V := (valuesAt frame.decision [0]).getD []

/-- The frame after the rounds of the child. -/
def roundsAfter (frame : Frame I.carrier) (heard : Rounds (V × Unit) count) : Frame I.carrier :=
  Block.afterRounds I count frame (Block.callEntries count heard)
    (Interaction.iterateOutput (fun round => Block.roundOutputOf I [] [0] round (childAfter child))
      count 0 (frame, initial frame) heard)

/-- The parent's sequence with the loop the rounds of the child. -/
def framed :=
  (Block.enter (Message := V) I).seq (fun claim _ => Frame.ofClaim claim)
    ((blockOf witness protocol child count claimCheck).seq
      (afterOf witness protocol child count claimCheck)
      ((rounds child count).seq (roundsAfter child count) (rest witness protocol child count)))

/-- What follows one interaction, replaced by one that agrees with it. -/
theorem seq_congr {Claim First Middle Later Other Output : Type}
    {before : Interaction V (CoinTypeOf vocabulary) (CoinOf I) Claim First Middle}
    {after : Interaction V (CoinTypeOf vocabulary) (CoinOf I) Middle Later Output}
    {afterOther : Interaction V (CoinTypeOf vocabulary) (CoinOf I) Middle Other Output}
    (output : Claim → First → Middle) (later : after.Agree afterOther) :
    (before.seq output after).Agree (before.seq output afterOther) :=
  Interaction.Agree.seq (.refl before) later fun _ _ _ _ left right => by
    rw [left] at right
    cases right
    rfl

/-- **The parent is the sequence of its blocks**, where its hearer and the view of no role are
its blocks' steps, as projection gives them at each concrete parent. -/
theorem whole_agree_blocks (supported : Supported vocabulary (parent witness protocol child.description))
    (hearer : (loopCallsAt witness protocol).hearer = .ok (parentBlock protocol.transcript).hears)
    (view : ((loopCallsAt witness protocol).view []).map View.body =
      .ok (.mk (parentBlock protocol.transcript).decides [0])) :
    ((whole witness protocol child supported).interaction I read answers [count]).Agree
      (blocks witness protocol child count) := by
  refine (Exported.interaction_agree read answers (whole witness protocol child supported) [count]
    (hears := (parentBlock protocol.transcript).hears)
    (decides := (parentBlock protocol.transcript).decides) (output := 0) (results := [])
    hearer view).trans (seq_congr _ ?_)
  have split := fun (head tail : Block) (aligned : Local.reads head.decides = head.hears.length) =>
    Block.append_seq_agree (place witness protocol child count) (bench witness protocol child count)
      answers [] head tail aligned leave fun _ _ _ => rfl
  exact (split claimCheck ((loopBlock protocol.transcript).append (lastCheck.append sharedBlock))
    rfl).trans (seq_congr _ ((split (loopBlock protocol.transcript) (lastCheck.append sharedBlock)
      rfl).trans (seq_congr _ (split lastCheck sharedBlock rfl))))

/-! ## The loop is the rounds of the child -/

/-- The child's hearing does not turn on its claim: its hearing at every claim is the one at
none. -/
def Unheard : Prop :=
  ∀ claim, linkedHearing I read child.description [] (some claim) =
    linkedHearing I read child.description [] none

/-- The parent counts its rounds at its natural. -/
theorem counted : sized [count] [] (.parameter 0) = .ok count := by
  simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]

/-- The hearing of a round's body is the child's in the round's frame, whatever the frames. -/
theorem body_inStep (unheard : Unheard child) (round : Nat)
    (start start' : Frame I.carrier × List V) (same : start.1.hearer = start'.1.hearer) :
    Hearing.InStep (fun entries entry => entries = [entry])
      ((Block.interaction I (place witness protocol child count) (bench witness protocol child count)
        answers (Block.roundIndices [] count round) (body protocol.transcript)).hearing
          (Frame.round [] round start))
      ((childInFrame child).hearing (Frame.round [] round start')) :=
  Block.callBody_inStep (place witness protocol child count) (bench witness protocol child count)
    answers [] (child := child.interaction I read answers []) (sizes := [])
    (linkedHearings_getElem? read [] _ 0 (child := child.description) (lead := []) rfl rfl)
    (fun _ => rfl) unheard round start start' same

/-- **The loop is the rounds of the child**, followed by what follows, at a frame whose decision
holds a value first: the law of a loop of calls. -/
theorem fromLoop_agreeAt (unheard : Unheard child) {frame : Frame I.carrier} {value : V}
    (claimed : frame.decision[0]? = some value) :
    ((blockOf witness protocol child count (loopBlock protocol.transcript)).seq
        (afterOf witness protocol child count (loopBlock protocol.transcript))
        (rest witness protocol child count)).AgreeAt
      frame ((rounds child count).seq (roundsAfter child count) (rest witness protocol child count)) :=
  Interaction.AgreeAt.seq
    (Block.loop_agreeAt_callRounds (place witness protocol child count)
      (bench witness protocol child count) answers [] (child := child.interaction I read answers [])
      (sizes := []) (sizesDecided := []) (counted count) (counted count)
      (linkedHearings_getElem? read [] _ 0 (child := child.description) (lead := []) rfl rfl)
      (fun _ => rfl) (linkedDecisions_getElem? [] _ 0 (child := child.description) (lead := []) rfl rfl)
      (fun _ => rfl) unheard (fun _ _ _ => Iff.rfl) (Exported.output_fixes read answers child [])
      claimed)
    (Block.after_fixes (place witness protocol child count) (bench witness protocol child count)
      answers [] (loopBlock protocol.transcript)).selects
    (Interaction.inFrame_fixes (fun _ _ _ accepted =>
      (Interaction.iterate_accepts _ _ count 0 _ _ _ accepted).symm) _ _).selects
    (fun _ _ _ _ _ => .refl _ _) fun _ _ _ _ _ _ => rfl

/-- **The parent's blocks are the sequence with the rounds of the child**, at every claim. -/
theorem blocks_agree_framed (unheard : Unheard child) :
    (blocks witness protocol child count).Agree (framed witness protocol child count) := by
  refine Interaction.agree_of_agreeAt fun claim => Interaction.AgreeAt.seq (.refl _ claim)
    Block.enter_fixes.selects Block.enter_fixes.selects (fun _ _ _ _ entered => ?_)
    fun _ _ _ _ _ refuses => absurd rfl (refuses (Frame.ofClaim claim))
  subst entered
  have fixes := Block.after_fixes (place witness protocol child count)
    (bench witness protocol child count) answers [] claimCheck
  refine Interaction.AgreeAt.seq (.refl _ _) fixes.selects fixes.selects
    (fun path heard result reached accepted => ?_)
    fun path heard heardOther reached reachedOther _ => ?_
  · obtain rfl : heard = [] := List.length_eq_zero_iff.mp
      (Block.entries_length (place witness protocol child count)
        (bench witness protocol child count) answers [] claimCheck _ reached)
    rw [show afterOf witness protocol child count claimCheck _ [] = result from
      fixes _ _ _ accepted, Block.check_accepts _ _ _ _ accepted]
    exact fromLoop_agreeAt witness protocol child count unheard (value := claim) rfl
  · rw [reached] at reachedOther
    cases reachedOther
    refine Interaction.seq_shape (Block.loop_inStep_roundsOf (place witness protocol child count)
      (bench witness protocol child count) answers [] (body := body protocol.transcript)
      (counted count) (body_inStep witness protocol child count unheard) _ _ rfl)
      fun _ _ _ _ _ => rfl

/-- **The parent is the sequence with the rounds of the child**, over any child whose hearing
does not turn on its claim. -/
theorem whole_agree_framed (supported : Supported vocabulary (parent witness protocol child.description))
    (hearer : (loopCallsAt witness protocol).hearer = .ok (parentBlock protocol.transcript).hears)
    (view : ((loopCallsAt witness protocol).view []).map View.body =
      .ok (.mk (parentBlock protocol.transcript).decides [0]))
    (unheard : Unheard child) :
    ((whole witness protocol child supported).interaction I read answers [count]).Agree
      (framed witness protocol child count) :=
  (whole_agree_blocks witness protocol child count supported hearer view).trans
    (blocks_agree_framed witness protocol child count unheard)

end Child

/-! ## At the check of a bit -/

theorem checkerHearer :
    (loopCallsAt unit checkBit.signature).hearer = .ok (parentBlock checkBit.signature.transcript).hears := by
  kernel_rfl

theorem checkerView : ((loopCallsAt unit checkBit.signature).view []).map View.body =
    .ok (.mk (parentBlock checkBit.signature.transcript).decides [0]) := by
  kernel_rfl

/-- The parent at the check of a bit is supported. -/
theorem checkerSupported : Supported vocabulary (parent unit checkBit.signature checker) := by
  decide +kernel

/-- The check of a bit does not read its claim when hearing. -/
theorem checker_unheard : Unheard checkerExport := check_unheard

/-- The parent at the check of a bit, at two rounds, is the sequence with the rounds of the check
in their frames. -/
example : ((whole unit checkBit.signature checkerExport checkerSupported).interaction I read answers
    [2]).Agree (framed unit checkBit.signature checkerExport 2) :=
  whole_agree_framed _ _ checkerExport 2 checkerSupported checkerHearer checkerView checker_unheard

/-- At no round: the loop is no round, and the parent is the sequence with no round of the
check. -/
example : ((whole unit checkBit.signature checkerExport checkerSupported).interaction I read answers
    [0]).Agree (framed unit checkBit.signature checkerExport 0) :=
  whole_agree_framed _ _ checkerExport 0 checkerSupported checkerHearer checkerView checker_unheard

/-! ## At the check that hears a bit -/

/-- The check that hears a bit: the decision is told that the claim holds, the prover says the
bit of its witness, and the bit is the output. -/
def checkSays : Description :=
  described [proverBit, verifier] .bool (.tuple [.bool])
    [.tell 0 [] [2], .send 0 .bool 1, .shared (.compute unit (.tuple []))] [1, 0, 0]
    (slots := [holds.signature]) (output := .bool)

/-- The check that hears a bit, linked with its told check. -/
def checkSaysLinked : ResolvedDescription := .mk checkSays 0 [] [] [(holdsCode, [])] [] []

/-- The check that hears a bit, as an export. -/
def checkSaysExport : Exported vocabulary := ⟨checkSaysLinked, by decide +kernel⟩

example : checkSays.hearer = .ok [.hear .bool] := by kernel_rfl

theorem saysHearer :
    (loopCallsAt .bool checkSays.signature).hearer =
      .ok (parentBlock checkSays.signature.transcript).hears := by
  kernel_rfl

theorem saysView : ((loopCallsAt .bool checkSays.signature).view []).map View.body =
    .ok (.mk (parentBlock checkSays.signature.transcript).decides [0]) := by
  kernel_rfl

/-- The parent at the check that hears a bit is supported. -/
theorem saysSupported : Supported vocabulary (parent .bool checkSays.signature checkSaysLinked) := by
  decide +kernel

/-- The check that hears a bit hears it at every claim as at none: its hearer puts the bit
heard in front of the claim and keeps the bit alone. -/
theorem says_unheard : Unheard checkSaysExport := fun claim => by
  have hearer : checkSays.hearer = .ok [.hear .bool] := by kernel_rfl
  simp only [checkSaysExport, checkSaysLinked, linkedHearing, hearer, Hears.hearing,
    Hears.hearings, Hears.hearingOne, Hearing.map_eq_bind, Hearing.bind_assoc]
  rfl

/-- The parent at the check that hears a bit. -/
abbrev saysParent : Exported vocabulary := whole .bool checkSays.signature checkSaysExport saysSupported

/-- The transcript of the parent at two rounds of the check that hears a bit: the two bits. -/
def saysTranscript (first second : Bool) : V :=
  .tuple [.sequence #[.tuple [.tuple [.bool first]], .tuple [.tuple [.bool second]]]]

/-- At two rounds and the claim true, the parent accepts the bits true and true. -/
theorem says_true_true_accepts :
    answeredBy I answers (linkedDecision I saysParent.description [2] (.bool true)
      (saysTranscript true true)) = some (.tuple []) := by
  kernel_rfl

/-- At two rounds and the claim true, a first round that outputs the bit false makes the second
round reject: the parent rejects the bits false and true. -/
theorem says_false_true_rejects :
    answeredBy I answers (linkedDecision I saysParent.description [2] (.bool true)
      (saysTranscript false true)) = none := by
  kernel_rfl

/-- The parent at the check that hears a bit, at two rounds, is the sequence with the rounds of
the check in their frames: each round's end is reached past a heard bit. -/
example : (saysParent.interaction I read answers [2]).Agree
    (framed .bool checkSays.signature checkSaysExport 2) :=
  whole_agree_framed _ _ checkSaysExport 2 saysSupported saysHearer saysView says_unheard

/-- At no round. -/
example : (saysParent.interaction I read answers [0]).Agree
    (framed .bool checkSays.signature checkSaysExport 0) :=
  whole_agree_framed _ _ checkSaysExport 0 saysSupported saysHearer saysView says_unheard

/-! ## A child that reads its claim when hearing -/

/-- A branch on the claim with the claim as its output: a true claim draws a coin. -/
def onClaimOut : Description :=
  described [prover, verifier] .bool (.tuple [.variant [.tuple [], .tuple [.bool]]])
    [.branch .everyone .boolean 2 [] [.mk [] [], .mk [.coin 1 .bool] []],
      .shared (.compute unit (.tuple []))] [3, 0, 0] (output := .bool)

/-- The branch alone is supported. -/
example : Supported vocabulary (alone onClaimOut) := by decide +kernel

/-- **Control**: the branch reads its claim when hearing, and the parent that calls it at the
value carried, which the hearer does not hold, at the branch's own signature, is not supported.
-/
theorem branchOut_not_supported :
    ¬ Supported vocabulary (parent unit onClaimOut.signature (alone onClaimOut)) := by
  decide +kernel

theorem branch_not_unheard_here : ¬ Unheard branchExport := fun unheard =>
  branch_not_unheard unheard

end

end DemonstrandumTests.Source.LoopCalls
