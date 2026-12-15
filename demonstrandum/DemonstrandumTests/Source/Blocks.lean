module

public import Demonstrandum.Source.Blocks
public import DemonstrandumTests.Support.Sources
import DemonstrandumTests.Support.KernelRfl

/-!
Blocks as interactions between frames, on descriptions written by hand.

A check of a heard bit is a description whose hearer hears nothing and whose decision is told
that its claim holds; a caller, a supported description, hears a bit and calls it. Two blocks in turn agree with their
sequence where the first part's decision reads its own entries; where it reads one that only
the second part hears, the whole accepts and the sequence does not. A block of a call agrees
with the check carried in the frame where the hearer and the decision hold the same claim; where
they hold two, the hearing is still in step but the two do not agree. A call of no claim that the
hearer holds agrees with the check carried in the frame at the decision's claim, since the check's
hearing does not turn on its claim; the branch on a claim, whose hearing does, does not agree. The interaction of the
check is the block of its body from the frame of its claim, with its output read off the
decision's values at its position; read at another position, the two do not agree.
-/

namespace DemonstrandumTests.Source.Blocks

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources

@[expose] public section

abbrev I := interpretation
abbrev V := Val interpretation.carrier

/-- What a decision asks is answered by nothing: the vocabulary has no oracle message. -/
def answers : QueryImpl (Asks I) Id := ⟨fun _ => ()⟩

/-- Messages are universal values, read at the type of the node. -/
def read : Reader I V := decode I.carrier

/-- A Boolean coin type. -/
def boolCoin : CoinTypeOf vocabulary := ⟨.bool, rfl⟩

/-! ## The descriptions -/

/-- A check of a claim: the decision is told that the claim holds, and the claim is the
output. -/
def checkBit : Description :=
  described [prover, verifier] .bool unit [.tell 0 [] [2]] [2, 1, 0]
    (slots := [holds.signature]) (output := .bool)

/-- The told check, in hand. -/
def holdsCode : Resolved := .mk holds 0 [] [] [] []

/-- The check linked with its told check. -/
def checker : ResolvedDescription := .mk checkBit 0 [] [] [(holdsCode, [])] [] []

/-- The check as an export. -/
def checkerExport : Exported vocabulary := ⟨checker, by decide +kernel⟩

/-- A caller: the prover says a bit, all compute the empty tuple, the check is called at the bit,
and all compute the empty tuple, the caller's output. -/
def callsCheck : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, unit])
    [.send 0 .bool 1, .shared (.compute unit (.tuple [])),
      .invoke 0 [] [0, 1] 1 [0, 0] .bool [unit, unit] unit, .shared (.compute unit (.tuple []))]
    [0, 0, 0] (slots := [holds.signature]) (protocols := [checkBit.signature])

/-- The caller linked with its told check and the check. -/
def caller : ResolvedDescription :=
  .mk callsCheck 0 [] [] [(holdsCode, [])] [] [(checker, [])]

example : checkBit.hearer = .ok [] := by kernel_rfl
example : (checkBit.view []).map View.body = .ok (.mk [.check 0 [] [0]] [0]) := by kernel_rfl

/-- The caller's hearer: the bit, then the call of the check at the bit. -/
theorem callsCheck_hearer : callsCheck.hearer = .ok [.hear .bool, .call 0 [] [0, 1] (some 0) unit] := by
  kernel_rfl

/-- The caller's decision: the bit, the empty tuple, the call of the check at the bit, which the
decision holds second, and the empty tuple. -/
theorem callsCheck_view : (callsCheck.view []).map View.body = .ok (.mk [.hear .bool,
    .shared (.compute unit (.tuple [])), .invoke 0 [] [0, 1] 1 [] [false, false] .bool unit [],
    .shared (.compute unit (.tuple []))] [0]) := by
  kernel_rfl

example : Supported vocabulary caller := by decide +kernel

/-- The caller's place. -/
abbrev place : Place I V := linkedPlace I read caller []

/-- The caller's bench. -/
abbrev bench : Bench I := linkedBench I caller []

/-- A block of the caller. -/
abbrev blockOf (block : Block) := Block.interaction I place bench answers [] block

/-- The frame after a block of the caller. -/
abbrev afterOf (block : Block) := Block.after I bench answers [] block

/-- The frame of nothing held. -/
abbrev empty : Frame I.carrier := ⟨[], []⟩

/-! ## Two blocks in turn -/

/-- A bit heard by both. -/
def hearBool : Block := ⟨[.hear .bool], [.hear .bool]⟩

/-- The decision is told that the latest value holds. -/
def checkLatest : Block := ⟨[], [.check 0 [] [0]]⟩

-- `Block.append_agree`: a heard bit and then a check of it, the first part reading its own entry.
example : (blockOf (hearBool.append checkLatest)).Agree
    ((blockOf hearBool).seq (afterOf hearBool) (blockOf checkLatest)) :=
  Block.append_agree place bench answers [] hearBool checkLatest rfl

/-- A decision that reads an entry that its hearer does not hear. -/
def readsAhead : Block := ⟨[], [.hear .bool]⟩

/-- A hearer whose entry the decision before it reads. -/
def hearsOnly : Block := ⟨[.hear .bool], []⟩

-- In the whole, the decision reads the entry that the second part's hearer hears, and accepts.
theorem readsAhead_whole_accepts :
    (blockOf (readsAhead.append hearsOnly)).accepts empty [.bool true]
      ⟨[.bool true], [.bool true]⟩ :=
  ⟨rfl, by kernel_rfl⟩

/-- **Control of `Block.append_agree`**: where the first part's decision reads more entries than
its hearer hears, the whole and the sequence do not agree. The whole hears a bit and its decision
reads it; in the sequence the first part's decision reads an entry of its own empty transcript,
and accepts nothing. -/
theorem Block.append_not_agree : ¬ (blockOf (readsAhead.append hearsOnly)).Agree
    ((blockOf readsAhead).seq (afterOf readsAhead) (blockOf hearsOnly)) := by
  intro agree
  obtain ⟨later, reached, carries⟩ := (agree.1 empty).swap.endAt [.heard (.bool true)]
    (later := [.bool true]) (by kernel_rfl)
  have ends : (((blockOf readsAhead).seq (afterOf readsAhead) (blockOf hearsOnly)).hearing
      empty).advance [.heard (.bool true)] = some (.done ([], [.bool true])) := by kernel_rfl
  rw [ends, Option.some.injEq, Hearing.done.injEq] at reached
  subst reached
  have accepted := (carries _ readsAhead_whole_accepts).1.2
  have refused : (answeredBy I answers (Local.decidesAll bench readsAhead.decides [] (.tuple [])
      0 [])).map Prod.snd = none := by kernel_rfl
  exact absurd (refused.symm.trans accepted) (Option.some_ne_none _).symm

-- `Block.append_seq_agree`: followed by leaving, whose hearing reads nothing.
example : ((blockOf (hearBool.append checkLatest)).seq (afterOf (hearBool.append checkLatest))
      (Block.leave I 0)).Agree
    ((blockOf hearBool).seq (afterOf hearBool)
      ((blockOf checkLatest).seq (afterOf checkLatest) (Block.leave I 0))) :=
  Block.append_seq_agree place bench answers [] hearBool checkLatest rfl (Block.leave I 0)
    fun _ _ _ => rfl

/-- An interaction whose hearing reads what the decision holds: a coin where it holds a value. -/
def readsDecision : Interaction V (CoinTypeOf vocabulary) (CoinOf I) (Frame I.carrier) Unit Unit
    where
  hearing frame := match frame.decision with
    | [] => .done ()
    | _ :: _ => .coin boolCoin fun _ => .done ()
  accepts _ _ _ := True

/-- The whole, a heard bit and its check, followed by what reads the decision's values. -/
abbrev checkedThenReads :=
  (blockOf (hearBool.append checkLatest)).seq (afterOf (hearBool.append checkLatest)) readsDecision

/-- The two blocks in turn, followed by what reads the decision's values. -/
abbrev splitThenReads :=
  (blockOf hearBool).seq (afterOf hearBool)
    ((blockOf checkLatest).seq (afterOf checkLatest) readsDecision)

/-- **Control of `Block.append_seq_agree`**: what follows must read only the hearer's values.
At the bit zero the check fails: the whole keeps the decision's values before it, none, and the
first part has put the bit in front of them, so what reads them draws in the one and not in the
other. -/
theorem append_seq_needs_hearer : ¬ checkedThenReads.Agree splitThenReads := by
  intro agree
  have advanced := congrArg (fun hearing =>
    (hearing.advance [.heard (.bool false)]).map Hearing.atCoin) (agree.1 empty).shape_eq
  have whole : ((checkedThenReads.hearing empty).shape.advance [.heard (.bool false)]).map
      Hearing.atCoin = some false := by kernel_rfl
  have split : ((splitThenReads.hearing empty).shape.advance [.heard (.bool false)]).map
      Hearing.atCoin = some true := by kernel_rfl
  simp only [whole, split] at advanced
  exact Bool.noConfusion (Option.some.inj advanced)

-- `Block.entries_length`: the block of a heard bit ends with one entry.
example : ([.bool true] : List V).length = hearBool.hears.length :=
  Block.entries_length place bench answers [] hearBool empty (path := [.heard (.bool true)])
    (by kernel_rfl)

/-- Control of `Block.entries_length`: acceptance alone does not fix the number of entries; the
block of a heard bit accepts two entries, at which no path ends. -/
theorem hearBool_accepts_two : (blockOf hearBool).accepts empty [.bool true, .bool false]
    ⟨[.bool false, .bool true], [.bool true]⟩ :=
  ⟨rfl, by kernel_rfl⟩

/-! ## A call -/

/-- The caller's call of the check, at the bit that the hearer holds first and that the decision
holds second. -/
def callBlock : Block :=
  ⟨[.call 0 [] [0, 1] (some 0) unit], [.invoke 0 [] [0, 1] 1 [] [false, false] .bool unit []]⟩

-- The call is the caller's: the second step of its hearer and the third of its decision.
example : callsCheck.hearer.map (·.drop 1) = .ok callBlock.hears := by kernel_rfl
example : (callsCheck.view []).map (fun view => (view.body.steps.drop 2).take 1) =
    .ok callBlock.decides := by
  kernel_rfl

/-- A frame at which the hearer and the decision hold the bit one at the call's positions. -/
abbrev coherent : Frame I.carrier := ⟨[.bool true], [.tuple [], .bool true]⟩

/-- A frame at which the hearer holds the bit one and the decision the bit zero. -/
abbrev incoherent : Frame I.carrier := ⟨[.bool true], [.tuple [], .bool false]⟩

/-- The check carried in the frame, at the bit that the hearer holds. -/
abbrev checkInFrame :=
  (checkerExport.interaction I read answers ([] ++ [])).inFrame (Frame.heldAt 0) Frame.afterCall

-- `Block.call_agreeAt_linked`: at the coherent frame the call is the check in the frame.
example : (blockOf callBlock).AgreeAt coherent checkInFrame :=
  Block.call_agreeAt_linked read answers [] [] (child := checkerExport) rfl rfl rfl coherent rfl rfl

-- `Block.call_agreeAt_held`, at the place and the bench of the caller.
example : (blockOf callBlock).AgreeAt coherent
    ((checkerExport.interaction I read answers []).inFrame (Frame.heldAt 0) Frame.afterCall) :=
  Block.call_agreeAt_held place bench answers [] (checkerExport.interaction I read answers [])
    (linkedHearings_getElem? read [] [(checker, [])] 0 rfl rfl) rfl
    (linkedDecisions_getElem? [] [(checker, [])] 0 rfl rfl) rfl (fun _ => rfl)
    (fun _ _ _ => Iff.rfl) coherent rfl rfl

-- `Block.call_inStep_linked`: the hearing of the call is in step with the check in the frame
-- even where the decision holds another claim.
example : Hearing.InStep (fun entries entry => entries = [entry])
    ((blockOf callBlock).hearing incoherent) (checkInFrame.hearing incoherent) :=
  Block.call_inStep_linked read answers [] []
    [.invoke 0 [] [0, 1] 1 [] [false, false] .bool unit []] (child := checkerExport) rfl rfl rfl
    incoherent rfl

/-- **Control of `Block.call_agreeAt`**: where the hearer and the decision hold two claims, the
call and the check in the frame do not agree. The check in the frame runs at the bit one that the
hearer holds and accepts; the decision of the call runs the check at the bit zero, which fails. -/
theorem Block.call_not_agreeAt : ¬ (blockOf callBlock).AgreeAt incoherent checkInFrame := by
  intro agree
  obtain ⟨transcript, reached, carries⟩ := agree.2.endAt [] (later := [.tuple []])
    (by kernel_rfl)
  have ends : (checkInFrame.hearing incoherent).advance [] = some (.done (.tuple [])) := by
    kernel_rfl
  rw [ends, Option.some.injEq, Hearing.done.injEq] at reached
  subst reached
  have accepted := (carries (incoherent.afterCall (.tuple []) (.bool true))
    ⟨.bool true, (by
      show answeredBy I answers (linkedDecision I checker [] (.bool true) (.tuple [])) =
        some (.bool true)
      kernel_rfl), rfl⟩).2
  have refused : (answeredBy I answers (Local.decidesAll bench callBlock.decides []
      (.tuple [.tuple []]) 0 incoherent.decision)).map Prod.snd = none := by kernel_rfl
  exact absurd (refused.symm.trans accepted) (Option.some_ne_none _).symm

/-! ## A call of no claim that the hearer holds -/

/-- A call of the check at the claim that the decision holds first and the hearer does not hold:
the hearer's step is given no claim. -/
def unheardCall : Block :=
  ⟨[.call 0 [] [0, 1] none unit], [.invoke 0 [] [0, 1] 0 [] [false, false] .bool unit []]⟩

/-- A frame at which the decision holds the bit one and the hearer nothing. -/
abbrev decidedOnly : Frame I.carrier := ⟨[], [.bool true]⟩

/-- The check carried in the frame, at the claim that the decision holds first. -/
abbrev checkAtDecided :=
  (checkerExport.interaction I read answers []).inFrame (Frame.decidedAt 0) Frame.afterCall

/-- The check's hearing does not turn on its claim: it is its hearing at no claim. -/
theorem check_unheard (claim : V) : (checkerExport.interaction I read answers []).hearing claim =
    linkedHearing I read checker [] none := by
  kernel_rfl

-- `Block.call_agreeAt_unheard`: the call of the check at no claim of the hearer agrees with the
-- check carried in the frame at the claim that the decision holds.
example : (blockOf unheardCall).AgreeAt decidedOnly checkAtDecided :=
  Block.call_agreeAt_unheard place bench answers [] (checkerExport.interaction I read answers [])
    (linkedHearings_getElem? read [] [(checker, [])] 0 rfl rfl) rfl
    (linkedDecisions_getElem? [] [(checker, [])] 0 rfl rfl) rfl check_unheard
    (fun _ _ _ => Iff.rfl) decidedOnly rfl

-- `Block.call_inStep_unheard`: its hearing is in step with the check's at every claim read.
example (claimOf : Frame I.carrier → V) (frame : Frame I.carrier) :
    Hearing.InStep (fun entries entry => entries = [entry]) ((blockOf unheardCall).hearing frame)
      (((checkerExport.interaction I read answers []).inFrame claimOf Frame.afterCall).hearing
        frame) :=
  Block.call_inStep_unheard place bench answers [] unheardCall.decides
    (checkerExport.interaction I read answers [])
    (linkedHearings_getElem? read [] [(checker, [])] 0 rfl rfl) rfl check_unheard claimOf frame

/-- The branch on a claim, a coin where it is true, as an export. -/
def branchExport : Exported vocabulary := ⟨alone onClaim, by decide +kernel⟩

/-- The place of a caller whose one child is the branch, at no natural and no family. -/
abbrev branchPlace : Place I V := ⟨read, [], [], linkedHearings I read [] [(alone onClaim, [])]⟩

/-- The bench of a caller whose one child is the branch, with no slot and no package. -/
abbrev branchBench : Bench I := ⟨[], ⟨[], [], []⟩, linkedDecisions I [] [(alone onClaim, [])]⟩

/-- A call of the branch at the claim that the decision holds first, of no claim of the
hearer. -/
def unheardBranch : Block :=
  ⟨[.call 0 [] [0, 1] none onClaim.signature.transcript],
    [.invoke 0 [] [0, 1] 0 [] [false, false] unit onClaim.signature.transcript []]⟩

/-- **Control of `unheard`**: the branch's hearing turns on its claim. At the claim one it draws
a coin; at no claim it does not. -/
theorem branch_not_unheard : ¬ ∀ claim : V, (branchExport.interaction I read answers []).hearing
    claim = linkedHearing I read (alone onClaim) [] none := by
  intro unheard
  have drawn := congrArg Hearing.atCoin (unheard (.bool true))
  have atTrue : ((branchExport.interaction I read answers []).hearing (.bool true)).atCoin =
      true := by
    kernel_rfl
  have atNone : (linkedHearing I read (alone onClaim) [] none).atCoin = false := by kernel_rfl
  rw [atTrue, atNone] at drawn
  exact Bool.noConfusion drawn

/-- **Control of `Block.call_agreeAt_unheard`**: for the branch, whose hearing turns on its claim,
the call at no claim of the hearer does not agree with the branch carried in the frame at the
claim that the decision holds. The call hears the branch at no claim and draws nothing first; the
branch in the frame runs at the bit one and draws a coin first. -/
theorem branch_call_not_agreeAt : ¬ (Block.interaction I branchPlace branchBench answers []
    unheardBranch).AgreeAt decidedOnly
      ((branchExport.interaction I read answers []).inFrame (Frame.decidedAt 0) Frame.afterCall) := by
  intro agree
  have first := congrArg Hearing.atCoin agree.1.shape_eq
  have call : ((Block.interaction I branchPlace branchBench answers [] unheardBranch).hearing
      decidedOnly).shape.atCoin = false := by
    kernel_rfl
  have child : (((branchExport.interaction I read answers []).inFrame (Frame.decidedAt 0)
      Frame.afterCall).hearing decidedOnly).shape.atCoin = true := by
    kernel_rfl
  rw [call, child] at first
  exact Bool.noConfusion first

/-! ## A description -/

/-- The check's body. -/
def checkBody : Block := ⟨[], [.check 0 [] [0]]⟩

-- `Exported.interaction_agree`: the check is the block of its body from the frame of its claim,
-- its output read off the decision's values at position zero.
example : (checkerExport.interaction I read answers []).Agree
    (Block.body I read answers checker [] checkBody 0) :=
  Exported.interaction_agree read answers checkerExport [] (hears := []) (decides := checkBody.decides)
    (output := 0) (results := []) (by kernel_rfl) (by kernel_rfl)

/-- **Control of `Exported.interaction_agree`**: the output read at another position. At the claim
one the check accepts its claim; the decision's values at the end hold the claim alone, so at
position one the body accepts nothing. -/
theorem body_at_other_position : ¬ (checkerExport.interaction I read answers []).Agree
    (Block.body I read answers checker [] checkBody 1) := by
  intro agree
  obtain ⟨later, reached, carries⟩ := (agree.1 (.bool true)).swap.endAt []
    (later := .tuple []) (by kernel_rfl)
  have ends : ((Block.body I read answers checker [] checkBody 1).hearing (.bool true)).advance [] =
      some (.done ((), ([], ()))) := by kernel_rfl
  rw [ends, Option.some.injEq, Hearing.done.injEq] at reached
  subst reached
  have accepted := (carries (.bool true) (by
    show answeredBy I answers (linkedDecision I checker [] (.bool true) (.tuple [])) =
      some (.bool true)
    kernel_rfl)).2.2
  have nothing : (Block.after I (linkedBench I checker []) answers [] checkBody
      (Frame.ofClaim (.bool true)) []).decision[1]? = none := by kernel_rfl
  exact absurd (nothing.symm.trans accepted) (Option.some_ne_none _).symm

/-! ## Entering and leaving -/

-- `Block.enter_fixes`, `Block.leave_fixes`.
example : (Block.enter (Message := V) I).Fixes fun claim _ => Frame.ofClaim claim :=
  Block.enter_fixes
example : (Block.leave (Message := V) I 0).Fixes fun frame _ => Frame.decidedAt 0 frame :=
  Block.leave_fixes 0

/-- Control of `Block.enter_fixes`: the frame of another claim is not fixed. -/
theorem enter_other_not_fixes :
    ¬ (Block.enter (Message := V) I).Fixes fun _ _ => Frame.ofClaim (.tuple []) := by
  intro fixes
  have same := fixes (.bool true) () (Frame.ofClaim (.bool true)) rfl
  simp [Frame.ofClaim] at same

/-- Control of `Block.leave_fixes`: a value that the decision does not hold there is not fixed. -/
theorem leave_other_not_fixes :
    ¬ (Block.leave (Message := V) I 0).Fixes fun _ _ => .tuple [] := by
  intro fixes
  have same := fixes ⟨[], [.bool true]⟩ () (.bool true) rfl
  simp at same

end

end DemonstrandumTests.Source.Blocks
