module

public import Demonstrandum.Source.Blocks
public import DemonstrandumTests.Source.Blocks
public import DemonstrandumTests.Support.Sources
import DemonstrandumTests.Support.KernelRfl
meta import QuodTests.Support.ProtocolStore
meta import Demonstrandum.Source.Compose
meta import DemonstrandumTests.Support.Sources
meta import DemonstrandumTests.Source.Blocks

/-!
# A description with two calls, from the records of its children

The parent hears a bit; a first child checks the bit and returns it; the parent checks its own
claim; a second child, called at the heard bit, draws a coin where its claim is true and nothing
where it is false. Over any two exports as children, the parent's interaction agrees with the
sequence of its blocks (the laws of a description and of two blocks in turn), and that agrees
with the sequence in which each call is the child carried in the frame (the law of a call), at
the frames that the blocks before reach: there the hearer and the decision hold the bit at the
call's two positions, and at an end at which a block accepts nothing the hearer's values alone
decide what follows. The records of the parent built on this are in
`DemonstrandumTests.Source.TwoCallsRecords`.

At the two concrete children (the check of a bit, and a branch on a claim), the parent at a false
claim hears the bit true, the second child draws a coin, and the decision rejects; on that path
the parent, and the block of its body, agree with the sequence node by node (`coinPath_in_step`,
`coinPath_body_in_step`), beside the evaluated runs of all three (`coinPath_run`,
`body_coinPath_run`, `framed_coinPath_run`). The data that the first part gives the second
child is the bit heard: the first child's transcript is empty, so nothing of it reaches the
second child's hearing.
The sequence with the second child at the first child's output as the decision holds it, which
the decision defaults where the first child accepts nothing, does not agree with the parent
(`framedAtOutput_not_agree`); with the second call at that output, the description is not
supported (`delayed_not_supported`). The children are selected through a store.
-/

namespace DemonstrandumTests.Source.TwoCalls

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources OracleSpec
  OracleComp
open DemonstrandumTests.Source.Blocks (I V answers read boolCoin checkBit holdsCode checker
  checkerExport branchExport)

@[expose] public section

/-! ## The descriptions -/

/-- The parent's steps before its second call: the prover says a bit, all compute the empty
tuple, the first child is called at the bit, and the decision is told that the claim holds. -/
def start : List Step := [
  .send 0 .bool 1,
  .shared (.compute unit (.tuple [])),
  .invoke 0 [] [0, 1] 1 [0, 0] .bool [unit, unit] unit,
  .tell 0 [] [8]]

/-- The parent, its second call at a position of the values: the heard bit at five, the first
child's output at two. -/
def parentAt (position : Nat) : Description :=
  described [proverBit, verifier] .bool (.tuple [.bool, unit, onClaim.signature.transcript])
    (start ++ [.invoke 1 [] [0, 1] position [1, 0] unit [unit, unit] onClaim.signature.transcript])
    [2, 1, 0] (slots := [holds.signature]) (protocols := [checkBit.signature, onClaim.signature])

/-- The parent linked with its check and two children. -/
def parent (position : Nat) (first second : ResolvedDescription) : ResolvedDescription :=
  .mk (parentAt position) 0 [] [] [(holdsCode, [])] [] [(first, []), (second, [])]

/-- The parent's hearer. -/
def parentHears : List Hears :=
  [.hear .bool, .call 0 [] [0, 1] (some 0) unit,
    .call 1 [] [0, 1] (some 1) onClaim.signature.transcript]

/-- The parent's decision. -/
def parentDecides : List Local :=
  [.hear .bool, .shared (.compute unit (.tuple [])),
    .invoke 0 [] [0, 1] 1 [] [false, false] .bool unit [],
    .check 0 [] [4],
    .invoke 1 [] [0, 1] 3 [] [false, false] unit onClaim.signature.transcript []]

theorem parentHearer : (parentAt 5).hearer = .ok parentHears := by kernel_rfl

theorem parentView : ((parentAt 5).view []).map View.body = .ok (.mk parentDecides [0]) := by
  kernel_rfl

/-! ## The blocks -/

def hearBlock : Block := ⟨[.hear .bool], [.hear .bool]⟩
def sharedBlock : Block := ⟨[], [.shared (.compute unit (.tuple []))]⟩
def firstCall : Block :=
  ⟨[.call 0 [] [0, 1] (some 0) unit], [.invoke 0 [] [0, 1] 1 [] [false, false] .bool unit []]⟩
def checkBlock : Block := ⟨[], [.check 0 [] [4]]⟩
def secondCall : Block :=
  ⟨[.call 1 [] [0, 1] (some 1) onClaim.signature.transcript],
    [.invoke 1 [] [0, 1] 3 [] [false, false] unit onClaim.signature.transcript []]⟩

variable (first second : Exported vocabulary)

/-- The parent's place. -/
abbrev place : Place I V := linkedPlace I read (parent 5 first.description second.description) []

/-- The parent's bench. -/
abbrev bench : Bench I := linkedBench I (parent 5 first.description second.description) []

/-- A block of the parent. -/
abbrev blockOf (block : Block) :=
  Block.interaction I (place first second) (bench first second) answers [] block

/-- The frame after a block of the parent. -/
abbrev afterOf (block : Block) := Block.after I (bench first second) answers [] block

/-- The end of the parent: its output read off the decision's values. -/
abbrev leave := Block.leave (Message := V) I 0

/-- The parent's blocks in sequence, from the frame of its claim. -/
def blocks :=
  (Block.enter (Message := V) I).seq (fun claim _ => Frame.ofClaim claim)
    ((blockOf first second hearBlock).seq (afterOf first second hearBlock)
      ((blockOf first second sharedBlock).seq (afterOf first second sharedBlock)
        ((blockOf first second firstCall).seq (afterOf first second firstCall)
          ((blockOf first second checkBlock).seq (afterOf first second checkBlock)
            ((blockOf first second secondCall).seq (afterOf first second secondCall) leave)))))

/-- The first child carried in the frame, at the bit that the hearer holds. -/
abbrev firstInFrame :=
  (first.interaction I read answers []).inFrame (Frame.heldAt 0) Frame.afterCall

/-- The frame after the first child: its output read off its decision. -/
def firstAfter (frame : Frame I.carrier) (transcript : V) : Frame I.carrier :=
  frame.afterCall transcript (first.output answers [] (Frame.heldAt 0 frame) transcript)

/-- The second child carried in the frame, at the bit that the hearer holds. -/
abbrev secondInFrame :=
  (second.interaction I read answers []).inFrame (Frame.heldAt 1) Frame.afterCall

/-- The frame after the second child. -/
def secondAfter (frame : Frame I.carrier) (transcript : V) : Frame I.carrier :=
  frame.afterCall transcript (second.output answers [] (Frame.heldAt 1 frame) transcript)

/-- The parent's sequence with each call the child carried in the frame. -/
def framed :=
  (Block.enter (Message := V) I).seq (fun claim _ => Frame.ofClaim claim)
    ((blockOf first second hearBlock).seq (afterOf first second hearBlock)
      ((blockOf first second sharedBlock).seq (afterOf first second sharedBlock)
        ((firstInFrame first).seq (firstAfter first)
          ((blockOf first second checkBlock).seq (afterOf first second checkBlock)
            ((secondInFrame second).seq (secondAfter second) leave)))))

/-! ## The parent is its blocks -/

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

/-- The parent, its claim's frame, its hearer and its decision in hand. -/
def whole (supported : Supported vocabulary (parent 5 first.description second.description)) :
    Exported vocabulary :=
  ⟨parent 5 first.description second.description, supported⟩

/-- **The parent is the sequence of its blocks.** -/
theorem whole_agree_blocks
    (supported : Supported vocabulary (parent 5 first.description second.description)) :
    ((whole first second supported).interaction I read answers []).Agree (blocks first second) := by
  refine (Exported.interaction_agree read answers (whole first second supported) []
    (hears := parentHears) (decides := parentDecides) (output := 0) (results := [])
    parentHearer parentView).trans (seq_congr _ ?_)
  have split := fun (head tail : Block) (aligned : Local.reads head.decides = head.hears.length) =>
    Block.append_seq_agree (place first second) (bench first second) answers [] head tail aligned
      leave fun _ _ _ => rfl
  exact (split hearBlock (sharedBlock.append (firstCall.append (checkBlock.append secondCall)))
    rfl).trans (seq_congr _ ((split sharedBlock (firstCall.append (checkBlock.append secondCall))
      rfl).trans (seq_congr _ ((split firstCall (checkBlock.append secondCall) rfl).trans
        (seq_congr _ (split checkBlock secondCall rfl))))))

/-! ## The parent is the sequence of its children in frames

Each call of the parent's blocks agrees with the child carried in the frame at the frames that
the blocks before reach, where the hearer and the decision hold the bit at the call's two
positions. At an end at which a block accepts nothing the frames after are two, but the
hearer's values in them are the same, and what follows hears only those. -/

/-- The decision of the bit heard puts the entry in front of the values. -/
theorem hear_decides (entry : V) (values : List V) :
    answeredBy I answers (Local.decidesAll (bench first second) hearBlock.decides [] (.tuple [entry]) 0
      values) = some (1, entry :: values) := by
  rfl

/-- The decision of the shared computation puts the empty tuple in front of the values. -/
theorem shared_decides (values : List V) :
    answeredBy I answers (Local.decidesAll (bench first second) sharedBlock.decides [] (.tuple []) 0
      values) = some (0, .tuple [] :: values) := by
  rfl

/-- Where the told check of the parent gives values, the value at four is true and the values are
unchanged. -/
theorem check_decides_some {values : List V} {result : Nat × List V}
    (decided : answeredBy I answers (Local.decidesAll (bench first second) checkBlock.decides []
      (.tuple []) 0 values) = some result) :
    values[4]? = some (.bool true) ∧ result = (0, values) := by
  rcases values with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨c, rest⟩⟩⟩⟩⟩
  iterate 5 exact absurd (decided.symm.trans rfl) (Option.some_ne_none result)
  have called : answeredBy I answers (callMeaning (bench first second).environment
      (bench first second).naturals [] (a0 :: a1 :: a2 :: a3 :: c :: rest) 0 [] [4]) = some c :=
    rfl
  simp only [checkBlock, Local.decidesAll, Local.decides, answeredBy_bind, called,
    Option.bind_some, answeredBy_map, answeredBy_pure] at decided
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
  unfold checked at decided
  split at decided <;> simp_all

/-- What a block of the parent hears at an end that a path reaches: one entry per step of its
hearer. -/
theorem entries_reached (block : Block) {frame : Frame I.carrier}
    {path : Path V (CoinTypeOf vocabulary) (CoinOf I)} {entries : List V}
    (reached : ((blockOf first second block).hearing frame).advance path = some (.done entries)) :
    entries.length = block.hears.length :=
  Block.entries_length (place first second) (bench first second) answers [] block frame reached

/-- The frame after the bit heard: the bit in front of both. -/
theorem after_hear (frame : Frame I.carrier) (entry : V) :
    afterOf first second hearBlock frame [entry] = ⟨entry :: frame.hearer, entry :: frame.decision⟩ :=
  rfl

/-- The frame after the shared computation: the empty tuple in front of the decision's values. -/
theorem after_shared (frame : Frame I.carrier) :
    afterOf first second sharedBlock frame [] = ⟨frame.hearer, .tuple [] :: frame.decision⟩ :=
  rfl

/-- The frame after the check, whether it passes or not, is the frame before. -/
theorem after_check (frame : Frame I.carrier) : afterOf first second checkBlock frame [] = frame := by
  rcases frame with ⟨hearer, decision⟩
  simp only [Block.after, List.reverse_nil, List.nil_append, Frame.mk.injEq, true_and]
  cases decided : answeredBy I answers (Local.decidesAll (bench first second) checkBlock.decides []
    (.tuple []) 0 decision) with
  | none => rfl
  | some result => rw [(check_decides_some first second decided).2]; rfl

/-- The parent's blocks from the second call on. -/
abbrev fromSecond := (blockOf first second secondCall).seq (afterOf first second secondCall) leave

/-- The second child in the frame, then the end. -/
abbrev fromSecondFramed := (secondInFrame second).seq (secondAfter second) leave

/-- The parent's blocks from the check on. -/
abbrev fromCheck :=
  (blockOf first second checkBlock).seq (afterOf first second checkBlock) (fromSecond first second)

/-- The check, then the second child in the frame. -/
abbrev fromCheckFramed :=
  (blockOf first second checkBlock).seq (afterOf first second checkBlock) (fromSecondFramed second)

/-- The parent's blocks from the first call on. -/
abbrev fromFirst :=
  (blockOf first second firstCall).seq (afterOf first second firstCall) (fromCheck first second)

/-- The first child in the frame, then the rest. -/
abbrev fromFirstFramed := (firstInFrame first).seq (firstAfter first) (fromCheckFramed first second)

/-- The parent's blocks from the shared computation on. -/
abbrev fromShared :=
  (blockOf first second sharedBlock).seq (afterOf first second sharedBlock) (fromFirst first second)

/-- The shared computation, then the children in frames. -/
abbrev fromSharedFramed :=
  (blockOf first second sharedBlock).seq (afterOf first second sharedBlock)
    (fromFirstFramed first second)

/-- The parent's blocks from the bit heard on. -/
abbrev fromHear :=
  (blockOf first second hearBlock).seq (afterOf first second hearBlock) (fromShared first second)

/-- The bit heard, then the rest with the children in frames. -/
abbrev fromHearFramed :=
  (blockOf first second hearBlock).seq (afterOf first second hearBlock)
    (fromSharedFramed first second)

/-! ### Of one shape at frames whose hearers hold the same values -/

theorem fromSecond_shape {frame other : Frame I.carrier} (same : frame.hearer = other.hearer)
    {value : V} (held : frame.hearer[1]? = some value) :
    ((fromSecond first second).hearing frame).shape =
      ((fromSecondFramed second).hearing other).shape := by
  refine Interaction.seq_shape (related := fun entries entry => entries = [entry]) ?_
    fun _ _ _ _ _ => rfl
  rw [Block.hearing_hearer (place first second) (bench first second) answers [] secondCall same]
  exact Block.call_inStep_linked read answers [] [] _ (protocol := 1) (lead := [])
    (callSizes := []) rfl rfl rfl other (same ▸ held)

theorem fromCheck_shape {frame other : Frame I.carrier} (same : frame.hearer = other.hearer)
    {value : V} (held : frame.hearer[1]? = some value) :
    ((fromCheck first second).hearing frame).shape =
      ((fromCheckFramed first second).hearing other).shape := by
  refine Interaction.seq_shape (related := Eq) ?_ fun path heard heardOther reached reachedOther => ?_
  · rw [Block.hearing_hearer (place first second) (bench first second) answers [] checkBlock same]
    exact Hearing.InStep.refl _
  · have empty : heard = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second checkBlock reached)
    have emptyOther : heardOther = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second checkBlock reachedOther)
    subst empty emptyOther
    rw [after_check, after_check]
    exact fromSecond_shape first second same held

theorem fromFirst_shape {frame other : Frame I.carrier} (same : frame.hearer = other.hearer)
    {value : V} (held : frame.hearer[0]? = some value) :
    ((fromFirst first second).hearing frame).shape =
      ((fromFirstFramed first second).hearing other).shape := by
  have step : Hearing.InStep (fun entries entry => entries = [entry])
      ((blockOf first second firstCall).hearing frame) ((firstInFrame first).hearing other) := by
    rw [Block.hearing_hearer (place first second) (bench first second) answers [] firstCall same]
    exact Block.call_inStep_linked read answers [] [] _ (protocol := 0) (lead := [])
      (callSizes := []) rfl rfl rfl other (same ▸ held)
  refine Interaction.seq_shape step fun path heard heardOther reached reachedOther => ?_
  obtain ⟨_, found, related⟩ := step.endAt path reachedOther
  rw [reached] at found
  cases found
  subst related
  exact fromCheck_shape first second (by simp [Block.after, Frame.afterCall, firstAfter, same])
    (by simpa [Block.after] using held)

theorem fromShared_shape {frame other : Frame I.carrier} (same : frame.hearer = other.hearer)
    {value : V} (held : frame.hearer[0]? = some value) :
    ((fromShared first second).hearing frame).shape =
      ((fromSharedFramed first second).hearing other).shape := by
  refine Interaction.seq_shape (related := Eq) ?_ fun path heard heardOther reached reachedOther => ?_
  · rw [Block.hearing_hearer (place first second) (bench first second) answers [] sharedBlock same]
    exact Hearing.InStep.refl _
  · have empty : heard = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second sharedBlock reached)
    have emptyOther : heardOther = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second sharedBlock reachedOther)
    subst empty emptyOther
    rw [after_shared, after_shared]
    exact fromFirst_shape first second same held

theorem fromHear_shape {frame other : Frame I.carrier} (same : frame.hearer = other.hearer) :
    ((fromHear first second).hearing frame).shape =
      ((fromHearFramed first second).hearing other).shape := by
  refine Interaction.seq_shape (related := Eq) ?_ fun path heard heardOther reached reachedOther => ?_
  · rw [Block.hearing_hearer (place first second) (bench first second) answers [] hearBlock same]
    exact Hearing.InStep.refl _
  · rw [← Block.hearing_hearer (place first second) (bench first second) answers [] hearBlock same,
      reached] at reachedOther
    cases reachedOther
    obtain ⟨entry, rfl⟩ : ∃ entry, heard = [entry] :=
      List.length_eq_one_iff.mp (entries_reached first second hearBlock reached)
    rw [after_hear, after_hear]
    exact fromShared_shape first second (by simp [same]) (value := entry) rfl

/-! ### Agreeing at the frames that the blocks before reach -/

theorem fromSecond_agreeAt {frame : Frame I.carrier} {value : V}
    (held : frame.hearer[1]? = some value) (claimed : frame.decision[3]? = some value) :
    (fromSecond first second).AgreeAt frame (fromSecondFramed second) :=
  Interaction.AgreeAt.seq
    (Block.call_agreeAt_linked read answers [] [] (protocol := 1) (lead := []) (callSizes := [])
      rfl rfl rfl frame held claimed)
    (Block.after_fixes (place first second) (bench first second) answers [] secondCall).selects
    (Interaction.inFrame_fixes (Exported.output_fixes read answers second []) _ _).selects
    (fun _ _ _ _ _ => .refl _ _) fun _ _ _ _ _ _ => rfl

theorem fromCheck_agreeAt {frame : Frame I.carrier} {value : V}
    (held : frame.hearer[1]? = some value) (claimed : frame.decision[3]? = some value) :
    (fromCheck first second).AgreeAt frame (fromCheckFramed first second) := by
  refine Interaction.AgreeAt.seq (.refl _ frame)
    (Block.after_fixes (place first second) (bench first second) answers [] checkBlock).selects
    (Block.after_fixes (place first second) (bench first second) answers [] checkBlock).selects
    (fun path heard _ reached _ => ?_) fun path heard heardOther reached reachedOther _ => ?_
  · have empty : heard = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second checkBlock reached)
    subst empty
    rw [after_check]
    exact fromSecond_agreeAt first second held claimed
  · rw [reached] at reachedOther
    cases reachedOther
    have empty : heard = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second checkBlock reached)
    subst empty
    rw [after_check]
    exact fromSecond_shape first second rfl held

theorem fromFirst_agreeAt {frame : Frame I.carrier} {value : V}
    (held : frame.hearer[0]? = some value) (claimed : frame.decision[1]? = some value) :
    (fromFirst first second).AgreeAt frame (fromFirstFramed first second) := by
  refine Interaction.AgreeAt.seq
    (Block.call_agreeAt_linked read answers [] [] (protocol := 0) (child := first) (lead := [])
      (callSizes := []) rfl rfl rfl frame held claimed)
    (Block.after_fixes (place first second) (bench first second) answers [] firstCall).selects
    (Interaction.inFrame_fixes (Exported.output_fixes read answers first []) _ _).selects
    (fun path heard result reached accepted => ?_)
    fun path heard heardOther reached reachedOther _ => ?_
  · rw [show afterOf first second firstCall frame heard = result from
      Block.after_fixes (place first second) (bench first second) answers [] firstCall _ _ _
        accepted]
    obtain ⟨entry, rfl⟩ : ∃ entry, heard = [entry] :=
      List.length_eq_one_iff.mp (entries_reached first second firstCall reached)
    obtain ⟨output, _, rfl⟩ := (Block.call_accepts (place first second) (bench first second)
      answers [] _ (linkedDecisions_getElem? _ _ 0 (lead := []) rfl rfl) rfl frame claimed entry
      result).mp accepted
    exact fromCheck_agreeAt first second (value := value) (by simpa [Frame.afterCall] using held)
      (by simpa [Frame.afterCall] using claimed)
  · have step : Hearing.InStep (fun entries entry => entries = [entry])
        ((blockOf first second firstCall).hearing frame) ((firstInFrame first).hearing frame) :=
      Block.call_inStep_linked read answers [] [] _ (protocol := 0) (lead := [])
        (callSizes := []) rfl rfl rfl frame held
    obtain ⟨_, found, related⟩ := step.endAt path reachedOther
    rw [reached] at found
    cases found
    subst related
    exact fromCheck_shape first second (by simp [Block.after, Frame.afterCall, firstAfter])
      (by simpa [Block.after] using held)

theorem fromShared_agreeAt {frame : Frame I.carrier} {value : V}
    (held : frame.hearer[0]? = some value) (claimed : frame.decision[0]? = some value) :
    (fromShared first second).AgreeAt frame (fromSharedFramed first second) := by
  refine Interaction.AgreeAt.seq (.refl _ frame)
    (Block.after_fixes (place first second) (bench first second) answers [] sharedBlock).selects
    (Block.after_fixes (place first second) (bench first second) answers [] sharedBlock).selects
    (fun path heard _ reached _ => ?_) fun path heard heardOther reached reachedOther _ => ?_
  · have empty : heard = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second sharedBlock reached)
    subst empty
    rw [after_shared]
    exact fromFirst_agreeAt first second held (by simpa using claimed)
  · rw [reached] at reachedOther
    cases reachedOther
    have empty : heard = [] := List.eq_nil_of_length_eq_zero
      (entries_reached first second sharedBlock reached)
    subst empty
    rw [after_shared]
    exact fromFirst_shape first second rfl held

theorem fromHear_agreeAt (frame : Frame I.carrier) :
    (fromHear first second).AgreeAt frame (fromHearFramed first second) := by
  refine Interaction.AgreeAt.seq (.refl _ frame)
    (Block.after_fixes (place first second) (bench first second) answers [] hearBlock).selects
    (Block.after_fixes (place first second) (bench first second) answers [] hearBlock).selects
    (fun path heard _ reached _ => ?_) fun path heard heardOther reached reachedOther _ => ?_
  · obtain ⟨entry, rfl⟩ : ∃ entry, heard = [entry] :=
      List.length_eq_one_iff.mp (entries_reached first second hearBlock reached)
    rw [after_hear]
    exact fromShared_agreeAt first second (value := entry) rfl rfl
  · rw [reached] at reachedOther
    cases reachedOther
    obtain ⟨entry, rfl⟩ : ∃ entry, heard = [entry] :=
      List.length_eq_one_iff.mp (entries_reached first second hearBlock reached)
    rw [after_hear]
    exact fromShared_shape first second rfl (value := entry) rfl

/-- **The parent's blocks agree with the sequence of its children in frames.** -/
theorem blocks_agree_framed : (blocks first second).Agree (framed first second) :=
  Interaction.agree_of_agreeAt fun claim => Interaction.AgreeAt.seq (.refl _ claim)
    Block.enter_fixes.selects Block.enter_fixes.selects
    (fun _ _ _ _ _ => fromHear_agreeAt first second _)
    fun _ _ _ _ _ refuses => absurd rfl (refuses (Frame.ofClaim claim))

/-- **The parent agrees with the sequence of its children in frames**: the law of a description,
of two blocks in turn and of a call. -/
theorem whole_agree_framed
    (supported : Supported vocabulary (parent 5 first.description second.description)) :
    ((whole first second supported).interaction I read answers []).Agree (framed first second) :=
  (whole_agree_blocks first second supported).trans (blocks_agree_framed first second)

/-! ## At two concrete children

The first child checks its claim and gives it back (`checkerExport`); the second branches on its
claim and draws a coin where it is true. The second is called at the bit that the parent heard,
which the parent's claim does not fix. -/

/-- The second child: a branch on its claim, a coin where it is true (`branchExport`). -/
abbrev onClaimExport : Exported vocabulary := branchExport

/-- The parent at the two children is a supported description. -/
theorem concreteSupported : Supported vocabulary (parent 5 checker (alone onClaim)) := by
  decide +kernel

/-- The parent at the two children, as an export. -/
abbrev concrete : Exported vocabulary := whole checkerExport onClaimExport concreteSupported

/-- The path on which the bit true is heard and the second child draws a coin. -/
def coinPath (coin : Bool) : Path V (CoinTypeOf vocabulary) (CoinOf I) :=
  [.heard (.bool true), .coin boolCoin coin]

/-- The transcript of the path: the bit, the first child's empty transcript, and the second
child's arm with its coin. -/
def coinTranscript (coin : Bool) : V :=
  .tuple [.bool true, .tuple [], .tuple [.inject 1 (.tuple [.bool coin])]]

/-- **The evaluated run**: at a false claim, the hearer hears the bit true, the first child hears
nothing, and the second child, called at the bit, draws a coin. -/
theorem coinPath_run (coin : Bool) :
    ((concrete.interaction I read answers []).hearing (.bool false)).advance (coinPath coin) =
      some (.done (coinTranscript coin)) := by
  cases coin <;> kernel_rfl

/-- **The decision then rejects**: the parent's own check of its false claim fails. -/
theorem coinPath_rejects (coin : Bool) (output : V) :
    ¬ (concrete.interaction I read answers []).accepts (.bool false) (coinTranscript coin) output := by
  have refused : answeredBy I answers (linkedDecision I concrete.description []
      (.bool false) (coinTranscript coin)) = none := by
    cases coin <;> kernel_rfl
  simp [Exported.interaction, refused]

/-- **On the path, the parent and the sequence of its children in frames agree node by node**:
at each prefix of the path both have a node, and the two are in step, at the relation that they
accept the same outputs at the ends paired. -/
theorem coinPath_in_step (coin : Bool) : ∀ steps ∈ (coinPath coin).inits,
    ∃ node other,
      ((concrete.interaction I read answers []).hearing (.bool false)).advance steps = some node ∧
      ((framed checkerExport onClaimExport).hearing (.bool false)).advance steps = some other ∧
      Hearing.InStep (fun transcript later => ∀ output,
        (concrete.interaction I read answers []).accepts (.bool false) transcript output ↔
          (framed checkerExport onClaimExport).accepts (.bool false) later output) node other := by
  have inStep := Interaction.agreeAt_iff.mp
    ((whole_agree_framed checkerExport onClaimExport concreteSupported).at (.bool false))
  intro steps member
  obtain ⟨node, found⟩ : ∃ node,
      ((concrete.interaction I read answers []).hearing (.bool false)).advance steps = some node := by
    refine Option.isSome_iff_exists.mp ?_
    simp only [coinPath, List.inits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> cases coin <;> kernel_rfl
  obtain ⟨other, reached, paired⟩ := inStep.swap.follow steps found
  exact ⟨node, other, found, reached, paired.swap⟩

/-- The transcript of the path in the sequence of the children in frames. -/
def framedTranscript (coin : Bool) :=
  ((), ([(.bool true : V)], (([] : List V), ((.tuple [] : V), (([] : List V),
    ((.tuple [.inject 1 (.tuple [.bool coin])] : V), ()))))))

/-- **The evaluated run of the sequence**: the same path, the same three things heard. -/
theorem framed_coinPath_run (coin : Bool) :
    ((framed checkerExport onClaimExport).hearing (.bool false)).advance (coinPath coin) =
      some (.done (framedTranscript coin)) := by
  cases coin <;> kernel_rfl

/-- The sequence refuses the end too, as the parent does at the paired end. -/
theorem framed_coinPath_rejects (coin : Bool) (output : V) :
    ¬ (framed checkerExport onClaimExport).accepts (.bool false) (framedTranscript coin) output := by
  have inStep := Interaction.agreeAt_iff.mp
    ((whole_agree_framed checkerExport onClaimExport concreteSupported).at (.bool false))
  obtain ⟨_, reached, same⟩ := inStep.endAt (coinPath coin) (framed_coinPath_run coin)
  rw [coinPath_run] at reached
  cases reached
  exact fun accepted => coinPath_rejects coin output ((same output).mpr accepted)

/-- The block of the parent's whole body from the frame of its claim. -/
abbrev concreteBody :=
  Block.body I read answers concrete.description [] ⟨parentHears, parentDecides⟩ 0

/-- **The evaluated run of the block of the body**: the same path, its three entries. -/
theorem body_coinPath_run (coin : Bool) :
    (concreteBody.hearing (.bool false)).advance (coinPath coin) =
      some (.done ((), [.bool true, .tuple [], .tuple [.inject 1 (.tuple [.bool coin])]], ())) := by
  cases coin <;> kernel_rfl

/-- **On the path, the block of the parent's body and the sequence of its children in frames
agree node by node**, by the law of a description and the agreement above. -/
theorem coinPath_body_in_step (coin : Bool) : ∀ steps ∈ (coinPath coin).inits,
    ∃ node other, (concreteBody.hearing (.bool false)).advance steps = some node ∧
      ((framed checkerExport onClaimExport).hearing (.bool false)).advance steps = some other ∧
      Hearing.InStep (fun transcript later => ∀ output,
        concreteBody.accepts (.bool false) transcript output ↔
          (framed checkerExport onClaimExport).accepts (.bool false) later output) node other := by
  have inStep := Interaction.agreeAt_iff.mp
    (((Exported.interaction_agree read answers concrete [] parentHearer parentView).symm.trans
      (whole_agree_framed checkerExport onClaimExport concreteSupported)).at (.bool false))
  intro steps member
  obtain ⟨node, found⟩ : ∃ node, (concreteBody.hearing (.bool false)).advance steps = some node := by
    refine Option.isSome_iff_exists.mp ?_
    simp only [coinPath, List.inits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> cases coin <;> kernel_rfl
  obtain ⟨other, reached, paired⟩ := inStep.swap.follow steps found
  exact ⟨node, other, found, reached, paired.swap⟩

-- At the same false claim and the bit false, the second child draws nothing: its hearing turns on
-- the bit that the parent heard, not on the parent's claim.
example : ((concrete.interaction I read answers []).hearing (.bool false)).advance
    [.heard (.bool false)] = some (.done (.tuple [.bool false, .tuple [], .tuple [.inject 0
      (.tuple [])]])) := by
  kernel_rfl

/-! ### The claim of a call is read off the hearer's values -/

/-- The second child carried in the frame at the first child's output, which the decision
holds: where the first child accepts nothing, the output that the decision defaults. -/
abbrev secondAtOutput :=
  (second.interaction I read answers []).inFrame (Frame.decidedAt 0) Frame.afterCall

/-- The frame after the second child at the first child's output. -/
def secondAfterOutput (frame : Frame I.carrier) (transcript : V) : Frame I.carrier :=
  frame.afterCall transcript (second.output answers [] (Frame.decidedAt 0 frame) transcript)

/-- The sequence of the children in frames with the second at the first child's output. -/
def framedAtOutput :=
  (Block.enter (Message := V) I).seq (fun claim _ => Frame.ofClaim claim)
    ((blockOf first second hearBlock).seq (afterOf first second hearBlock)
      ((blockOf first second sharedBlock).seq (afterOf first second sharedBlock)
        ((firstInFrame first).seq (firstAfter first)
          ((blockOf first second checkBlock).seq (afterOf first second checkBlock)
            ((secondAtOutput second).seq (secondAfterOutput second) leave)))))

/-- **The sequence at the decision's defaulted output does not agree with the parent**: where
the bit is false, the first child accepts nothing, the decision's output is the empty tuple, and
the second child refuses to branch on it, while the parent calls the second child at the bit
and ends. -/
theorem framedAtOutput_not_agree :
    ¬ (concrete.interaction I read answers []).Agree (framedAtOutput checkerExport onClaimExport) := by
  intro agree
  have ended : ((concrete.interaction I read answers []).hearing (.bool true)).advance
      [.heard (.bool false)] = some (.done (.tuple [.bool false, .tuple [], .tuple [.inject 0
        (.tuple [])]])) := by
    kernel_rfl
  have refused : ((framedAtOutput checkerExport onClaimExport).hearing (.bool true)).advance
      [.heard (.bool false)] = some .reject := by
    kernel_rfl
  obtain ⟨_, found, paired⟩ := (agree.2 (.bool true)).follow [.heard (.bool false)] ended
  rw [refused] at found
  cases found
  cases paired

/-- The parent with its second call at the first child's output, a value of the decision. -/
abbrev delayed : ResolvedDescription := parent 2 checker (alone onClaim)

/-- Its hearer calls the second child at no claim: the first child's output is no value of the
hearer. -/
example : (parentAt 2).hearer = .ok [.hear .bool, .call 0 [] [0, 1] (some 0) unit,
    .call 1 [] [0, 1] none onClaim.signature.transcript] := by
  kernel_rfl

/-- **The delayed result is no operand of the hearer**: the second child's hearer reads its
claim, so the description at the first child's output is not supported. -/
theorem delayed_not_supported : ¬ Supported vocabulary delayed := by
  decide +kernel

-- It is typed: what refuses it is the hearer, which has no claim to give the second child.
example : typedTree vocabulary delayed = true := by decide +kernel


/-! ## The children selected through the store -/

/-- Whether a linked description runs the two rows of the parent: at a false claim the path of
the coin ends and the decision refuses it; at a true claim it ends and the decision accepts. -/
def runsRows (linked : ResolvedDescription) : Bool :=
  let ends (claim : V) := match (publicHearing I read linked [] claim).advance (coinPath true) with
    | some (.done transcript) => some (answeredBy I answers (linkedDecision I linked [] claim
        transcript)).isSome
    | _ => none
  ends (.bool false) == some false && ends (.bool true) == some true

example : runsRows (parent 5 checker (alone onClaim)) = true := by kernel_rfl

/-- The items that the store holds: the parent, its told check and the two children. -/
def storedParent : Description := parentAt 5
def storedCheck : Def := holds
def storedFirst : Description := checkBit
def storedSecond : Description := onClaim
def storedVocabulary : Vocabulary := vocabulary

open QuodTests.ProtocolStore in
-- A store of the parent at its told check and two children, the first child an instance of its
-- description at the told check, the second of its own: it links all eight items, and what it
-- links runs the parent's rows. The check is of behaviour: descriptions have no equality to
-- compare the linked instance with `parent 5 checker (alone onClaim)` itself.
#guard match (Store.mk [instanceOf "main" [edge "holds"] [edge "check", edge "onClaim"],
    (raw "main", .description storedParent),
    instanceOf "holds", (raw "holds", .definition storedCheck),
    instanceOf "check" [edge "holds"], (raw "check", .description storedFirst),
    instanceOf "onClaim", (raw "onClaim", .description storedSecond)]).linkDescription
      storedVocabulary entry with
  | .ok linked => runsRows linked.instanceValue && linked.reached.length == 8
  | .error _ => false

end

end DemonstrandumTests.Source.TwoCalls
