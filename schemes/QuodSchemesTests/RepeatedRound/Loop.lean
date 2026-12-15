module

import QuodSchemes.RepeatedRound.Loop
import QuodSchemes.RepeatedRound.Spec
import Demonstrandum.Bridge.Coins
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl

/-!
The controls of the repeated round's loop through its blocks
(`QuodSchemes.RepeatedRound.Loop`).

The law of a loop of calls holds at the scheme's loop at every frame whose decision holds a value
first, as the frame of every claim does; at a frame whose decision holds nothing, the loop of no
round decides nothing while the rounds of the round accept, so the two do not agree. The told
check of the last claim passes, with the values unchanged, where the second value is true, and
gives nothing where it is false; a block that hears nothing is done at once, and the loop at one
round, which hears, is not. The error
of the protocol's export is the error of its sequence with the rounds of the round, at most one in
the size; at one round and the size four the prover of its record of completeness says its value
at the empty path. The protocol has at most as many blocks as rounds, and at one round it has a
block: a bound of no block is false.
-/

namespace QuodSchemesTests.RepeatedRound.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Loop

/-- The interpretation of the scheme's assembly. -/
abbrev L := model.interpretation

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

/-! ## The loop is the rounds of the round -/

-- `loop_agreeAt_rounds` at the frame of a claim, whose decision holds the claim first.
example (count top : Nat) (claim : Val L.carrier) :
    (blockOf (I := L) noAnswers count top loopBlock).AgreeAt (Frame.ofClaim claim)
      (rounds noAnswers count top) :=
  loop_agreeAt_rounds noAnswers count top rfl

/-- The frame that holds nothing. -/
abbrev empty : Frame L.carrier := ⟨[], []⟩

/-- **Control of the value carried**: at a frame whose decision holds nothing, the loop of no
round decides nothing while the rounds of the round accept. -/
theorem loop_not_agreeAt_empty :
    ¬ (blockOf (I := L) noAnswers 0 3 loopBlock).AgreeAt empty (rounds noAnswers 0 3) := by
  intro agree
  obtain ⟨transcript, reached, carries⟩ := agree.2.endAt [] (later := [.sequence #[]])
    (by kernel_rfl)
  have ends : ((rounds (I := L) noAnswers 0 3).hearing empty).advance [] =
      some (.done (() : Rounds (Val L.carrier × Unit) 0)) := by kernel_rfl
  rw [ends] at reached
  injection reached with reached
  injection reached with reached
  subst reached
  have accepted := (carries (Block.afterRounds L 0 empty (Block.callEntries 0 ()) (empty, []))
    ⟨(empty, []), rfl, rfl⟩).2
  have refused : (answeredBy L noAnswers (Local.decidesAll (bench 0 3) loopBlock.decides []
      (.tuple [.sequence #[]]) 0 empty.decision)).map Prod.snd = none := by kernel_rfl
  exact absurd (refused.symm.trans accepted) (Option.some_ne_none _).symm

/-! ## The told check of the last claim and the blocks that hear nothing -/

/-- Values whose second is a Boolean. -/
abbrev checked (held : Bool) : List (Val L.carrier) := [.tuple [], .bool held]

-- `last_decides_true` and `last_decides_some`: the check passes where the second value is true,
-- with the values unchanged.
example : answeredBy L noAnswers (Local.decidesAll (bench 1 3) lastCheck.decides [] (.tuple []) 0
    (checked true)) = some (0, checked true) :=
  last_decides_true noAnswers 1 3 rfl
example : (checked true)[1]? = some (.bool true) :=
  (last_decides_some noAnswers 1 3 (last_decides_true noAnswers 1 3 rfl)).1

/-- **Control of `last_decides_true`**: where the second value is false, the check gives
nothing. -/
theorem last_refuses_false : answeredBy L noAnswers (Local.decidesAll (bench 1 3)
    lastCheck.decides [] (.tuple []) 0 (checked false)) = none :=
  rfl

-- `nothing_heard` and `nothing_reached` at the told check, which hears nothing.
example (frame : Frame L.carrier) :
    (blockOf (I := L) noAnswers 1 3 lastCheck).hearing frame = .done [] :=
  nothing_heard noAnswers 1 3 rfl frame
example (frame : Frame L.carrier) : ([] : List (Val L.carrier)) = [] :=
  nothing_reached noAnswers 1 3 (block := lastCheck) (frame := frame) (path := []) rfl
    (by rw [nothing_heard noAnswers 1 3 rfl frame]; rfl)

/-- **Control of `nothing_heard`**: the loop at one round, which hears, is not done at once. -/
theorem loop_hears : (blockOf (I := L) noAnswers 1 3 loopBlock).hearing (Frame.ofClaim (.bool true))
    ≠ .done [] := by
  intro same
  have hears : (match (blockOf (I := L) noAnswers 1 3 loopBlock).hearing
      (Frame.ofClaim (.bool true)) with
    | .hear _ => true
    | _ => false) = true := by kernel_rfl
  rw [same] at hears
  exact Bool.noConfusion hears

/-! ## The records -/

-- `repeatedEvidence_error` and `repeatedEvidence_error_le`: the error of the protocol's export is
-- that of its sequence with the rounds of the round, at most one in the size, a quarter at the
-- size four.
example [∀ type, SampleableType (CoinOf L type)] (same : SameBytes L) (count : Nat)
    (claim : Val L.carrier) (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers same count 3).error claim path =
        (framedExport noAnswers same count 3).error claim path ∧
      (repeatedEvidence noAnswers same count 3).error claim path ≤ 1 / 4 :=
  ⟨congrFun (congrFun (repeatedEvidence_error noAnswers same count 3) claim) path,
    (repeatedEvidence_error_le noAnswers same count 3 claim path).trans_eq (by
      rw [challengeSize_eq]; norm_num)⟩

/-- The value two, below the size four. -/
def two : Fin (challengeSize 3) := ⟨2, by rw [challengeSize_eq]; omega⟩

-- `repeatedComplete_speak_carry`: at one round and the size four, the prover of the protocol's
-- record of completeness says its value at the empty path, as that of its sequence does.
example : (repeatedComplete (I := L) noAnswers 1 3).speak (.bool true) two [] = some (.nat 2) ∧
    (framedComplete (I := L) noAnswers 1 3).speak (.bool true) two [] = some (.nat 2) := by
  rw [(repeatedComplete_speak_carry noAnswers 1 3).1, and_self]
  kernel_rfl

-- `repeatedComplete_says` at that value.
example : ∃ value : Fin (challengeSize 3), (Val.nat 2 : Val L.carrier) = .nat value.val :=
  repeatedComplete_says noAnswers 1 3 (.bool true) two [] (.nat 2) (by
    rw [(repeatedComplete_speak_carry noAnswers 1 3).1]
    kernel_rfl)

/-! ## The shape of the hearing -/

-- `repeated_blocks`: at most as many blocks as rounds.
example (count : Nat) (claim : Val L.carrier) :
    ((repeatedExport.interaction L (decode L.carrier) noAnswers [count, 3]).hearing
      claim).blocksAtMost count :=
  repeated_blocks noAnswers count 3 claim

/-- **Control of `repeated_blocks`**: at one round the protocol has a block; a bound of no block is
false. -/
theorem one_round_blocks : ¬ ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [1, 3]).hearing (.bool true)).blocksAtMost 0 := by
  intro bounded
  have inStep : ((framed (I := L) noAnswers 1 3).hearing (.bool true)).blocksAtMost 0 :=
    Hearing.InStep.blocksAtMost ((whole_agree_framed (I := L) noAnswers 1 3).2 (.bool true)) bounded
  have read : decode L.carrier (.bounded (challengeSize 3)) (.nat 0) =
      some ⟨0, challengeSize_pos 3⟩ :=
    decode_encode L.carrier (.bounded (challengeSize 3)) ⟨0, challengeSize_pos 3⟩
  simp only [framed, Interaction.seq, Block.enter, Interaction.inFrame, Block.roundsOf,
    Interaction.iterate, Block.roundOf, roundInteraction_hearing, roundHearing, Hearing.bind,
    Hearing.map] at inStep
  have first := inStep (.nat 0)
  simp only [read, Hearing.bind, Hearing.map] at first
  exact first

end QuodSchemesTests.RepeatedRound.Loop
