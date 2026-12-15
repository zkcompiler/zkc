module

import QuodSchemes.RepeatedRound.Protocol
import Demonstrandum.Source.LoopCalls

/-!
# The loop of the repeated round, by the law of a loop of calls

The loop of the scheme's description calls the round in each round at the value that it carries
and carries the round's output. By the law of a loop of calls (`Block.loop_agreeAt_callRounds`)
its block, at the place and bench of the scheme's linked description (`placeOf_linked`,
`benchOf_linked`), agrees with the rounds of the round carried in
each round's frame, at a frame whose decision holds a value first (`loop_agreeAt_rounds`): the
round's hearing is the linked one whatever its claim, its acceptance the linked decision's, and
its output function is fixed by acceptance.

The records of those rounds come from the round's, the round not unfolded. The export
(`roundsExport`) is the iteration of the round's export at every round, at the relation that the
value carried is true; its error is at most the round's, one in the size, since a round starts by
hearing (`roundsExport_error_le`). The record of completeness (`roundsComplete`) is the iteration
of the round's at the relation that the value carried is true, with no error; every value that
its prover says is a natural below the size, a round's value (`roundsComplete_says`).
-/

namespace QuodSchemesTests.RepeatedRound.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol

variable {I : Interpretation vocabulary} (answers : QueryImpl (Asks I) Id)

/-- The place of the scheme's description at its naturals, the count and the top value. -/
abbrev placeOf (count top : Nat) : Place I (Val I.carrier) :=
  ⟨decode I.carrier, [count, top], [], linkedHearings I (decode I.carrier) [] [(roundLinked, [])]⟩

/-- The place and the bench of the loop are those of the scheme's linked description, which is
supported (`repeatedExport`). -/
theorem placeOf_linked (count top : Nat) :
    placeOf count top = linkedPlace I (decode I.carrier) repeatedLinked [count, top] := by
  simp only [repeatedLinked, linkedPlace, List.drop_zero, List.take_zero, List.map_nil]
theorem benchOf_linked (count top : Nat) :
    benchOf count top = linkedBench I repeatedLinked [count, top] := by
  simp only [repeatedLinked, linkedBench, List.drop_zero, List.take_zero, List.map_nil]

/-- **The law of a loop of calls at the scheme's linked description**: its loop agrees with the
rounds of the round, at a frame whose decision holds a value first. -/
theorem loop_agreeAt_rounds (count top : Nat) {frame : Frame I.carrier} {value : Val I.carrier}
    (claimed : frame.decision[0]? = some value) :
    (Block.interaction I (linkedPlace I (decode I.carrier) repeatedLinked [count, top])
      (linkedBench I repeatedLinked [count, top]) answers []
      (Block.loop (.parameter 0) [(.bool, 0)] [] repeatedBody [0])).AgreeAt frame
      (Block.callRounds (roundInteraction answers top) (roundOutput answers top) count .bool) := by
  rw [← placeOf_linked, ← benchOf_linked]
  exact Block.loop_agreeAt_callRounds (placeOf count top) (benchOf count top) answers []
    (sizes := [top]) (sizesDecided := [top])
    (by simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (by simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (linkedHearings_getElem? (decode I.carrier) [] _ 0 (child := roundLinked) (lead := []) rfl rfl)
    (fun _ => by simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (linkedDecisions_getElem? [] _ 0 (child := roundLinked) (lead := []) rfl rfl)
    (fun _ => by simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (fun claim => (roundInteraction_hearing answers top claim).trans
      (round_hearing top _ none).symm)
    (fun _ _ _ => Iff.rfl) (Exported.output_fixes (decode I.carrier) answers roundExport [top])
    claimed

/-- **The export of the rounds of the round**, from the round's export at every round, at the
relation that the value carried is true. -/
noncomputable def roundsExport [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (count top : Nat) :=
  Export.callRounds (roundOutput answers top) (fun _ => holdsTrue) count .bool
    fun _ => roundEvidence answers same top

/-- **The error of the rounds is at most the round's**, one in the size: a round starts by
hearing, so a position is charged the error of its own round alone. -/
theorem roundsExport_error_le [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (count top : Nat) (frame : Frame I.carrier)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) :
    (roundsExport answers same count top).error frame path ≤ 1 / (challengeSize top : ENNReal) :=
  Export.callRounds_error_le (roundOutput answers top) (fun _ => holdsTrue) count .bool _
    (fun _ _ _ => le_rfl) (fun claim => by rw [roundInteraction_hearing]; rfl) frame path

/-- **The record of completeness of the rounds of the round**, from the round's at every round,
with no error. -/
noncomputable def roundsComplete [∀ type, SampleableType (CoinOf I type)] (count top : Nat) :=
  Complete.callRounds (childOutput := roundOutput answers top) (fun _ => holdsWith top) count .bool
    fun _ => roundComplete answers top

/-- Every value that the prover of the rounds says is a natural below the size: a round's
value. -/
theorem roundsComplete_says [∀ type, SampleableType (CoinOf I type)] (count top : Nat)
    (frame : Frame I.carrier) (known : Unit × Unit × Unit × Fin (challengeSize top))
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (message : Val I.carrier)
    (said : (roundsComplete answers count top).speak frame known path = some message) :
    ∃ value : Fin (challengeSize top), message = .nat value.val :=
  Complete.callRounds_says (fun _ => holdsWith top) count .bool (fun _ => roundComplete answers top)
    (good := fun message => ∃ value : Fin (challengeSize top), message = .nat value.val)
    (fun _ _ value path message spoken => by
      cases path with
      | nil => exact ⟨value, (Option.some.inj spoken).symm⟩
      | cons _ _ => cases spoken)
    frame known path message said

end QuodSchemesTests.RepeatedRound.Loop
