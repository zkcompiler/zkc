module

public import QuodSchemes.RepeatedRound.Loop
public import Demonstrandum.Source.Speaks
public import Demonstrandum.Source.Round.Speaks
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Value
import Quod.Bytes.Frame

/-!
# A round repeated: the prover passes the protocol

The chance that the protocol's prover does not pass the protocol's detailed interaction is zero
at a true claim, at every count of rounds and every top value
(`repeated_speaks_detailed`). It is proved from the description, against the same parts that the
verifier side follows, and no fact about the prover's run is assumed.

A round's prover says its value, hears the coin and computes the check (`roundSpeaker_run`). At
the wire these are a value said and a coin awaited, so it passes the hearing of the round as its
description gives it, by the rules of a speaker against a round
(`Demonstrandum.Source.Round.Speaks`), and so the hearing of the code, which is in step with it
(`round_speaks`). It returns the wire of the verifier's packet with a true output claim, and the
round accepts the packet with a true output claim.

The protocol's prover is a loop of calls of the round that carries the claim, and then a told
check and the output (`speaker_run`). Its loop passes
the rounds of the round at a symbolic count (`loop_speaks`), by the rule of a loop of a speaking
group, whose invariant is that the claim carried is true, and the rule of a call. So the prover
passes the protocol's part (`repeated_speaks`), which is in step with the protocol's interaction
at what is kept (`repeated_root`), and so with the detailed one, since the decision asks no message
(`Exported.detailed_agree_fixed`).
-/

namespace QuodSchemes.RepeatedRound.Speaks

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Loop

@[expose] public section

variable {I : Interpretation vocabulary}

/-! ## A round -/

/-- The type of a round's value is one that a `send` takes. -/
theorem sent_admitted (top : Nat) :
    admits vocabulary Core.send [] [.bounded (challengeSize top)] = true := by
  rw [challengeSize_eq]
  rfl

/-- The type of a round's coin is one that a `getCoin` gives. -/
theorem given_admitted (top : Nat) :
    admits vocabulary Core.getCoin [] [.bounded (challengeSize top)] = true := by
  rw [challengeSize_eq]
  rfl

/-- The node at which a round's prover says its value. -/
def sentNode (top : Nat) (known : El I.carrier (.bounded (challengeSize top))) : Operation I :=
  ⟨Core.send, [], [.bounded (challengeSize top)], sent_admitted top, (known, ())⟩

/-- The node at which a round's prover hears the coin. -/
def givenNode (top : Nat) : Operation I :=
  ⟨Core.getCoin, [], [.bounded (challengeSize top)], given_admitted top, ()⟩

/-- The view of a round's prover: it says its value, hears the coin, and computes the check. -/
theorem round_speaker_view : Round.description.view [0] = .ok ⟨[challenge 0, .bool], .mk
    [.say (challenge 0) 0, .given (challenge 0), .shared (.call .bool 0 [.parameter 0] [3, 1, 0]),
      .shared (.compute unit (.tuple []))] [1, 0]⟩ :=
  rfl

/-- The `send` of a round's prover at the value that it knows is the node of that value. -/
theorem sent_op (environment : Environment I) (top : Nat) (rest : List (Val I.carrier))
    (known : El I.carrier (.bounded (challengeSize top))) :
    evalOperation I environment [top] []
        (encode I.carrier (.bounded (challengeSize top)) known :: rest)
        Core.send.key ⟨[], [challenge 0]⟩ [0] =
      encode I.carrier _ <$> perform (sentNode top known) := by
  have typed : Ty.eval [top] environment.families [] (challenge 0) =
      .bounded (challengeSize top) := rfl
  unfold evalOperation Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind, valuesAt,
    List.getElem?_cons_zero, inScope, Bytes.ok_bind,
    show vocabulary.operationInScope? Core.send.key = some Core.send from rfl]
  rw [dite_eq_left_of_eq_true (eq_true (sent_admitted top))]
  have decoded : decodeAll I.carrier [.bounded (challengeSize top)]
      [encode I.carrier (.bounded (challengeSize top)) known] = some (known, ()) :=
    decodeAll_encodeAll I.carrier [.bounded (challengeSize top)] (known, ())
  erw [decoded]
  rfl

/-- The `getCoin` of a round's prover is the node of the round's coin. -/
theorem given_op (environment : Environment I) (top : Nat) (values : List (Val I.carrier)) :
    evalOperation I environment [top] [] values Core.getCoin.key ⟨[], [challenge 0]⟩ [] =
      encode I.carrier _ <$> perform (givenNode top) := by
  have typed : Ty.eval [top] environment.families [] (challenge 0) =
      .bounded (challengeSize top) := rfl
  unfold evalOperation Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind, valuesAt, inScope,
    Bytes.ok_bind, show vocabulary.operationInScope? Core.getCoin.key = some Core.getCoin from rfl]
  rw [dite_eq_left_of_eq_true (eq_true (given_admitted top))]
  rfl

/-- **The run of a round's prover**: it says its value, hears the coin, and computes the check
of the claim and the two. -/
theorem roundSpeaker_run (top : Nat) (claim : Val I.carrier)
    (known : El I.carrier (.bounded (challengeSize top))) :
    Round.linked.run I [0] [top, 0, 1]
        [claim, encode I.carrier (.bounded (challengeSize top)) known] =
      (encode I.carrier _ <$> perform (sentNode top known)) >>= fun _ =>
      (encode I.carrier _ <$> perform (givenNode (I := I) top)) >>= fun drawn =>
      meaning I passes.linked [top]
          [claim, encode I.carrier (.bounded (challengeSize top)) known, drawn] >>= fun output =>
        pure (.tuple [.tuple [encode I.carrier (.bounded (challengeSize top)) known, drawn],
          output, .tuple [.tuple []]]) := by
  simp only [Round.linked, ResolvedDescription.run, round_speaker_view]
  rw [ite_eq_left (Nat.zero_le _), ite_eq_left (by rfl)]
  have naturals : List.take Round.description.signature.naturals [top, 0, 1] = [top] := rfl
  have sizes : List.mapM (sized [top] []) [Size.parameter 0] =
      (Except.ok [top] : Except Ending (List Nat)) := by
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  simp only [View.run, LocalBlock.steps, LocalBlock.results, Local.runs, Local.run,
    LocalPlace.operation, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, List.drop_zero, List.nil_append, List.cons_append, naturals,
    List.reverse_cons, List.reverse_nil, sent_op, given_op, callMeaning, meanings_cons,
    meanings_nil, sizes, valuesAt, inScope, orEnd, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.mapM_nil, List.take_zero, Bytes.ok_bind, evalExpression]
  rfl

/-! ## The protocol's prover -/

/-- The call of the round in the speaking group's loop. -/
def saidCall : Local :=
  .invoke 0 [.parameter 1] [0, 1] 0 [1] [true, false] .bool (.tuple [challenge 1, challenge 1])
    [unit]

/-- The view of the protocol's prover: the loop of calls of the round, which carries the claim,
the told check, and the output. -/
def speakerView : View := ⟨[challenge 1, .bool], .mk
  [.loop (.parameter 0) [(.bool, 1)] [] (.mk [saidCall] [1]), .check 0 [] [1],
    .shared (.compute unit (.tuple []))] [0, 0]⟩

/-- The view of the protocol's prover is that view. -/
theorem repeated_speaker_view : Repeated.description.view [0] = .ok speakerView :=
  rfl

/-- The place of the protocol's prover. -/
abbrev speakerPlace (count top : Nat) : LocalPlace I :=
  placeOf I Repeated.linked [0] [count, top, 0, 1]

/-- The run of the protocol's prover: its loop, and then the packet of the loop's wire, the
empty output and the empty result. -/
theorem speaker_run (count top : Nat) (claim witness : Val I.carrier) :
    Repeated.linked.run I [0] [count, top, 0, 1] [claim, witness] =
      Local.runs (speakerPlace count top)
          [.loop (.parameter 0) [(.bool, 1)] [] (.mk [saidCall] [1])] [] [witness, claim] >>=
        fun first => pure (.tuple [.tuple first.2, .tuple [], .tuple [.tuple []]]) := by
  have rest : ∀ held : List (Val I.carrier), Local.runs (speakerPlace count top)
      [.check 0 [] [1], .shared (.compute unit (.tuple []))] [] held =
        pure (.tuple [] :: held, []) := fun held => by
    simp [Local.runs, Local.run, LocalPlace.action, evalExpression, orEnd, valuesAt, inScope]
  rw [run_of_view Repeated.linked [0] [count, top, 0, 1] _ repeated_speaker_view rfl]
  simp only [View.run, speakerView, LocalBlock.steps, LocalBlock.results]
  rw [show ([.loop (.parameter 0) [(.bool, 1)] [] (.mk [saidCall] [1]), .check 0 [] [1],
      .shared (.compute unit (.tuple []))] : List Local) =
      [.loop (.parameter 0) [(.bool, 1)] [] (.mk [saidCall] [1])] ++
        [.check 0 [] [1], .shared (.compute unit (.tuple []))] from rfl, Local.runs_append]
  simp [rest, valuesAt, inScope, orEnd, Bytes.ok_bind]

/-- The part of the protocol hears its rounds and nothing more. -/
theorem repeatedPart_heard (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (claim : AtKept I Unit) :
    (repeatedPart (decode I.carrier) answers count top).hearing claim =
      ((roundsPart (decode I.carrier) answers count top).hearing claim).map fun heard =>
        ((heard, ()), Val.tuple [], ()) := by
  rw [Hearing.map_eq_bind]
  simp only [repeatedPart, Interaction.seq, checkPart, valuePart, givenHearing, Hearing.map,
    Hearing.bind_assoc, Hearing.bind]

/-! ## The bounds -/

variable [∀ type, SampleableType (CoinOf I type)]

/-- **A round's prover passes the round at a true claim**, with no error and whatever answers
its own operations: it has none. What it returns is the wire of the verifier's packet, a true
output claim and its empty result, and the round accepts the packet with a true output claim. -/
theorem round_speaks (answer : QueryImpl (signature I) (OptionT ProbComp))
    (answers : QueryImpl (Asks I) Id) (top : Nat)
    (known : El I.carrier (.bounded (challengeSize top))) :
    FailsAtMost answer uniformly
      ((roundExport.detailed I (decode I.carrier) answers [top]).hearing (.bool true))
      (simulateQ (classify I) (Round.linked.run I [0] [top, 0, 1]
        [.bool true, encode I.carrier (.bounded (challengeSize top)) known]))
      (fun packet mine => mine = .tuple [wireOf packet, .bool true, .tuple [.tuple []]] ∧
        outputOf packet = .bool true ∧
        (roundExport.detailed I (decode I.carrier) answers [top]).accepts (.bool true) packet
          (.bool true)) 0 := by
  rw [roundSpeaker_run]
  have sent : simulateQ (classify I) (perform (sentNode top known)) =
      ((liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inl (.say (encode I.carrier (.bounded (challengeSize top)) known)))) :
          LineSpeaking I Unit) >>= fun _ => pure ()) :=
    (simulateQ_query (classify I) ((signature I).query (.inl (sentNode top known)))).trans
      (classify_send (sentNode top known) rfl rfl rfl)
  have given : simulateQ (classify I) (perform (givenNode (I := I) top)) =
      (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inl (.coin (challengeCoin top)))) : LineSpeaking I _) :=
    (simulateQ_query (classify I) ((signature I).query (.inl (givenNode top)))).trans
      ((id_map _).trans (classify_getCoin (givenNode top) rfl (challengeCoin top).property))
  simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
    simulateQ_pure, passes_true, sent]
  refine (FailsAtMost.inStep ((round_code top).runs (decode I.carrier) (.bool true)).swap
    (good := fun values mine => mine =
      .tuple [.tuple (Round.fields Round.byName _ [] values), .bool true, .tuple [.tuple []]])
    ?_).mono ?_ le_rfl
  · refine Round.speaks_hear (decode_encode I.carrier (.bounded (challengeSize top)) known) ?_
    erw [given]
    refine Round.speaks_given (challengeCoin top).2 fun drawn => ?_
    refine Round.speaks_shared (value := .bool true)
      (Round.valueOf_of_pure (passes_true top _ _)) ?_
    refine Round.speaks_shared (value := .tuple []) (Round.valueOf_pure _ _) ?_
    exact Round.speaks_done rfl
  · rintro path packet mine reached ⟨⟨said, drawn, _⟩, ⟨output, kept, rfl, _, same⟩, rfl⟩
    have out : output = .bool true := same (Round.nothingKnown I) _
      (Round.outputAt_of_gives (.names (Round.nothingKnown I))
        (round_gives _ top true said drawn))
    subst out
    refine ⟨rfl, rfl, ?_⟩
    show answeredBy I answers (linkedDecision I Round.linked [top] (.bool true)
      (.tuple [.nat said.val, .nat drawn.val])) = some (.bool true)
    rw [round_decides top true said drawn, answeredBy_pure]
    rfl

/-- **The loop of the protocol's prover passes the rounds** at a true claim, with no error, at a
symbolic count. -/
theorem loop_speaks (answer : QueryImpl (signature I) (OptionT ProbComp))
    (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (known : El I.carrier (.bounded (challengeSize top))) :
    FailsAtMost answer uniformly
      ((roundsPart (decode I.carrier) answers count top).hearing (.bool true, ()))
      (simulateQ (classify I) (Local.runs (speakerPlace count top)
        [.loop (.parameter 0) [(.bool, 1)] [] (.mk [saidCall] [1])] []
        [encode I.carrier (.bounded (challengeSize top)) known, .bool true]))
      (fun transcript out =>
        (roundsPart (decode I.carrier) answers count top).accepts (.bool true, ()) transcript
          (loopNext callFrame callWires callKeep id count (.bool true, ()) transcript) ∧
        (loopNext callFrame callWires callKeep id count (.bool true, ()) transcript).1.2.1 =
          .bool true ∧
        out = ([loopWire callWires callFrame callKeep id count (.bool true, ()) transcript,
            .bool true, encode I.carrier (.bounded (challengeSize top)) known, .bool true],
          [loopWire callWires callFrame callKeep id count (.bool true, ()) transcript])) 0 := by
  have whole := speaks_loop (answer := answer) (source := uniformly) (speakerPlace count top) []
    [encode I.carrier (.bounded (challengeSize top)) known, .bool true] (.parameter 0)
    [(.bool, 1)] [] [saidCall] [1] count
    (calledRound fun _ => roundAt (decode I.carrier) answers top) callFrame
    callWires callKeep id (.bool true, ())
    (fun _ frame current => current = [.bool true] ∧ frame.2.1 = .bool true) [.bool true] []
    (fun _ => []) 0
    (by
      show sized [count, top] [] (Size.parameter 0) = .ok count
      simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    rfl rfl (fun _ _ => rfl) ⟨rfl, rfl⟩ (fun _ _ _ held => by rw [held.1]; rfl) ?_
  · rw [mul_zero] at whole
    refine whole.mono ?_ le_rfl
    rintro - transcript out - ⟨accepted, finals, ⟨rfl, last⟩, rfl⟩
    exact ⟨accepted, last, rfl⟩
  · rintro round ⟨frame, claim, ⟨⟩⟩ current - ⟨rfl, held⟩
    have same : claim = .bool true := held
    subst same
    refine (speaks_call (speakerPlace count top) _ _ 0 [.parameter 1] [0, 1] 0 [1]
      [true, false] .bool (.tuple [challenge 1, challenge 1]) [unit]
      (fun given values => Round.linked.run I [0] given values) [top] [0, 1]
      [.bool true, encode I.carrier (.bounded (challengeSize top)) known]
      ((roundAt (decode I.carrier) answers top).hearing (.bool true, ()))
      (fun packet fields given kept => wireOf packet.1 = fields ∧
        outputOf packet.1 = .bool true ∧ given = .bool true ∧ kept.length = 1 ∧
        (roundAt (decode I.carrier) answers top).accepts (.bool true, ()) packet
          (.bool true, ())) 0 rfl
      (by
        show List.mapM (sized [count, top] [round, count - round - 1]) [Size.parameter 1] =
          .ok [top]
        simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
      rfl rfl ?_).mono ?_ le_rfl
    · refine (FailsAtMost.inStep (Exported.detailed_agree_fixed (decode I.carrier) answers
        roundExport [top] (.bool true)) (round_speaks answer answers top known)).mono ?_ le_rfl
      rintro path packet mine reached ⟨heard, ⟨rfl, accepts⟩, rfl, given, accepted⟩
      exact ⟨_, _, _, rfl, rfl, rfl, given, rfl, rfl, (accepts _).mp accepted⟩
    · rintro - packet out - ⟨fields, given, kept, ⟨rfl, output, rfl, wide, accepted⟩, rfl⟩
      obtain ⟨only, rfl⟩ := List.length_eq_one_iff.mp wide
      exact ⟨⟨(.bool true, ()), accepted, rfl⟩, ⟨[.bool true], rfl, rfl, output⟩, rfl⟩

/-- **The protocol's prover passes the protocol's part** at a true claim, with no error, at a
symbolic count: it returns the packet that the verifier's run returns, and the part accepts. -/
theorem repeated_speaks (answer : QueryImpl (signature I) (OptionT ProbComp))
    (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (known : El I.carrier (.bounded (challengeSize top))) :
    FailsAtMost answer uniformly
      ((repeatedPart (decode I.carrier) answers count top).hearing (.bool true, ()))
      (simulateQ (classify I) (Repeated.linked.run I [0] [count, top, 0, 1]
        [.bool true, encode I.carrier (.bounded (challengeSize top)) known]))
      (fun transcript mine =>
        mine = .tuple [.tuple (([loopWire callWires callFrame callKeep id count (.bool true, ())
            transcript.1.1] ++ []) ++ []), transcript.2.1, .tuple [transcript.2.1]] ∧
        (repeatedPart (decode I.carrier) answers count top).accepts (.bool true, ()) transcript
          (repeatedNext count (.bool true, ()) transcript)) 0 := by
  rw [speaker_run, simulateQ_bind, repeatedPart_heard]
  refine ((FailsAtMost.andThen (loop_speaks answer answers count top known)
    (better := fun transcript mine =>
      mine = .tuple [.tuple [loopWire callWires callFrame callKeep id count (.bool true, ())
        transcript], .tuple [], .tuple [.tuple []]] ∧
      (roundsPart (decode I.carrier) answers count top).accepts (.bool true, ()) transcript
        (loopNext callFrame callWires callKeep id count (.bool true, ()) transcript) ∧
      (loopNext callFrame callWires callKeep id count (.bool true, ()) transcript).1.2.1 =
        .bool true) ?_).map _).mono ?_ le_rfl
  · rintro - transcript out - ⟨accepted, last, rfl⟩
    exact ⟨_, simulateQ_pure _ _, rfl, accepted, last⟩
  · rintro - later mine - ⟨transcript, rfl, rfl, accepted, last⟩
    exact ⟨rfl, ⟨accepted, last, rfl⟩, rfl⟩

/-- **The protocol's prover passes the protocol's detailed interaction** at a true claim. -/
theorem repeated_speaks_detailed (answer : QueryImpl (signature I) (OptionT ProbComp))
    (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (known : El I.carrier (.bounded (challengeSize top))) :
    FailsAtMost answer uniformly
      ((repeatedExport.detailed I (decode I.carrier) answers [count, top]).hearing (.bool true))
      (simulateQ (classify I) (Repeated.linked.run I [0] [count, top, 0, 1]
        [.bool true, encode I.carrier (.bounded (challengeSize top)) known]))
      (fun packet mine => mine = packet ∧
        ∃ result, (repeatedExport.detailed I (decode I.carrier) answers [count, top]).accepts
          (.bool true) packet result) 0 := by
  refine (FailsAtMost.inStep (Exported.detailed_agree_fixed (decode I.carrier) answers
    repeatedExport [count, top] (.bool true)).swap (FailsAtMost.inStep (repeated_root
      (decode I.carrier) answers count top (.bool true, ())).swap
        (repeated_speaks answer answers count top known))).mono ?_ le_rfl
  rintro - packet mine - ⟨_, ⟨rfl, accepts⟩, transcript, ⟨same, judged⟩, rfl, accepted⟩
  exact ⟨(congrArg Prod.fst same).symm, transcript.2.1, (accepts _).mpr
    ((Exported.detailedAt_accepts judged).mpr ⟨accepted, rfl⟩)⟩

end

end QuodSchemes.RepeatedRound.Speaks
