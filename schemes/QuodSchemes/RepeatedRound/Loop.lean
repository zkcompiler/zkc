module

public import Quod.Description.Demand
public import QuodSchemes.RepeatedRound.Protocol
public import Demonstrandum.Source.Follows.Fixed
public import Demonstrandum.Source.Follows.CallLoop
public import Demonstrandum.Source.Follows.Steps
public import Demonstrandum.Source.Follows.Root
public import Demonstrandum.Source.Tally.Bounds
import Demonstrandum.Semantics.Types.Size

/-!
# A round repeated: the loop through its rounds

The protocol's public verifier runs a loop of calls of the round, each at the claim that the
loop carries, and then keeps the last claim; its decision reads the sequence of the rounds'
transcripts, decides each round at the claim carried, and checks that the last claim is true.

The protocol's decision asks nothing that it heard as a message, so its answers are fixed
beforehand and nothing is kept (`Demonstrandum.Source.Follows.Fixed`). This module composes the
protocol from its round by the rules of what a run follows, at a symbolic count of rounds:

- what a round gives to a caller: the output claim that it accepts is the one of its packet
  (`round_selects`) and its packet has the shape of a call's (`round_shaped`);
- the loop follows the rounds of the round called, by the rule of a loop at the rule of a linked
  call (`repeated_loop`), and the protocol follows its part, the rounds, the told check of the
  last claim and the empty tuple (`repeated_follows`, `repeatedPart`);
- the root: the protocol's interaction agrees with its part (`repeated_root`,
  `repeated_agree`).

The export of the protocol is the round's, carried across the loop and the root, with the error
of a round (`repeatedEvidence`, `repeatedEvidence_error_le`). The bounds of the protocol's hearing
are read off its description by one fold (`Quod.Description.Tally`): a tally of the protocol is
the round's over the rounds (`repeated_tally`), so the blocks are as many as rounds
(`blocks_tally`), a block holds one coin, below the size (`coins_tally`), the demand of coins that
admission reads is one such run a round (`demand_tally`), and only naturals below
the size are heard (`types_tally`). The protocol hears a value first at a round or more
(`repeated_hears`).
-/

namespace QuodSchemes.RepeatedRound.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol

@[expose] public section

variable {I : Interpretation vocabulary}

/-! ## The two views -/

/-- The call of the round in the loop, at the top value and the two roles. -/
def calls : Local :=
  .invoke 0 [.parameter 1] [0, 1] 0 [1] [false, true] .bool (.tuple [challenge 1, challenge 1])
    [unit]

/-- The view of the protocol's public verifier: the loop of calls of the round, which carries the
claim, the told check of the last claim, which is the decision's, and the output, the empty
tuple. -/
def verifierView : View := ⟨[unit, .bool], .mk
  [.loop (.parameter 0) [(.bool, 1)] [] (.mk [calls] [1]), .check 0 [] [1],
    .shared (.compute unit (.tuple []))] [0, 0]⟩

theorem repeated_view : Repeated.description.view [1] = .ok verifierView :=
  rfl

/-- The call of the round in the decision's loop, at the top value. -/
def decidedCall : Local :=
  .invoke 0 [.parameter 1] [0, 1] 0 [] [false, false] .bool
    (.tuple [challenge 1, challenge 1]) []

/-- The view of no role of the protocol: the loop of calls of the round, which carries the claim,
the told check of the last claim, and the output, the empty tuple. -/
def decisionView : View := ⟨[.bool], .mk
  [.loop (.parameter 0) [(.bool, 0)] [] (.mk [decidedCall] [0]), .check 0 [] [1],
    .shared (.compute unit (.tuple []))] [0]⟩

theorem repeated_decided : Repeated.description.view [] = .ok decisionView :=
  rfl

/-! ## What a round gives the protocol -/

variable {Message : Type} (read : Reader I Message) (answers : QueryImpl (Asks I) Id)

/-- An end of a round heard, and what follows it: two values below the size, the value that the
round's check gives of the claim and the two, and an end of what follows. -/
theorem roundThen_done {α : Type} {top : Nat} {claim : Val I.carrier}
    {after : Val I.carrier → Val I.carrier →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {ended : α}
    (found : (roundThen top read claim after).advance path = some (.done ended)) :
    ∃ (said drawn : Fin (challengeSize top)) (next : Val I.carrier)
      (rest : Path Message (CoinTypeOf vocabulary) (CoinOf I)),
      passed top claim (.nat said.val) (.nat drawn.val) = some next ∧
        (after next (.tuple [.nat said.val, .nat drawn.val])).advance rest =
          some (.done ended) := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
  · rename_i message
    simp only [roundThen, Hearing.advance] at found
    split at found
    · rcases rest with _ | ⟨_, _⟩ <;> cases found
    · rename_i said reads
      rcases rest with _ | ⟨_ | ⟨type, drawn⟩, rest⟩
      · cases found
      · cases found
      · simp only [Hearing.advance] at found
        split at found
        · rename_i same
          subst same
          cases gives : passed top claim (.nat said.val) (.nat drawn.val) with
          | none =>
            simp only [gives] at found
            rcases rest with _ | ⟨_, _⟩ <;> cases found
          | some next =>
            simp only [gives] at found
            exact ⟨said, drawn, next, rest, gives, found⟩
        · cases found
  · cases found

/-- The detailed interaction of a round hears the round, and then its packet: the transcript,
the value of its check as its output claim, and the empty result of its role. -/
theorem roundDetailed_heard (top : Nat) (claim : Val I.carrier) :
    (roundExport.detailed I read answers [top]).hearing claim =
      roundThen top read claim fun next transcript =>
        .done (.tuple [transcript, next, .tuple [.tuple []]]) :=
  roundRun_heard top read claim

/-- **What the run of a round returns**, at every end that a path reaches: the two values of its
transcript, the value that its check gives of the claim and the two, and the empty result. -/
theorem round_ends {top : Nat} {claim packet : Val I.carrier}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)}
    (reached : ((roundExport.detailed I read answers [top]).hearing claim).advance path =
      some (.done packet)) :
    ∃ said drawn next, passed top claim said drawn = some next ∧
      packet = .tuple [.tuple [said, drawn], next, .tuple [.tuple []]] := by
  rw [roundDetailed_heard] at reached
  obtain ⟨said, drawn, next, rest, gives, ended⟩ := roundThen_done read reached
  rcases rest with _ | ⟨_, _⟩
  · cases ended
    exact ⟨_, _, next, gives, rfl⟩
  · cases ended

/-- **The output claim that a round's decision accepts is the one that its run returned.** -/
theorem round_selects (top : Nat) :
    (roundExport.detailed I read answers [top]).Selects fun _ packet => outputOf packet := by
  intro claim path packet result reached accepted
  obtain ⟨said, drawn, next, gives, rfl⟩ := round_ends read answers reached
  have decided : answeredBy I answers (linkedDecision I Round.linked [top] claim
      (.tuple [said, drawn])) = some result := accepted
  rw [round_decision, passes_answered, gives] at decided
  exact Option.some.inj decided

/-- What the run of a round returns has one result. -/
theorem round_shaped (top : Nat) (claim : Val I.carrier)
    (path : Path Message (CoinTypeOf vocabulary) (CoinOf I)) (packet : Val I.carrier)
    (reached : ((roundExport.detailed I read answers [top]).hearing claim).advance path =
      some (.done packet)) :
    ∃ fields returned kept, packet = .tuple [fields, returned, .tuple kept] ∧ kept.length = 1 := by
  obtain ⟨said, drawn, next, -, rfl⟩ := round_ends read answers reached
  exact ⟨_, _, _, rfl, rfl⟩

/-! ## The loop follows its rounds -/

/-- The round at answers fixed beforehand. -/
abbrev roundAt (top : Nat) : Part I Message (AtKept I Unit) (AtKept I Unit) (AtKept I Unit) :=
  roundExport.detailedAt I read (fixedAnswers Message answers) [top]

/-- The frame of the verifier at the start: its witness and the claim, and to the reader the
claim. -/
def start : Frame I Unit (AtKept I Unit) :=
  ⟨fun claim => [.tuple [], claim.1], fun claim => [claim.1], Prod.snd⟩

variable (count top : Nat)

/-- The part of the loop: the rounds in turn, each at the output claim that the run of the one
before returned. -/
def roundsPart :=
  calledRounds (fun _ => roundAt read answers top) (id : AtKept I Unit → AtKept I Unit) count

/-- **The loop of the protocol follows its rounds**, at a symbolic count of rounds and from any
claim. -/
theorem repeated_loop (claim : AtKept I Unit) :
    FollowsAt (siteOf I read (fixedAnswers Message answers) Repeated.linked [count, top]) start
      (start.looped carriedClaim)
      [.loop (.parameter 0) [(.bool, 1)] [] (.mk [calls] [1])]
      [.loop (.parameter 0) [(.bool, 0)] [] (.mk [decidedCall] [0])]
      (roundsPart read answers count top) (loopNext callFrame callWires callKeep id count)
      (fun frame transcript => [loopWire callWires callFrame callKeep id count frame transcript])
      claim := by
  refine FollowsAt.loop
    (siteOf I read (fixedAnswers Message answers) Repeated.linked [count, top]) start carriedClaim
    ((start.carried carriedClaim).called 1) (.parameter 0) [(.bool, 1)] [(.bool, 0)]
    [calls] [decidedCall] [1] [0] count
    (calledRound fun _ => roundAt read answers top) callFrame callWires
    callKeep id (fun _ _ => True) claim ?_ ?_ rfl rfl rfl rfl trivial ?_ ?_
  · show sized [count, top] [] (Size.parameter 0) = .ok count
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · show sized [count, top] [] (Size.parameter 0) = .ok count
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · intro round held _ _
    exact FollowsAt.linked
      ((siteOf I read (fixedAnswers Message answers) Repeated.linked [count, top]).atRound count
        round)
      (start.carried carriedClaim) Repeated.description 0 [] [] [(holds.linked, [])] []
      [(Round.linked, [])] [count, top] rfl rfl rfl
      0 [.parameter 1] [0, 1] 0 [1] [false, true] .bool (.tuple [challenge 1, challenge 1]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [challenge 1, challenge 1]) [] roundExport []
      [] [top] (fun held => held.2.1) (claim, held) rfl rfl
      (by
        show List.mapM (sized [count, top] [round, count - round - 1]) [Size.parameter 1] =
          .ok [top]
        simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
      rfl rfl rfl rfl rfl
      (Exported.selects_fixed read answers roundExport [top] (round_selects read answers top) held)
      (Exported.settledAt_fixed read answers roundExport [top] held)
      fun path packet reached => round_shaped read answers top held.1 path packet.1
        (Exported.reached_fixed read answers roundExport [top] reached).1
  · intro round held path packet _ _ _
    exact ⟨claimAfter packet, rfl, rfl, rfl, rfl, trivial⟩

/-! ## The protocol follows its part -/

/-- **The part of the protocol**: the rounds, then the last claim accepted where it is true, and
nothing more heard. -/
def repeatedPart :=
  ((roundsPart read answers count top).seq (loopNext callFrame callWires callKeep id count)
    (checkPart fun after => after.1.2.1 = .bool true)).seq
    (fun claim transcript => loopNext callFrame callWires callKeep id count claim transcript.1)
    (valuePart fun _ => givenHearing (some (.tuple [], ())))

/-- The frame after the protocol's part: the frame after the rounds and the output. -/
abbrev repeatedNext (claim : AtKept I Unit) (transcript : (_ × Unit) × AtKept I Unit) :=
  (loopNext callFrame callWires callKeep id count claim transcript.1.1, transcript.2)

/-- **The steps of the protocol follow its part.** -/
theorem repeated_follows (claim : AtKept I Unit) :
    FollowsAt (siteOf I read (fixedAnswers Message answers) Repeated.linked [count, top]) start
      (start.looped carriedClaim).with verifierView.body.steps decisionView.body.steps
      (repeatedPart read answers count top) (repeatedNext count)
      (fun claim transcript =>
        ([loopWire callWires callFrame callKeep id count claim transcript.1.1] ++ []) ++ [])
      claim := by
  have checked : ∀ frame, FollowsAt
      (siteOf I read (fixedAnswers Message answers) Repeated.linked [count, top])
      (start.looped carriedClaim) (start.looped carriedClaim) [.check 0 [] [1]] [.check 0 [] [1]]
      (checkPart fun after => after.1.2.1 = .bool true) (fun frame _ => frame) (fun _ _ => [])
      frame := by
    intro frame
    refine FollowsAt.check _ (start.looped carriedClaim) 0 [] [1] [1]
      (fun after => after.1.2.1 = .bool true) frame ?_
    obtain ⟨⟨given, last, ⟨⟩⟩, sequence⟩ := frame
    refine judges_fixed answers _ ?_
    cases last with
    | bool held =>
      cases held
      · exact ⟨fun judged => (by cases judged), fun held => (by cases held)⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    | _ => exact ⟨fun judged => (by cases judged), fun held => (by cases held)⟩
  have computed : ∀ frame, FollowsAt
      (siteOf I read (fixedAnswers Message answers) Repeated.linked [count, top])
      (start.looped carriedClaim) (start.looped carriedClaim).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => givenHearing (some (.tuple [], ()))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ (start.looped carriedClaim) (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact ((repeated_loop read answers count top claim).seq fun _ _ _ => checked _).seq
    fun _ _ _ => computed _

/-- The root of the protocol: its interaction at what is kept hears in step with its part, the
packet is the rounds' transcripts, the empty tuple and the role's result, and the decision judges
the part's acceptance, with the empty tuple. -/
theorem repeated_root (claim : AtKept I Unit) :
    Hearing.InStep (fun packet transcript =>
        packet = (.tuple [.tuple (([loopWire callWires callFrame callKeep id count claim
            transcript.1.1] ++ []) ++ []), transcript.2.1, .tuple [transcript.2.1]], ()) ∧
        Judges (judgedBy I ((fixedAnswers Message answers).answers packet.2)
            (linkedDecision I Repeated.linked [count, top] claim.1 (wireOf packet.1)))
          ((repeatedPart read answers count top).accepts claim transcript
              (repeatedNext count claim transcript)) transcript.2.1)
      ((repeatedExport.detailedAt I read (fixedAnswers Message answers) [count, top]).hearing claim)
      ((repeatedPart read answers count top).hearing claim) :=
  FollowsAt.exported (exported := repeatedExport) (sizes := [count, top]) repeated_view
    repeated_decided rfl (repeated_follows read answers count top claim) rfl rfl rfl rfl
    (output := fun after => after.2.1) (kept := fun after => [after.2.1]) (fun _ => rfl)
    (fun _ => rfl) rfl (gives := fun after => after.2.1) (fun _ => rfl)

/-- **The protocol agrees with its part**, closed by the empty tuple that its computation
gives: each is inside the other, at every claim. -/
theorem repeated_agree :
    (repeatedExport.interaction I read answers [count, top]).Agree
      ((repeatedPart read answers count top).observed (repeatedNext count) fun after =>
        after.2).unkept :=
  ((Exported.interaction_agree_detailed read answers repeatedExport [count, top]).trans
    (Exported.agree_fixed read answers repeatedExport [count, top])).trans
    (Interaction.agree_of_agreeAt fun claim =>
      (Exported.detailedAt_agreeAt (next := repeatedNext count) (givesAt := fun after => after.2.1)
        (keepsAt := fun _ => ()) (fun _ _ _ => rfl)
        (repeated_root read answers count top (claim, ()))).unkept)

/-! ## The export -/

section Soundness

variable [∀ type, SampleableType (CoinOf I type)]

/-- The export of a round over its detailed interaction: the round's, carried by agreement. -/
noncomputable def roundDetailedEvidence :
    Export (roundExport.detailed I (decode I.carrier) answers [top]) holdsTrue holdsTrue :=
  (roundEvidence answers top).ofInside
    (Exported.interaction_agree_detailed (decode I.carrier) answers roundExport [top]).2

/-- The export of the rounds, from the round's at every round, at the relation that the claim
carried is true. -/
noncomputable def roundsExport :
    Export (roundsPart (decode I.carrier) answers count top) (fun claim => holdsTrue claim.1)
      (fun after (known : Unit) => holdsTrue after.1.2.1 known) :=
  calledRoundsExport (fun _ => roundAt (decode I.carrier) answers top) id count
    (fun _ claim => holdsTrue claim.1)
    (fun _ => Exported.selects_fixed _ _ _ _ (round_selects (decode I.carrier) answers top))
    fun _ => Exported.exportFixed _ _ _ _ (roundDetailedEvidence answers top)

/-- The told check: where it accepts, the last claim is true. -/
noncomputable def checkedExport :
    Export (checkPart (I := I) (Message := Val I.carrier)
        fun after : (AtKept I Unit × AtKept I Unit) × Val I.carrier => after.1.2.1 = .bool true)
      (fun after (known : Unit) => holdsTrue after.1.2.1 known) (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ accepted _ => accepted.1

/-- The computation after the check hears nothing and decides nothing. -/
noncomputable def computedExport :
    Export (valuePart (I := I) (Message := Val I.carrier)
        fun _ : (AtKept I Unit × AtKept I Unit) × Val I.carrier =>
          givenHearing (some (.tuple [], ())))
      (fun _ (_ : Unit) => True) (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ _ _ => trivial

/-- The export of the protocol's part. -/
noncomputable def partExport :
    Export (repeatedPart (decode I.carrier) answers count top) (fun claim => holdsTrue claim.1)
      (fun _ (_ : Unit) => True) :=
  Export.seq _ (Export.seq _ (roundsExport answers count top) checkedExport) computedExport

/-- **The export of the protocol**, from the round's at every round: where the protocol accepts,
its claim is true. -/
noncomputable def repeatedEvidence :
    Export (repeatedExport.interaction I (decode I.carrier) answers [count, top]) holdsTrue
      (fun _ (_ : Unit) => True) :=
  ((partExport answers count top).observed (repeatedNext count) (fun after => after.2)
    (fun _ (_ : Unit) => True) (fun _ known => known) fun _ _ _ => trivial).unkept.ofInside
    (repeated_agree (decode I.carrier) answers count top).1

/-- **The error of the protocol is at most the round's**, one in the size: a round starts by
hearing, so a position is charged the error of its own round alone. -/
theorem repeatedEvidence_error_le (claim : Val I.carrier)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) :
    (repeatedEvidence answers count top).error claim path ≤
      1 / (challengeSize top : ENNReal) := by
  have rounds : ∀ claim path, (roundsExport answers count top).error claim path ≤
      1 / (challengeSize top : ENNReal) :=
    calledRoundsExport_error_le _ id count (fun _ claim => holdsTrue claim.1) _ _ _
      (fun _ _ _ => le_rfl)
      fun _ claim => by rw [Exported.hearing_fixed, roundDetailed_heard]; rfl
  have checked : ∀ claim path, (Export.seq (loopNext callFrame callWires callKeep id count)
      (roundsExport answers count top) checkedExport).error claim path ≤
      1 / (challengeSize top : ENNReal) :=
    fun claim path => le_trans (Export.seq_error_le (roundsExport answers count top)
      checkedExport rounds (fun _ _ => le_of_eq rfl) claim path) (le_of_eq (add_zero _))
  exact le_trans (Export.seq_error_le
    (output := fun claim transcript =>
      loopNext callFrame callWires callKeep id count claim transcript.1)
    _ computedExport checked (fun _ _ => le_of_eq rfl) (claim, ()) path) (le_of_eq (add_zero _))

end Soundness

/-! ## The tally of the protocol

A tally of the protocol at a symbolic count of rounds is the round's, a value heard and a coin
drawn, folded over the rounds. The bounds of the hearing are read off it. -/

section Tally

variable {S : Type} (tally : Tally S)

/-- The tally of a round: a value heard and a coin drawn, each below the size. -/
theorem round_tally (before : S) :
    Round.linked.tally tally [top] before = (tally.hear (.bounded (challengeSize top)) before).bind
      (tally.draw (.bounded (challengeSize top))) := by
  have quiet : ([(passes.linked, ([] : List Size))].map
      (·.1.signature.interface.keys.isEmpty))[0]? = some true := by decide +kernel
  have typed : Ty.eval [top] [] [] (challenge 0) = .bounded (challengeSize top) := rfl
  rw [Round.linked, ResolvedDescription.tally_of_view tally round_view ⟨Nat.zero_le _, rfl⟩]
  simp only [LocalBlock.steps, Local.tallies, Local.tally, List.drop_zero, List.map_nil, typed,
    quiet, ↓reduceIte, Option.bind_eq_bind, Option.bind_fun_some]

/-- **The tally of the protocol**: the round's, over the rounds. -/
theorem repeated_tally (before : S) :
    Repeated.linked.tally tally [count, top] before =
      (List.range count).foldlM (fun before _ => Round.linked.tally tally [top] before) before := by
  have counted : Size.at? [count, top] [] (Size.parameter 0) = some count := by
    simp [Size.at?, Size.wellScoped_parameter, Size.eval_parameter]
  have sized : ∀ round, [Size.parameter 1].mapM
      (Size.at? [count, top] [round, count - round - 1]) = some [top] := by
    intro round
    simp [Size.at?, Size.wellScoped_parameter, Size.eval_parameter]
  have played : groupBelow Repeated.description.signature.verifiers [0, 1] =
      Round.linked.source.signature.verifiers := by decide
  rw [Repeated.linked, ResolvedDescription.tally_of_view tally repeated_view ⟨Nat.zero_le _, rfl⟩]
  simp only [verifierView, LocalBlock.steps, calls, Local.tallies, Local.tally, List.drop_zero,
    List.take_zero, counted, sized, childTallies, List.getElem?_cons_zero, List.mapM_nil,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.nil_append, played, ↓reduceIte,
    Option.bind_fun_some]

end Tally

/-- The blocks: as many as rounds, since a round hears before it draws. -/
theorem blocks_tally : ∃ last, blocksOf last = count ∧
    Repeated.linked.tally blockTally [count, top] (0, false) = some last := by
  refine ⟨if count = 0 then (0, false) else (count - 1, true),
    by cases count <;> simp [blocksOf], ?_⟩
  rw [repeated_tally]
  refine foldlM_along (fun round => if round = 0 then (0, false) else (round - 1, true)) ?_ count
  intro round
  cases round <;> simp [round_tally, blockTally]

/-- The coins: one to a block, below the size. -/
theorem coins_tally {ok : GroundTy → Bool} (fits : ok (.bounded (challengeSize top)) = true) :
    (Repeated.linked.tally (coinTally ok 1) [count, top] 0).isSome := by
  have folded := foldlM_along
    (fold := fun before _ => Round.linked.tally (coinTally ok 1) [top] before)
    (fun round => if round = 0 then 0 else 1)
    (fun round => by simp [round_tally, coinTally, fits]) count
  rw [repeated_tally, show (0 : Nat) = if (0 : Nat) = 0 then 0 else 1 from rfl, folded]
  rfl

/-- The demand of coins: a run a round, each of one coin below the size. -/
theorem demand_tally : (Repeated.linked.tally demandTally [count, top] {}).map Demand.close =
    some { each := if count = 0 then [] else [(.bounded (challengeSize top), 1)],
           widest := if count = 0 then 0 else 1, runs := count } := by
  have folded := foldlM_along
    (fold := fun before _ => Round.linked.tally demandTally [top] before)
    (fun
      | 0 => {}
      | round + 1 =>
        { current := [(.bounded (challengeSize top), 1)],
          each := if round = 0 then [] else [(.bounded (challengeSize top), 1)],
          widest := if round = 0 then 0 else 1, runs := round })
    (fun round => by
      rcases round with _ | _ | round <;>
        simp [round_tally, demandTally, Demand.close, Demand.draw, CoinCount.add,
          CoinCount.join, CoinCount.raise, CoinCount.total, GroundTy.same_self]) count
  rw [repeated_tally]
  refine (congrArg (Option.map Demand.close) folded).trans ?_
  rcases count with _ | _ | count <;>
    simp [Demand.close, CoinCount.join, CoinCount.raise, CoinCount.total, GroundTy.same_self]

/-- The types heard: naturals below the size alone. -/
theorem types_tally {test : GroundTy → Bool} (passes : test (.bounded (challengeSize top)) = true) :
    (Repeated.linked.tally (typeTally test) [count, top] ()).isSome := by
  rw [repeated_tally, foldlM_along (fun _ => ())
    (fun round => by simp [round_tally, typeTally, passes]) count]
  rfl

/-! ## The shape of the hearing -/

/-- At a round or more the protocol's part hears a value first: the first round's. -/
theorem repeatedPart_hears (claim : AtKept I Unit) :
    ∃ next, (repeatedPart read answers (count + 1) top).hearing claim = .hear next := by
  unfold repeatedPart roundsPart
  rw [calledRounds_eq]
  dsimp only [calledInFrame, Interaction.seq, Interaction.inFrame, Interaction.iterate]
  rw [Exported.hearing_fixed, roundDetailed_heard]
  exact ⟨_, rfl⟩

/-- **At a round or more the protocol hears a value first**: the first round's. -/
theorem repeated_hears (claim : Val I.carrier) :
    ∃ next, (repeatedExport.interaction I read answers [count + 1, top]).hearing claim =
      .hear next := by
  have hears : ∀ {Ended : Type} {related : Val I.carrier → Ended → Prop}
      {hearing : Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)}
      {part : Hearing Message (CoinTypeOf vocabulary) (CoinOf I) Ended} {next},
      Hearing.InStep related hearing part → part = .hear next →
      ∃ next, hearing = .hear next := by
    rintro _ related hearing part next inStep rfl
    cases inStep with
    | hear _ => exact ⟨_, rfl⟩
  obtain ⟨heard, shape⟩ := repeatedPart_hears read answers count top (claim, ())
  have inStep := (repeated_agree read answers (count + 1) top).1 claim
  unfold Interaction.InsideAt at inStep
  rw [Interaction.unkept_hearing] at inStep
  exact hears inStep shape

end

end QuodSchemes.RepeatedRound.Loop
