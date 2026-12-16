module

public import QuodSchemes.RepeatedRound.Protocol
public import Demonstrandum.Source.Follows.CallLoop
public import Demonstrandum.Source.Follows.Steps
public import Demonstrandum.Source.Follows.Root
import Demonstrandum.Semantics.Types.Size

/-!
# A round repeated: the loop through its rounds

The protocol's public verifier runs a loop of calls of the round, each at the claim that the
loop carries, and then keeps the last claim; its decision reads the sequence of the rounds'
transcripts, decides each round at the claim carried, and checks that the last claim is true.

This module composes the protocol from its round by the rules of what a run follows, at a
symbolic count of rounds and with no law of the unit:

- what a round gives to a caller: the output claim that it accepts is the one of its packet
  (`round_selects`) and its packet has the shape of a call's (`round_shaped`);
- the loop follows the rounds of the round called, by the rule of a loop at the rule of a linked
  call (`repeated_loop`), and the protocol follows its part, the rounds, the told check of the
  last claim and the empty tuple (`repeated_follows`, `repeatedPart`);
- the root: the protocol's interaction agrees with its part (`repeated_root`,
  `repeated_agree`).

The records of the protocol are those of the round, carried across the loop and the root: its
export, with the error of a round (`repeatedEvidence`, `repeatedEvidence_error_le`), and its
record of completeness with no error (`repeatedComplete`), whose prover says a round's value
(`repeatedComplete_says`). The protocol has at most as many blocks as rounds
(`repeated_blocks`) and hears a value first at a round or more (`repeated_hears`).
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

theorem repeated_view : repeated.view [1] = .ok verifierView :=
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

theorem repeated_decided : repeated.view [] = .ok decisionView :=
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
  have decided : answeredBy I answers (linkedDecision I roundLinked [top] claim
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

/-- The frame of the verifier at the start: its witness and the claim, and to the reader the
claim. -/
def start : Frame I (Val I.carrier) := ⟨fun claim => [.tuple [], claim], fun claim => [claim]⟩

variable (count top : Nat)

/-- The part of the loop: the rounds in turn, each at the output claim that the run of the one
before returned. -/
def roundsPart :=
  calledRounds (fun _ => roundExport.detailed I read answers [top])
    (id : Val I.carrier → Val I.carrier) count

/-- **The loop of the protocol follows its rounds**, at a symbolic count of rounds and from any
claim. -/
theorem repeated_loop (claim : Val I.carrier) :
    FollowsAt (siteOf I read answers repeatedLinked [count, top]) start
      (start.looped carriedClaim)
      [.loop (.parameter 0) [(.bool, 1)] [] (.mk [calls] [1])]
      [.loop (.parameter 0) [(.bool, 0)] [] (.mk [decidedCall] [0])]
      (roundsPart read answers count top) (loopNext callFrame callWires callKeep id count)
      (fun frame transcript => [loopWire callWires callFrame callKeep id count frame transcript])
      claim := by
  refine FollowsAt.loop (siteOf I read answers repeatedLinked [count, top]) start carriedClaim
    ((start.carried carriedClaim).called 1) (.parameter 0) [(.bool, 1)] [(.bool, 0)]
    [calls] [decidedCall] [1] [0] count
    (calledRound fun _ => roundExport.detailed I read answers [top]) callFrame callWires
    callKeep id (fun _ _ => True) claim ?_ ?_ rfl rfl rfl trivial ?_ ?_
  · show sized [count, top, 0, 1] [] (Size.parameter 0) = .ok count
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · show sized [count, top] [] (Size.parameter 0) = .ok count
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · intro round held _ _
    exact FollowsAt.linked
      ((siteOf I read answers repeatedLinked [count, top]).atRound count round)
      (start.carried carriedClaim) repeated 0 [] [] [(.mk holds 0 [] [] [] [], [])] []
      [(roundLinked, [])] [count, top] rfl rfl (Nat.zero_le _)
      0 [.parameter 1] [0, 1] 0 [1] [false, true] .bool (.tuple [challenge 1, challenge 1]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [challenge 1, challenge 1]) [] roundExport []
      [] [top] (fun held => held.2) (claim, held) rfl rfl
      (by
        show List.mapM (sized [count, top, 0, 1] [round, count - round - 1])
          [Size.parameter 1, Size.parameter (2 + 0), Size.parameter (2 + 1)] = .ok [top, 0, 1]
        simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
        rfl)
      (by
        show List.mapM (sized [count, top] [round, count - round - 1]) [Size.parameter 1] =
          .ok [top]
        simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
      rfl rfl rfl (round_selects read answers top)
      fun path packet reached => round_shaped read answers top held path packet reached
  · intro round held path packet _ _ _
    exact ⟨outputOf packet, rfl, rfl, rfl, trivial⟩

/-! ## The protocol follows its part -/

/-- **The part of the protocol**: the rounds, then the last claim accepted where it is true, and
nothing more heard. -/
def repeatedPart :=
  ((roundsPart read answers count top).seq (loopNext callFrame callWires callKeep id count)
    (checkPart fun after => after.1.2 = .bool true)).seq
    (fun claim transcript => loopNext callFrame callWires callKeep id count claim transcript.1)
    (valuePart fun _ => givenHearing (some (.tuple [])))

/-- The frame after the protocol's part: the frame after the rounds and the output. -/
abbrev repeatedNext (claim : Val I.carrier) (transcript : (_ × Unit) × Val I.carrier) :=
  (loopNext callFrame callWires callKeep id count claim transcript.1.1, transcript.2)

/-- **The steps of the protocol follow its part.** -/
theorem repeated_follows (claim : Val I.carrier) :
    FollowsAt (siteOf I read answers repeatedLinked [count, top]) start
      (start.looped carriedClaim).with verifierView.body.steps decisionView.body.steps
      (repeatedPart read answers count top) (repeatedNext count)
      (fun claim transcript =>
        ([loopWire callWires callFrame callKeep id count claim transcript.1.1] ++ []) ++ [])
      claim := by
  have checked : ∀ frame, FollowsAt (siteOf I read answers repeatedLinked [count, top])
      (start.looped carriedClaim) (start.looped carriedClaim) [.check 0 [] [1]] [.check 0 [] [1]]
      (checkPart fun after => after.1.2 = .bool true) (fun frame _ => frame) (fun _ _ => [])
      frame := by
    intro frame
    refine FollowsAt.check _ (start.looped carriedClaim) 0 [] [1] [1]
      (fun after => after.1.2 = .bool true) frame ?_
    obtain ⟨⟨given, last⟩, sequence⟩ := frame
    cases last with
    | bool held =>
      cases held
      · exact ⟨fun judged => (by cases judged), fun held => (by cases held)⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    | _ => exact ⟨fun judged => (by cases judged), fun held => (by cases held)⟩
  have computed : ∀ frame, FollowsAt (siteOf I read answers repeatedLinked [count, top])
      (start.looped carriedClaim) (start.looped carriedClaim).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => givenHearing (some (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ (start.looped carriedClaim) (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact ((repeated_loop read answers count top claim).seq fun _ _ _ => checked _).seq
    fun _ _ _ => computed _

/-- The root of the protocol: its detailed interaction hears in step with its part, the packet
is the rounds' transcripts, the empty tuple and the role's result, and the decision accepts
where the part accepts, with the empty tuple. -/
theorem repeated_root (claim : Val I.carrier) :
    Hearing.InStep (fun packet transcript =>
        packet = .tuple [.tuple (([loopWire callWires callFrame callKeep id count claim
            transcript.1.1] ++ []) ++ []), transcript.2, .tuple [transcript.2]] ∧
        ∀ result, (repeatedExport.detailed I read answers [count, top]).accepts claim packet
            result ↔
          (repeatedPart read answers count top).accepts claim transcript
              (repeatedNext count claim transcript) ∧ result = transcript.2)
      ((repeatedExport.detailed I read answers [count, top]).hearing claim)
      ((repeatedPart read answers count top).hearing claim) :=
  FollowsAt.exported (exported := repeatedExport) (sizes := [count, top]) repeated_view
    repeated_decided rfl (repeated_follows read answers count top claim) rfl rfl rfl
    (output := fun after => after.2) (kept := fun after => [after.2]) (fun _ => rfl)
    (fun _ => rfl) rfl (gives := fun after => after.2) (fun _ => rfl)

/-- **The protocol agrees with its part**, closed by the empty tuple that its computation
gives: each is inside the other, at every claim and with no law of the unit. -/
theorem repeated_agree :
    (repeatedExport.interaction I read answers [count, top]).Agree
      ((repeatedPart read answers count top).observed (repeatedNext count) fun after =>
        after.2) :=
  (Exported.interaction_agree_detailed read answers repeatedExport [count, top]).trans
    (Interaction.agree_of_agreeAt fun claim =>
      Exported.detailed_agreeAt (next := repeatedNext count) (gives := fun after => after.2)
        (repeated_root read answers count top claim))

/-! ## The export -/

section Soundness

variable [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)

/-- The export of a round over its detailed interaction: the round's, carried by agreement. -/
noncomputable def roundDetailedEvidence :
    Export (roundExport.detailed I (decode I.carrier) answers [top]) holdsTrue holdsTrue :=
  (roundEvidence answers same top).ofInside
    (Exported.interaction_agree_detailed (decode I.carrier) answers roundExport [top]).2

/-- The export of the rounds, from the round's at every round, at the relation that the claim
carried is true. -/
noncomputable def roundsExport :
    Export (roundsPart (decode I.carrier) answers count top) holdsTrue
      (fun after (known : Unit) => holdsTrue after.1.2 known) :=
  calledRoundsExport (fun _ => roundExport.detailed I (decode I.carrier) answers [top]) id count
    holdsTrue (fun _ => round_selects (decode I.carrier) answers top)
    fun _ => roundDetailedEvidence answers top same

/-- The told check: where it accepts, the last claim is true. -/
noncomputable def checkedExport :
    Export (checkPart (I := I) (Message := Val I.carrier)
        fun after : (Val I.carrier × Val I.carrier) × Val I.carrier => after.1.2 = .bool true)
      (fun after (known : Unit) => holdsTrue after.1.2 known) (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ accepted _ => accepted.1

/-- The computation after the check hears nothing and decides nothing. -/
noncomputable def computedExport :
    Export (valuePart (I := I) (Message := Val I.carrier)
        fun _ : (Val I.carrier × Val I.carrier) × Val I.carrier =>
          givenHearing (some (.tuple [])))
      (fun _ (_ : Unit) => True) (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ _ _ => trivial

/-- The export of the protocol's part. -/
noncomputable def partExport :
    Export (repeatedPart (decode I.carrier) answers count top) holdsTrue
      (fun _ (_ : Unit) => True) :=
  Export.seq _ (Export.seq _ (roundsExport answers count top same) checkedExport) computedExport

/-- **The export of the protocol**, from the round's at every round: where the protocol accepts,
its claim is true. -/
noncomputable def repeatedEvidence :
    Export (repeatedExport.interaction I (decode I.carrier) answers [count, top]) holdsTrue
      (fun _ (_ : Unit) => True) :=
  ((partExport answers count top same).observed (repeatedNext count) (fun after => after.2)
    (fun _ (_ : Unit) => True) (fun _ known => known) fun _ _ _ => trivial).ofInside
    (repeated_agree (decode I.carrier) answers count top).1

/-- **The error of the protocol is at most the round's**, one in the size: a round starts by
hearing, so a position is charged the error of its own round alone. -/
theorem repeatedEvidence_error_le (claim : Val I.carrier)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) :
    (repeatedEvidence answers count top same).error claim path ≤
      1 / (challengeSize top : ENNReal) := by
  have rounds : ∀ claim path, (roundsExport answers count top same).error claim path ≤
      1 / (challengeSize top : ENNReal) :=
    calledRoundsExport_error_le _ id count holdsTrue _ _ _ (fun _ _ _ => le_rfl)
      fun _ claim => by rw [roundDetailed_heard]; rfl
  have checked : ∀ claim path, (Export.seq (loopNext callFrame callWires callKeep id count)
      (roundsExport answers count top same) checkedExport).error claim path ≤
      1 / (challengeSize top : ENNReal) :=
    fun claim path => le_trans (Export.seq_error_le (roundsExport answers count top same)
      checkedExport rounds (fun _ _ => le_of_eq rfl) claim path) (le_of_eq (add_zero _))
  exact le_trans (Export.seq_error_le
    (output := fun claim transcript =>
      loopNext callFrame callWires callKeep id count claim transcript.1)
    _ computedExport checked (fun _ _ => le_of_eq rfl) claim path) (le_of_eq (add_zero _))

end Soundness

/-! ## The record of completeness -/

section Completeness

variable [∀ type, SampleableType (CoinOf I type)]

/-- The record of a round over its detailed interaction, read by the output claim of its
packet: the round's, carried by agreement. -/
noncomputable def roundDetailedComplete :
    Complete (roundExport.detailed I (decode I.carrier) answers [top])
      (fun _ packet => outputOf packet) (holdsWith top) (holdsWith top) 0 :=
  Complete.ofInsideSelects
    (Exported.interaction_agree_detailed (decode I.carrier) answers roundExport [top]).1
    (roundComplete answers top) (round_selects (decode I.carrier) answers top)

/-- The record of the rounds, from the round's at every round, with no error. -/
noncomputable def roundsComplete :
    Complete (roundsPart (decode I.carrier) answers count top)
      (loopNext callFrame callWires callKeep id count) (holdsWith top)
      (fun after known => holdsWith top after.1.2 known) 0 :=
  (calledRoundsComplete (fun _ => roundExport.detailed I (decode I.carrier) answers [top]) id
    count (holdsWith top) (fun _ => round_selects (decode I.carrier) answers top)
    fun _ _ => roundDetailedComplete answers top).mono (by simp)

/-- The told check passes where the last claim is true. -/
noncomputable def checkedComplete :
    Complete (checkPart (I := I) (Message := Val I.carrier)
        fun after : (Val I.carrier × Val I.carrier) × Val I.carrier => after.1.2 = .bool true)
      (fun frame _ => frame) (fun after known => holdsWith top after.1.2 known)
      (fun _ (_ : Unit) => True) 0 :=
  Complete.ofDone (fun _ => ()) (fun _ => rfl) (fun _ _ => ())
    fun _ _ related => ⟨⟨related, rfl⟩, trivial⟩

/-- The computation after the check passes. -/
noncomputable def computedComplete :
    Complete (valuePart (I := I) (Message := Val I.carrier)
        fun _ : (Val I.carrier × Val I.carrier) × Val I.carrier =>
          givenHearing (some (.tuple [])))
      (fun frame value => (frame, value)) (fun _ (_ : Unit) => True)
      (fun _ (_ : Unit) => True) 0 :=
  Complete.ofDone (fun _ => .tuple []) (fun _ => rfl) (fun _ _ => ())
    fun _ _ _ => ⟨rfl, trivial⟩

/-- The record of the protocol's part, with no error. -/
noncomputable def partComplete :
    Complete (repeatedPart (decode I.carrier) answers count top) (repeatedNext count)
      (holdsWith top) (fun _ (_ : Unit) => True) 0 :=
  (((roundsComplete answers count top).seq (checkedComplete top)).seq computedComplete).mono
    (by simp)

/-- **The record of completeness of the protocol**, from the round's at every round, with no
error and no law of the unit: at a true claim and a value below the size, the honest run passes,
its output read by the protocol's own output function. -/
noncomputable def repeatedComplete :
    Complete (repeatedExport.interaction I (decode I.carrier) answers [count, top])
      (repeatedExport.output answers [count, top]) (holdsWith top) (fun _ (_ : Unit) => True) 0 :=
  ((partComplete answers count top).observed (fun after => after.2) (fun _ (_ : Unit) => True)
    (fun known => known) fun _ _ _ => trivial).ofInsideSelects
    (repeated_agree (decode I.carrier) answers count top).2
    (Exported.output_fixes (decode I.carrier) answers repeatedExport [count, top]).selects

/-- Every value that the prover of the rounds says is a natural below the size: a round's
value. -/
theorem roundsComplete_says (claim : Val I.carrier) (known : Fin (challengeSize top))
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (message : Val I.carrier)
    (said : (roundsComplete answers count top).speak claim known path = some message) :
    ∃ value : Fin (challengeSize top), message = .nat value.val :=
  calledRoundsComplete_speak
    (good := fun message => ∃ value : Fin (challengeSize top), message = .nat value.val)
    (fun _ => roundExport.detailed I (decode I.carrier) answers [top]) id count (holdsWith top)
    (fun _ => round_selects (decode I.carrier) answers top)
    (fun _ _ => roundDetailedComplete answers top)
    (fun _ _ _ value path message spoken => by
      cases path with
      | nil => exact ⟨value, (Option.some.inj spoken).symm⟩
      | cons _ _ => cases spoken)
    claim known path message said

/-- **Every value that the protocol's prover says is a natural below the size**: a round's
value. -/
theorem repeatedComplete_says (claim : Val I.carrier) (known : Fin (challengeSize top))
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (message : Val I.carrier)
    (said : (repeatedComplete answers count top).speak claim known path = some message) :
    ∃ value : Fin (challengeSize top), message = .nat value.val :=
  Complete.speak_seq
    (former := (roundsComplete answers count top).seq (checkedComplete top))
    (latter := computedComplete)
    (Complete.speak_seq (former := roundsComplete answers count top)
      (latter := checkedComplete top) (roundsComplete_says answers count top)
      (fun _ _ _ _ spoken => (by cases spoken)))
    (fun _ _ _ _ spoken => (by cases spoken)) claim known path message said

end Completeness

/-! ## The shape of the hearing -/

/-- **The protocol has at most as many blocks as rounds**: a round hears before it draws, and
draws in one block. -/
theorem repeated_blocks (claim : Val I.carrier) :
    ((repeatedExport.interaction I read answers [count, top]).hearing claim).blocksAtMost
      count := by
  refine ((repeated_agree read answers count top).1 claim).blocksAtMost ?_
  have rounds := calledRounds_blocksAtMost (blocks := 1)
    (fun _ => roundExport.detailed I read answers [top]) (id : Val I.carrier → Val I.carrier)
    count (fun _ start => by rw [roundDetailed_heard]; exact roundThen_blocks top _ start _)
  rw [Nat.mul_one] at rounds
  have checked : ∀ frame, ((checkPart (I := I) (Message := Message)
      fun after : (Val I.carrier × Val I.carrier) × Val I.carrier =>
        after.1.2 = .bool true).hearing frame).blocksAtMost 0 := fun _ => trivial
  have computed : ∀ frame, ((valuePart (I := I) (Message := Message)
      fun _ : (Val I.carrier × Val I.carrier) × Val I.carrier =>
        givenHearing (some (.tuple []))).hearing frame).blocksAtMost 0 := fun _ => trivial
  exact Interaction.seq_blocksAtMost (former := count) (latter := 0)
    (output := fun claim transcript =>
      loopNext callFrame callWires callKeep id count claim transcript.1)
    (Interaction.seq_blocksAtMost (former := count) (latter := 0)
      (output := loopNext callFrame callWires callKeep id count) rounds checked) computed claim

/-- At a round or more the protocol's part hears a value first: the first round's. -/
theorem repeatedPart_hears (claim : Val I.carrier) :
    ∃ next, (repeatedPart read answers (count + 1) top).hearing claim = .hear next := by
  unfold repeatedPart roundsPart
  rw [calledRounds_eq]
  dsimp only [calledInFrame, Interaction.seq, Interaction.inFrame, Interaction.iterate]
  rw [roundDetailed_heard]
  exact ⟨_, rfl⟩

/-- **At a round or more the protocol hears a value first**: the first round's. -/
theorem repeated_hears (claim : Val I.carrier) :
    ∃ next, (repeatedExport.interaction I read answers [count + 1, top]).hearing claim =
      .hear next := by
  have inStep := (repeated_agree read answers (count + 1) top).1 claim
  obtain ⟨heard, shape⟩ := repeatedPart_hears read answers count top claim
  unfold Interaction.InsideAt at inStep
  change Hearing.InStep _ _ ((repeatedPart read answers (count + 1) top).hearing claim)
    at inStep
  rw [shape] at inStep
  generalize (repeatedExport.interaction I read answers [count + 1, top]).hearing claim =
    hearing at inStep ⊢
  cases inStep with
  | hear _ => exact ⟨_, rfl⟩

end

end QuodSchemes.RepeatedRound.Loop
