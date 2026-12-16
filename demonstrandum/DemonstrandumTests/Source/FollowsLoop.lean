module

import Demonstrandum.Source.Follows.CallLoop
import Demonstrandum.Bridge.Coins
import DemonstrandumTests.Source.Follows

/-!
A loop that follows the rounds of its body, on a description written by hand.

A parent calls a child a round after another, as many rounds as a natural, each at the output
claim that the run of the one before returned and at the size that is the count of the rounds
done. The child is a variable. What the rule asks of it is given at the rounds below the count
alone, and what it asks of a claim is given at the claims of an invariant alone, which the
output claims that the child's run returns keep; so the loop follows its rounds from any claim
of the invariant, at a symbolic count.

The records of the theory cross the loop and the parent's root: an export and a record of
completeness of the child's detailed interaction at every round, as variables, give the same
two records of the parent's own detailed interaction, at the child's relation, so a parent gives
a parent of its own what it asked of its child.

The parent is then taken at the child in hand, and its decisions are computed at counts of
rounds. Controls, at a place that is not a linked description's: a loop does not follow its
rounds where it carries a value that the group does not hold, or where its body yields one.
-/

namespace DemonstrandumTests.Source.FollowsLoop

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources OracleSpec OracleComp
open DemonstrandumTests.Source.Follows

/-- A parent whose verifier calls its child a round after another, as many rounds as its own
natural, each round at the output claim of the one before and at the size that is the count of
the rounds done; its output claim is the last. -/
def looped : Description :=
  described [proverBit, verifier] .bool
    (.tuple [.sequence (.tuple [.tuple [.bool, .bool]]) (.parameter 0)])
    [.loop (.parameter 0) [⟨.everyone, .bool, 2⟩] []
        (.mk [.invoke 0 [.index 0] [0, 1] 0 [2, 1] .bool [unit, unit] (.tuple [.bool, .bool])]
          [2]),
      .shared (.compute unit (.tuple []))] [2, 0, 0]
    (naturals := 1) (protocols := [guarded.signature]) (output := .bool)

/-- The parent linked with a child, with one natural of its instance, which is the child's. -/
def loopedWith (child : ResolvedDescription) : ResolvedDescription :=
  .mk looped 1 [] [] [] [] [(child, [.parameter 0])]

/-- The call of the child in the verifier's loop. -/
def loopedCall : Local :=
  .invoke 0 [.index 0] [0, 1] 0 [1] [false, true] .bool (.tuple [.bool, .bool]) [unit]

/-- The call of the child in the reader's loop. -/
def loopedShown : Local :=
  .invoke 0 [.index 0] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) []

def loopedView : View := ⟨[unit, .bool], .mk
  [.loop (.parameter 0) [(.bool, 1)] [] (.mk [loopedCall] [1]),
    .shared (.compute unit (.tuple []))] [2, 0]⟩

def loopedReader : View := ⟨[.bool], .mk
  [.loop (.parameter 0) [(.bool, 0)] [] (.mk [loopedShown] [0]),
    .shared (.compute unit (.tuple []))] [2]⟩

theorem looped_view : looped.view [1] = .ok loopedView := rfl

theorem looped_reader : looped.view [] = .ok loopedReader := rfl

variable {Message : Type} (read : Reader I Message) (instanced own : Nat)
  (child : Exported vocabulary)
  (signed : child.description.source.signature = guarded.signature)

/-- The child at the size of a round. -/
abbrev childAt (round : Nat) : Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier) :=
  child.detailed I read noAnswers [instanced, round]

/-- The part of the loop, of any child: the rounds of the child in turn, each at the output
claim that the run of the one before returned. -/
def loopedRounds :=
  calledRounds (childAt read instanced child) (id : Val I.carrier → Val I.carrier) own

/-! ## The loop, with the child a variable -/

section Opaque

variable (good : Val I.carrier → Prop)

/-- What the loop asks of its child, at the rounds below the count alone: that the output claim
accepted is the one that its run returned; and at a claim of the invariant alone, that one
result is returned and that the output claim returned is of the invariant. -/
def FitsRounds : Prop :=
  ∀ round, round < own →
    ((child.detailed I read noAnswers [instanced, round]).Selects fun _ packet =>
      outputOf packet) ∧
    ∀ claim, good claim → ∀ path packet,
      ((child.detailed I read noAnswers [instanced, round]).hearing claim).advance path =
        some (.done packet) →
      (∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧ kept.length = 1) ∧
        good (outputOf packet)

include signed in
/-- **The loop of the parent follows the rounds of its child**, the child a variable, at a
symbolic count of rounds and from any claim of the invariant. -/
theorem looped_loop (fits : FitsRounds read instanced own child good) (claim : Val I.carrier)
    (starts : good claim) :
    FollowsAt (siteOf I read noAnswers (loopedWith child.description) [instanced, own]) start
      (start.looped carriedClaim)
      [.loop (.parameter 0) [(.bool, 1)] [] (.mk [loopedCall] [1])]
      [.loop (.parameter 0) [(.bool, 0)] [] (.mk [loopedShown] [0])]
      (loopedRounds read instanced own child) (loopNext callFrame callWires callKeep id own)
      (fun frame transcript => [loopWire callWires callFrame callKeep id own frame transcript])
      claim := by
  have indexLive : (Size.index 0).wellScoped 3 2 = true := by decide
  have indexShown : (Size.index 0).wellScoped 1 2 = true := by decide
  refine FollowsAt.loop
    (siteOf I read noAnswers (loopedWith child.description) [instanced, own]) start carriedClaim
    ((start.carried carriedClaim).called 1) (.parameter 0) [(.bool, 1)] [(.bool, 0)]
    [loopedCall] [loopedShown] [1] [0] own (calledRound (childAt read instanced child))
    callFrame callWires callKeep id (fun _ held => good held) claim ?_ ?_ rfl rfl rfl starts ?_ ?_
  · show sized [own, 0, 1] [] (Size.parameter 0) = .ok own
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · show sized [own] [] (Size.parameter 0) = .ok own
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · intro round held below invariant
    exact FollowsAt.linked
      ((siteOf I read noAnswers (loopedWith child.description) [instanced, own]).atRound own
        round)
      (start.carried carriedClaim) looped 1 [] [] [] [] [(child.description, [.parameter 0])]
      [instanced, own] rfl rfl (by simp)
      0 [.index 0] [0, 1] 0 [1] [false, true] .bool (.tuple [.bool, .bool]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] child [.parameter 0]
      [instanced] [round] (fun held => held.2) (claim, held) rfl (sized_parameters [instanced])
      (by
        rw [signed]
        show List.mapM (sized [own, 0, 1] [round, own - round - 1])
          [Size.index 0, Size.parameter (1 + 0), Size.parameter (1 + 1)] = .ok [round, 0, 1]
        simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter, Size.eval_index, indexLive]
        rfl)
      (by
        show List.mapM (sized [own] [round, own - round - 1]) [Size.index 0] = .ok [round]
        simp [sized_eq, Size.eval_index, indexShown])
      (by rw [signed]; rfl) (by rw [signed]; rfl) rfl (fits round below).1
      fun path packet reached => ((fits round below).2 held invariant path packet reached).1
  · intro round held path packet below invariant reached
    exact ⟨outputOf packet, rfl, rfl, rfl,
      ((fits round below).2 held invariant path packet reached).2⟩

/-- The part of the parent, of any child: the rounds, and nothing more. -/
def loopedPart :=
  (loopedRounds read instanced own child).seq (loopNext callFrame callWires callKeep id own)
    (valuePart fun _ => givenHearing (some (.tuple [])))

include signed in
/-- **The steps of the parent follow its part**, the child a variable. -/
theorem looped_follows (fits : FitsRounds read instanced own child good) (claim : Val I.carrier)
    (starts : good claim) :
    FollowsAt (siteOf I read noAnswers (loopedWith child.description) [instanced, own]) start
      (start.looped carriedClaim).with loopedView.body.steps loopedReader.body.steps
      (loopedPart read instanced own child)
      (fun claim transcript =>
        (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
      (fun claim transcript =>
        [loopWire callWires callFrame callKeep id own claim transcript.1] ++ []) claim := by
  have computed : ∀ frame, FollowsAt
      (siteOf I read noAnswers (loopedWith child.description) [instanced, own])
      (start.looped carriedClaim) (start.looped carriedClaim).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => givenHearing (some (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ (start.looped carriedClaim) (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact (looped_loop read instanced own child signed good fits claim starts).seq
    fun _ _ _ => computed _

include signed in
/-- The root of the parent, the child a variable: its detailed interaction hears in step with
its part, the packet is the rounds' callWires, the last claim and the role's result, and the
decision accepts where the part accepts, with the last claim. -/
theorem looped_root (fits : FitsRounds read instanced own child good)
    (supported : Supported vocabulary (loopedWith child.description)) (claim : Val I.carrier)
    (starts : good claim) :
    Hearing.InStep (fun packet transcript =>
        packet = .tuple [.tuple
            ([loopWire callWires callFrame callKeep id own claim transcript.1] ++ []),
          (loopNext callFrame callWires callKeep id own claim transcript.1).1.2,
          .tuple [transcript.2]] ∧
        ∀ result, (Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
            [instanced, own]).accepts claim packet result ↔
          (loopedPart read instanced own child).accepts claim transcript
              (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2) ∧
            result = (loopNext callFrame callWires callKeep id own claim transcript.1).1.2)
      ((Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
        [instanced, own]).hearing claim)
      ((loopedPart read instanced own child).hearing claim) :=
  FollowsAt.exported
    (exported := ⟨loopedWith child.description, supported⟩) (sizes := [instanced, own])
    looped_view looped_reader rfl
    (looped_follows read instanced own child signed good fits claim starts)
    rfl rfl rfl (output := fun after => after.1.1.2) (kept := fun after => [after.2])
    (fun _ => rfl) (fun _ => rfl) rfl (gives := fun after => after.1.1.2) (fun _ => rfl)

include signed in
/-- **The parent's detailed interaction agrees with the rounds of its child**, the child a
variable and the count of rounds symbolic: it accepts where every round accepts at the output
claim that the run of the one before returned, and its output claim is the last. -/
theorem looped_agrees (fits : FitsRounds read instanced own child good)
    (supported : Supported vocabulary (loopedWith child.description)) (claim : Val I.carrier)
    (starts : good claim) :
    (Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
        [instanced, own]).AgreeAt
      claim ((loopedPart read instanced own child).observed
        (fun claim transcript =>
          (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
        fun after => after.1.1.2) :=
  Exported.detailed_agreeAt
    (next := fun claim (transcript : _ × _) =>
      (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
    (gives := fun after => after.1.1.2)
    (looped_root read instanced own child signed good fits supported claim starts)

end Opaque

/-! ## The records of the parent, from the child's -/

section Records

/-- The sampling of the description: it has no primitive coin type, and its carriers have one
value each. -/
def sampling : Sampling I := ⟨fun _ _ => (inferInstance : SampleableType Unit)⟩

/-- The uniform sampler of every coin type of the description. -/
noncomputable instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf I type) :=
  sampling.uniform type

variable {Witness : Type}
  (related : Val I.carrier → Witness → Prop)
  (selects : ∀ round, (child.detailed I read noAnswers [instanced, round]).Selects
    fun _ packet => outputOf packet)

variable (shaped : ∀ round claim path packet,
    ((child.detailed I read noAnswers [instanced, round]).hearing claim).advance path =
      some (.done packet) →
    ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧ kept.length = 1)
  (supported : Supported vocabulary (loopedWith child.description))

include selects shaped in
/-- A child that gives what the rules ask at every round gives what the loop asks. -/
theorem fitsEvery : FitsRounds read instanced own child fun _ => True :=
  fun round _ => ⟨selects round, fun claim _ path packet reached =>
    ⟨shaped round claim path packet reached, trivial⟩⟩

include signed selects shaped in
/-- The parent's detailed interaction agrees with its part closed, at every claim. -/
theorem looped_agree :
    (Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
        [instanced, own]).Agree
      ((loopedPart read instanced own child).observed
        (fun claim transcript =>
          (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
        fun after => after.1.1.2) :=
  Interaction.agree_of_agreeAt fun claim =>
    looped_agrees read instanced own child signed (fun _ => True)
      (fitsEvery read instanced own child selects shaped) supported claim trivial

include signed selects shaped in
/-- **The output claim that the parent's decision accepts is the one that its run returned**:
the parent gives a parent of its own what it asked of its child. -/
theorem looped_selects :
    (Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
        [instanced, own]).Selects fun _ packet => outputOf packet :=
  Exported.detailed_selects (part := loopedPart read instanced own child)
    (next := fun claim transcript =>
      (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
    (fields := fun claim transcript =>
      [loopWire callWires callFrame callKeep id own claim transcript.1] ++ [])
    (output := fun after => after.1.1.2) (gives := fun after => after.1.1.2)
    (kept := fun after => [after.2])
    (fun claim => looped_root read instanced own child signed (fun _ => True)
      (fitsEvery read instanced own child selects shaped) supported claim trivial)
    fun _ _ _ => rfl

/-- The export of the computation after the rounds: it hears nothing and keeps the frame. -/
noncomputable def computedExport :
    Export (valuePart (I := I) (Message := Message)
        fun _ : (Val I.carrier × Val I.carrier) × Val I.carrier =>
          givenHearing (some (.tuple [])))
      (fun after (witness : Witness) => related after.1.2 witness)
      (fun last (witness : Witness) => related last.1.1.2 witness) :=
  Export.ofAccepts (fun _ _ witness => witness)
    fun frame _ _ output witness _ accepted holds => by
      have same : output = (frame, _) := accepted
      subst same
      exact holds

include signed shaped in
/-- **The export of the parent from the child's export at every round**, at the child's
relation of its claim and of its output claim. -/
noncomputable def loopedExport
    (evidence : ∀ round,
      Export (child.detailed I read noAnswers [instanced, round]) related related) :
    Export (Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
      [instanced, own]) related related :=
  ((Export.seq (loopNext callFrame callWires callKeep id own)
      (calledRoundsExport (childAt read instanced child) id own related selects evidence)
      (computedExport related)).observed
      (fun claim transcript =>
        (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
      (fun after => after.1.1.2) related (fun _ witness => witness)
      fun _ _ holds => holds).ofInside
    (looped_agree read instanced own child signed selects shaped supported).1

/-- **The error of a position of the parent is at most a round's**, where the child's hearing
does not start at a coin. -/
example (evidence : ∀ round,
      Export (child.detailed I read noAnswers [instanced, round]) related related)
    (largest : ENNReal) (below : ∀ round claim path, (evidence round).error claim path ≤ largest)
    (hears : ∀ round claim,
      ((child.detailed I read noAnswers [instanced, round]).hearing claim).atCoin = false)
    (claim : Val I.carrier) (path : Path Message (CoinTypeOf vocabulary) (CoinOf I)) :
    (loopedExport read instanced own child signed related selects shaped supported
      evidence).error claim path ≤ largest :=
  le_trans (Export.seq_error_le
    (calledRoundsExport (childAt read instanced child) id own related selects evidence)
    (computedExport related)
    (calledRoundsExport_error_le (childAt read instanced child) id own related selects evidence
      largest below hears)
    (fun _ _ => le_of_eq rfl) claim path) (le_of_eq (add_zero _))

/-- The record of completeness of the computation after the rounds. -/
noncomputable def computedComplete :
    Complete (valuePart (I := I) (Message := Message)
        fun _ : (Val I.carrier × Val I.carrier) × Val I.carrier =>
          givenHearing (some (.tuple [])))
      (fun frame value => (frame, value))
      (fun after (witness : Witness) => related after.1.2 witness)
      (fun last (witness : Witness) => related last.1.1.2 witness) 0 :=
  Complete.ofDone (fun _ => .tuple []) (fun _ => rfl) (fun _ witness => witness)
    fun _ _ holds => ⟨rfl, holds⟩

include signed shaped in
/-- **The record of completeness of the parent from the child's at every round**: the count of
rounds times the failure of a round, read by the output claim of the parent's packet. -/
noncomputable def loopedComplete {failure : ENNReal}
    (complete : ∀ round, Complete (child.detailed I read noAnswers [instanced, round])
      (fun _ packet => outputOf packet) related related failure) :
    Complete (Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
        [instanced, own]) (fun _ packet => outputOf packet) related related
      (own * failure + 0) :=
  Complete.ofInsideSelects
    (looped_agree read instanced own child signed selects shaped supported).2
    (((calledRoundsComplete (childAt read instanced child) id own related selects
        fun round _ => complete round).seq
      (computedComplete related)).observed (fun after => after.1.1.2) related
        (fun witness => witness) fun _ _ holds => holds)
    (looped_selects read instanced own child signed selects shaped supported)

/-- **What the prover of the rounds says is what a round's prover says**, the child a variable:
a test that every value of a round's prover passes, every value of the rounds' prover passes. -/
example {failure : ENNReal} (passes : Message → Prop)
    (complete : ∀ round, Complete (child.detailed I read noAnswers [instanced, round])
      (fun _ packet => outputOf packet) related related failure)
    (each : ∀ round claim witness path message,
      (complete round).speak claim witness path = some message → passes message)
    (claim : Val I.carrier) (witness : Witness)
    (path : Path Message (CoinTypeOf vocabulary) (CoinOf I)) (message : Message)
    (said : (calledRoundsComplete (childAt read instanced child) id own related selects
      fun round _ => complete round).speak claim witness path = some message) :
    passes message :=
  calledRoundsComplete_speak (childAt read instanced child) id own related selects
    (fun round _ => complete round) (fun round _ => each round) claim witness path message said

end Records

/-- **The rounds have at most the count of rounds times the blocks of the child**, a variable. -/
example (blocks : Nat) (atMost : ∀ round claim,
      ((child.detailed I read noAnswers [instanced, round]).hearing claim).blocksAtMost blocks)
    (claim : Val I.carrier) :
    ((loopedRounds read instanced own child).hearing claim).blocksAtMost (own * blocks) :=
  calledRounds_blocksAtMost (childAt read instanced child) id own atMost claim

/-! ## The parent at the child in hand -/

/-- The child in hand gives what the loop asks, at any count and with no invariant. -/
theorem guarded_fitsRounds :
    FitsRounds read instanced own guardedExport fun _ => True :=
  fun round _ => ⟨(guarded_fits read instanced round).1, fun claim _ path packet reached =>
    ⟨(guarded_fits read instanced round).2 claim path packet reached, trivial⟩⟩

theorem looped_supported : Supported vocabulary (loopedWith guardedLinked) := by
  decide +kernel

example (claim : Val I.carrier) :=
  looped_agrees read instanced own guardedExport rfl (fun _ => True)
    (guarded_fitsRounds read instanced own) looped_supported claim trivial

/-- The decision of the parent linked with the child in hand, at a count of rounds. -/
abbrev rounded (count : Nat) (claim : Val I.carrier) (rounds : List (Val I.carrier)) :
    Option (Val I.carrier) :=
  answeredBy I noAnswers (linkedDecision I (loopedWith guardedLinked) [2, count] claim
    (.tuple [.sequence (rounds.map fun round => .tuple [round]).toArray]))

-- Each round is asked at the output claim of the one before: the first gives whether the claim
-- is its bit, and the second whether that is its bit.
example : rounded 2 (.bool true) [wire false true, wire true true] = some (.bool true) := rfl
example : rounded 2 (.bool true) [wire false true, wire true false] = some (.bool false) := rfl
-- The first round gives false, which the second refuses.
example : rounded 2 (.bool true) [wire true false, wire true true] = none := rfl
-- No round: the claim is the output claim.
example : rounded 0 (.bool false) [] = some (.bool false) := rfl
-- Fewer rounds on the wire than the count.
example : rounded 3 (.bool true) [wire false true, wire true true] = none := rfl

/-! ## Controls of what the rule of a loop asks -/

/-- A round that hears nothing and keeps its claim. -/
def idle : Nat → Part I Message (Val I.carrier × Val I.carrier) Unit
    (Val I.carrier × Val I.carrier) :=
  fun _ => Interaction.identity

/-- A loop of an empty body at a literal count, which carries the value at a position and whose
body yields the value at another. -/
def bare (count carried yielded : Nat) : Local :=
  .loop (.literal count) [(.bool, carried)] [] (.mk [] [yielded])

/-- The rounds of the idle round. -/
def idleRounds (count : Nat) :=
  loopPart (Message := Message) idle (fun _ frame _ => frame) (fun _ _ _ => []) id id count

/-- **Without the carried values held, a loop does not follow its rounds**: where the loop
carries the value at a position that the group does not hold, its run ends with no value while
no round hears and the rounds are done. -/
example (claim : Val I.carrier) :
    ¬ FollowsAt (stubSite read (.tuple []) (.tuple [])) start (start.looped carriedClaim)
      [bare 0 5 0] [bare 0 0 0] (idleRounds 0)
      (loopNext (fun _ frame _ => frame) (fun _ _ _ => []) id id 0)
      (fun frame transcript =>
        [loopWire (fun _ _ _ => []) (fun _ frame _ => frame) id id 0 frame transcript])
      claim := by
  intro follows
  obtain ⟨_, reached, -⟩ := Hearing.InStep.endAt follows [] rfl
  have rejected : hearingOfBy I read (Local.runs
      (stubSite read (.tuple []) (.tuple [])).place [bare 0 5 0] [] (start.live claim)) =
      .reject := rfl
  have ended : (Hearing.reject : Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      (List (Val I.carrier) × List (Val I.carrier))).advance [] = some (.done _) :=
    rejected ▸ reached
  cases ended

/-- **Without the next carried values yielded, a loop does not follow its rounds**: where the
body of a round yields the value at a position that the group does not hold after it, the run
ends with no value while the round is done. -/
example (claim : Val I.carrier) :
    ¬ FollowsAt (stubSite read (.tuple []) (.tuple [])) start (start.looped carriedClaim)
      [bare 1 1 7] [bare 1 0 0] (idleRounds 1)
      (loopNext (fun _ frame _ => frame) (fun _ _ _ => []) id id 1)
      (fun frame transcript =>
        [loopWire (fun _ _ _ => []) (fun _ frame _ => frame) id id 1 frame transcript])
      claim := by
  intro follows
  obtain ⟨_, reached, -⟩ := Hearing.InStep.endAt follows [] rfl
  have rejected : hearingOfBy I read (Local.runs
      (stubSite read (.tuple []) (.tuple [])).place [bare 1 1 7] [] (start.live claim)) =
      .reject := rfl
  have ended : (Hearing.reject : Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      (List (Val I.carrier) × List (Val I.carrier))).advance [] = some (.done _) :=
    rejected ▸ reached
  cases ended

end DemonstrandumTests.Source.FollowsLoop
