module

import Demonstrandum.Source.Follows.CallLoop
import Demonstrandum.Bridge.World.Coins
import DemonstrandumTests.Source.Follows

/-!
A loop that follows the rounds of its body, on a description written by hand.

A parent calls a child a round after another, as many rounds as a natural, each at the output
claim that the run of the one before returned and at the size that is the count of the rounds
done. The child, the reader and what is kept of what is heard are variables. What the rule asks
of the child is given at the rounds below the count and at the claims of an invariant alone,
which the output claims that the child's run returns keep; so the loop follows its rounds from
any claim of the invariant, at a symbolic count.

The export of the theory crosses the loop and the parent's root, for a child that fits at every
claim: an export of the child's interaction at every round, a variable, from the round's relation
to the next, gives the export of the parent's own interaction, from the first relation to the
last.

The decisions of the parent are then computed at a child in hand, at counts of rounds. Controls,
at a place that is not a linked description's: a loop does not follow its rounds where it
carries a value that the group does not hold, or where its body yields one.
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

variable {Inner Message Kept : Type} (read : Reader I Inner)
  (keeping : Keeping I Inner Message Kept) (instanced own : Nat)
  (child : Exported vocabulary)
  (signed : child.description.source.signature = guarded.signature)

/-- The child at the size of a round. -/
abbrev childAt (round : Nat) : Part I Message (AtKept I Kept) (AtKept I Kept) (AtKept I Kept) :=
  child.detailedAt I read keeping [instanced, round]

/-- The part of the loop, of any child: the rounds of the child in turn, each at the output
claim that the run of the one before returned. -/
def loopedRounds :=
  calledRounds (childAt read keeping instanced child) (id : AtKept I Kept → AtKept I Kept) own

/-! ## The loop, with the child a variable -/

section Opaque

variable (good : AtKept I Kept → Prop)

/-- What the loop asks of its child, at the rounds below the count and at the claims of the
invariant alone: that it fits there, and that the claim that a run gives to the next round is of
the invariant. -/
def FitsRounds : Prop :=
  ∀ round, round < own → ∀ claim, good claim →
    Fits read keeping child [instanced, round] claim ∧
      ∀ path packet, ((childAt read keeping instanced child round).hearing claim).advance path =
        some (.done packet) → good (claimAfter packet)

include signed in
/-- **The loop of the parent follows the rounds of its child**, the child a variable, at a
symbolic count of rounds and from any claim of the invariant. -/
theorem looped_loop (fits : FitsRounds read keeping instanced own child good)
    (claim : AtKept I Kept) (starts : good claim) :
    FollowsAt (siteOf I read keeping (loopedWith child.description) [instanced, own]) start
      (start.looped carriedClaim)
      [.loop (.parameter 0) [(.bool, 1)] [] (.mk [loopedCall] [1])]
      [.loop (.parameter 0) [(.bool, 0)] [] (.mk [loopedShown] [0])]
      (loopedRounds read keeping instanced own child) (loopNext callFrame callWires callKeep id own)
      (fun frame transcript => [loopWire callWires callFrame callKeep id own frame transcript])
      claim := by
  have indexShown : (Size.index 0).wellScoped 1 2 = true := by decide
  refine FollowsAt.loop
    (siteOf I read keeping (loopedWith child.description) [instanced, own]) start carriedClaim
    ((start.carried carriedClaim).called 1) (.parameter 0) [(.bool, 1)] [(.bool, 0)]
    [loopedCall] [loopedShown] [1] [0] own (calledRound (childAt read keeping instanced child))
    callFrame callWires callKeep id (fun _ held => good held) claim ?_ ?_ rfl rfl rfl rfl starts
    ?_ ?_
  · show sized [own] [] (Size.parameter 0) = .ok own
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · show sized [own] [] (Size.parameter 0) = .ok own
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · intro round held below invariant
    have here := (fits round below held invariant).1
    exact FollowsAt.linked
      ((siteOf I read keeping (loopedWith child.description) [instanced, own]).atRound own
        round)
      (start.carried carriedClaim) looped 1 [] [] [] [] [(child.description, [.parameter 0])]
      [instanced, own] rfl rfl rfl
      0 [.index 0] [0, 1] 0 [1] [false, true] .bool (.tuple [.bool, .bool]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] child [.parameter 0]
      [instanced] [round] (fun held => held.2.1) (claim, held) rfl (sized_parameters [instanced])
      (by
        show List.mapM (sized [own] [round, own - round - 1]) [Size.index 0] = .ok [round]
        simp [sized_eq, Size.eval_index, indexShown])
      rfl
      (by rw [signed]; rfl) (by rw [signed]; rfl) (by rw [signed]; rfl) rfl here.selected
      here.settled here.shaped
  · intro round held path packet below invariant reached
    exact ⟨claimAfter packet, rfl, rfl, rfl, rfl,
      (fits round below held invariant).2 path packet reached⟩

/-- The part of the parent, of any child: the rounds, and nothing more. -/
def loopedPart :=
  (loopedRounds read keeping instanced own child).seq (loopNext callFrame callWires callKeep id own)
    (valuePart fun after => givenHearing (some (.tuple [], after.1.2.2)))

include signed in
/-- **The steps of the parent follow its part**, the child a variable. -/
theorem looped_follows (fits : FitsRounds read keeping instanced own child good)
    (claim : AtKept I Kept) (starts : good claim) :
    FollowsAt (siteOf I read keeping (loopedWith child.description) [instanced, own]) start
      (start.looped carriedClaim).with loopedView.body.steps loopedReader.body.steps
      (loopedPart read keeping instanced own child)
      (fun claim transcript =>
        (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
      (fun claim transcript =>
        [loopWire callWires callFrame callKeep id own claim transcript.1] ++ []) claim := by
  have computed : ∀ frame, FollowsAt
      (siteOf I read keeping (loopedWith child.description) [instanced, own])
      (start.looped carriedClaim) (start.looped carriedClaim).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun after => givenHearing (some (.tuple [], after.1.2.2)))
      (fun frame value => (frame, value)) (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ (start.looped carriedClaim) (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact (looped_loop read keeping instanced own child signed good fits claim starts).seq
    fun _ _ _ => computed _

include signed in
/-- **The parent's interaction agrees with the rounds of its child**, the child a variable and
the count of rounds symbolic: it accepts where every round accepts at the output claim that the
run of the one before returned, and its output claim is the last, with what is kept there. -/
theorem looped_agrees (fits : FitsRounds read keeping instanced own child good)
    (supported : Supported vocabulary (loopedWith child.description)) (claim : AtKept I Kept)
    (starts : good claim) :
    (Exported.detailedAt I read keeping ⟨loopedWith child.description, supported⟩
        [instanced, own]).AgreeAt
      claim ((loopedPart read keeping instanced own child).observed
        (fun claim transcript =>
          (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
        fun after => (after.1.1.2.1, after.2.2)) :=
  Exported.detailedAt_agreeAt
    (next := fun claim (transcript : Rounds (AtKept I Kept) own × AtKept I Kept) =>
      (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
    (keepsAt := fun after => after.2.2) (givesAt := fun after => after.1.1.2.1)
    (by rintro _ _ rfl; rfl)
    (FollowsAt.exported
      (exported := ⟨loopedWith child.description, supported⟩) (sizes := [instanced, own])
      looped_view looped_reader rfl
      (looped_follows read keeping instanced own child signed good fits claim starts)
      rfl rfl rfl rfl (output := fun after => after.1.1.2.1) (kept := fun after => [after.2.1])
      (fun _ => rfl) (fun _ => rfl) rfl (gives := fun after => after.1.1.2.1) (fun _ => rfl))

end Opaque

/-! ## The records of the parent, from the child's -/

section Records

/-- The sampling of the description: it has no primitive coin type, and its carriers have one
value each. -/
def sampling : Sampling I := ⟨fun _ _ => (inferInstance : SampleableType Unit)⟩

/-- The uniform sampler of every coin type of the description. -/
noncomputable instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf I type) :=
  sampling.uniform type

variable {Witness : Type} (related : Nat → AtKept I Kept → Witness → Prop)
  (fits : ∀ round claim, Fits read keeping child [instanced, round] claim)
  (supported : Supported vocabulary (loopedWith child.description))

include signed fits in
/-- The parent's interaction agrees with its part closed, at every claim. -/
theorem looped_agree :
    (Exported.detailedAt I read keeping ⟨loopedWith child.description, supported⟩
        [instanced, own]).Agree
      ((loopedPart read keeping instanced own child).observed
        (fun claim transcript =>
          (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
        fun after => (after.1.1.2.1, after.2.2)) :=
  Interaction.agree_of_agreeAt fun claim =>
    looped_agrees read keeping instanced own child signed (fun _ => True)
      (fun round _ claim _ => ⟨fits round claim, fun _ _ _ => trivial⟩) supported claim trivial

/-- The export of the computation after the rounds: it hears nothing and keeps the frame. -/
noncomputable def computedExport :
    Export (valuePart (I := I) (Message := Message)
        fun after : (AtKept I Kept × AtKept I Kept) × Val I.carrier =>
          givenHearing (some (.tuple [], after.1.2.2)))
      (fun after (witness : Witness) => related own after.1.2 witness)
      (fun last (witness : Witness) => related own (last.1.1.2.1, last.2.2) witness) :=
  Export.ofAccepts (fun _ _ witness => witness)
    fun frame path transcript output witness reached accepted holds => by
      have same : output = (frame, transcript) := accepted
      subst same
      cases path with
      | nil =>
        cases reached
        exact holds
      | cons => cases reached

include signed in
/-- **The export of the parent from the child's export at every round**, from the first round's
relation of its claim to the last round's of its output claim. -/
noncomputable def loopedExport
    (evidence : ∀ round, Export (childAt read keeping instanced child round) (related round)
      (related (round + 1))) :
    Export (Exported.detailedAt I read keeping ⟨loopedWith child.description, supported⟩
      [instanced, own]) (related 0) (related own) :=
  ((Export.seq (loopNext callFrame callWires callKeep id own)
      (calledRoundsExport (childAt read keeping instanced child) id own related
        (fun round claim => (fits round claim).selected) evidence)
      (computedExport own related)).observed
      (fun claim transcript =>
        (loopNext callFrame callWires callKeep id own claim transcript.1, transcript.2))
      (fun after => (after.1.1.2.1, after.2.2)) (related own) (fun _ witness => witness)
      fun _ _ holds => holds).ofInside
    (looped_agree read keeping instanced own child signed fits supported).1

/-- **The error of a position of the parent is at most a round's**, where the child's hearing
does not start at a coin. -/
example (evidence : ∀ round, Export (childAt read keeping instanced child round) (related round)
      (related (round + 1)))
    (largest : ENNReal) (below : ∀ round claim path, (evidence round).error claim path ≤ largest)
    (hears : ∀ round claim,
      ((childAt read keeping instanced child round).hearing claim).atCoin = false)
    (claim : AtKept I Kept) (path : Path Message (CoinTypeOf vocabulary) (CoinOf I)) :
    (loopedExport read keeping instanced own child signed related fits supported
      evidence).error claim path ≤ largest :=
  le_trans (Export.seq_error_le
    (calledRoundsExport (childAt read keeping instanced child) id own related
      (fun round claim => (fits round claim).selected) evidence)
    (computedExport own related)
    (calledRoundsExport_error_le (childAt read keeping instanced child) id own related
      (fun round claim => (fits round claim).selected) evidence largest below hears)
    (fun _ _ => le_of_eq rfl) claim path) (le_of_eq (add_zero _))

end Records

/-- **The rounds have at most the count of rounds times the blocks of the child**, a variable. -/
example (blocks : Nat) (atMost : ∀ round claim,
      ((childAt read keeping instanced child round).hearing claim).blocksAtMost blocks)
    (claim : AtKept I Kept) :
    ((loopedRounds read keeping instanced own child).hearing claim).blocksAtMost (own * blocks) :=
  calledRounds_blocksAtMost (childAt read keeping instanced child) id own atMost claim

/-! ## The parent at the child in hand -/

-- The child in hand links in the parent.
example : Supported vocabulary (loopedWith guardedLinked) := by decide +kernel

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
def idle : Nat → Part I Message (AtKept I Kept × AtKept I Kept) Unit
    (AtKept I Kept × AtKept I Kept) :=
  fun _ => Interaction.identity

/-- A loop of an empty body at a literal count, which carries the value at a position and whose
body yields the value at another. -/
def bare (count carried yielded : Nat) : Local :=
  .loop (.literal count) [(.bool, carried)] [] (.mk [] [yielded])

/-- The rounds of the idle round. -/
def idleRounds (count : Nat) :=
  loopPart (Message := Message) (idle (Kept := Kept)) (fun _ frame _ => frame) (fun _ _ _ => [])
    id id count

/-- **Without the carried values held, a loop does not follow its rounds**: where the loop
carries the value at a position that the group does not hold, its run ends with no value while
no round hears and the rounds are done. -/
example (claim : AtKept I Kept) :
    ¬ FollowsAt (stubSite read keeping (.tuple []) (.tuple [])) start (start.looped carriedClaim)
      [bare 0 5 0] [bare 0 0 0] (idleRounds 0)
      (loopNext (fun _ frame _ => frame) (fun _ _ _ => []) id id 0)
      (fun frame transcript =>
        [loopWire (fun _ _ _ => []) (fun _ frame _ => frame) id id 0 frame transcript])
      claim := by
  intro follows
  obtain ⟨_, reached, -⟩ := Hearing.InStep.endAt follows [] rfl
  have rejected : hearingOfBy I read (Local.runs
      (stubSite read keeping (.tuple []) (.tuple [])).place [bare 0 5 0] [] (start.live claim)) =
      .reject := rfl
  have ended := (congrArg (fun hearing => (keeping.hearing claim.2 hearing).advance [])
    rejected).symm.trans reached
  cases ended

/-- **Without the next carried values yielded, a loop does not follow its rounds**: where the
body of a round yields the value at a position that the group does not hold after it, the run
ends with no value while the round is done. -/
example (claim : AtKept I Kept) :
    ¬ FollowsAt (stubSite read keeping (.tuple []) (.tuple [])) start (start.looped carriedClaim)
      [bare 1 1 7] [bare 1 0 0] (idleRounds 1)
      (loopNext (fun _ frame _ => frame) (fun _ _ _ => []) id id 1)
      (fun frame transcript =>
        [loopWire (fun _ _ _ => []) (fun _ frame _ => frame) id id 1 frame transcript])
      claim := by
  intro follows
  obtain ⟨_, reached, -⟩ := Hearing.InStep.endAt follows [] rfl
  have rejected : hearingOfBy I read (Local.runs
      (stubSite read keeping (.tuple []) (.tuple [])).place [bare 1 1 7] [] (start.live claim)) =
      .reject := rfl
  have ended := (congrArg (fun hearing => (keeping.hearing claim.2 hearing).advance [])
    rejected).symm.trans reached
  cases ended

end DemonstrandumTests.Source.FollowsLoop
