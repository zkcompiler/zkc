module

public import Demonstrandum.Source.Follows.Loop
public import Demonstrandum.Theory.Compose.Decided

/-!
# A loop of calls that carries a claim

The commonest loop of a parent calls one child a round, at the claim that the loop carries, and
carries the output claim that the child's run returned to the next round. Its part
(`calledRounds`) is the part of a loop (`loopPart`) at a body that is the child in the frame of
a round, with the packet of the call kept; it is the theory's rounds of the child in a frame
(`calledRounds_eq`).

The export of the child crosses the loop, where the output claim that the child accepts is the
one of its packet. What a claim means may change by round, so a relation of a claim is given for
each round: an export of the child at every round, from the round's relation of its claim to the
next round's of its output claim, gives the export of the rounds from the first relation of the
claim that the loop starts at to the last relation of the claim that it ends with
(`calledRoundsExport`), and the error of a position is at most a round's where the child does not
start at a coin (`calledRoundsExport_error_le`).

The rounds have at most the count of rounds times the blocks of a round
(`calledRounds_blocksAtMost`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message Kept Before : Type}

variable (I) (Kept) in
/-- A claim, or a packet, with what is kept there. -/
abbrev AtKept := Val I.carrier × Kept

/-- The state of a loop that carries a claim, to each fold: the claim; and what is kept. -/
def carriedClaim : Frame I Kept (AtKept I Kept) :=
  ⟨fun claim => [claim.1], fun claim => [claim.1], Prod.snd⟩

/-- The claim that a packet gives to what follows: its output claim, with what is kept. -/
abbrev claimAfter (packet : AtKept I Kept) : AtKept I Kept := (outputOf packet.1, packet.2)

/-- The frame of the body after a call: the round's frame with the packet of the call. -/
abbrev callFrame : Nat → Before × AtKept I Kept → AtKept I Kept →
    (Before × AtKept I Kept) × AtKept I Kept :=
  fun _ frame packet => (frame, packet)

/-- The fields of a round of one call: the wire of the call's packet. -/
abbrev callWires : Nat → Before × AtKept I Kept → AtKept I Kept → List (Val I.carrier) :=
  fun _ _ packet => [wireOf packet.1]

/-- The claim that the next round starts at: the output claim of the call's packet, with what the
call keeps. -/
abbrev callKeep : (Before × AtKept I Kept) × AtKept I Kept → Before × AtKept I Kept :=
  fun after => (after.1.1, claimAfter after.2)

variable (child : Nat → Part I Message (AtKept I Kept) (AtKept I Kept) (AtKept I Kept))
  (start : Before → AtKept I Kept) (count : Nat)

/-- A round of the loop: the child at the claim carried, with its packet kept. -/
def calledRound (round : Nat) : Part I Message (Before × AtKept I Kept) (AtKept I Kept)
    ((Before × AtKept I Kept) × AtKept I Kept) :=
  (child round).inFrame (fun held => held.2) fun frame packet _ => (frame, packet)

/-- **The rounds of a child called at the claim carried**, each at the output claim that the run
of the one before returned, from the claim that the loop starts at. -/
def calledRounds :=
  loopPart (calledRound (Before := Before) child) callFrame callWires callKeep start count

/-- The theory's rounds of the child in the frame of a round, each a put of the child. -/
def calledInFrame :=
  (Interaction.iterate (fun round =>
      (child round).inFrame (fun held : Before × AtKept I Kept => held.2)
        fun held packet _ => (held.1, claimAfter packet))
    (fun _ held packet => (held.1, claimAfter packet)) count 0).inFrame
    (fun frame => (frame, start frame))
    fun frame transcript last =>
      (last, loopWire callWires callFrame callKeep start count frame transcript)

/-- The rounds of a child called are the theory's rounds of the child in a frame. -/
theorem calledRounds_eq : calledRounds child start count = calledInFrame child start count :=
  loopPart_inFrame child (fun held => held.2) callFrame callWires callKeep start count

/-- **The rounds have at most the count of rounds times the blocks of a round.** -/
theorem calledRounds_blocksAtMost {blocks : Nat}
    (atMost : ∀ round claim, ((child round).hearing claim).blocksAtMost blocks)
    (frame : Before) :
    ((calledRounds child start count).hearing frame).blocksAtMost (count * blocks) := by
  rw [calledRounds_eq]
  exact Interaction.iterate_blocksAtMost
    (fun round (held : Before × AtKept I Kept) => atMost round held.2) count 0
    (frame, start frame)

section Records

variable [∀ type, SampleableType (CoinOf I type)] {Witness : Type}
  (relation : Nat → AtKept I Kept → Witness → Prop)
  (selects : ∀ round, (child round).Selects fun _ packet => claimAfter packet)

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A relation of a claim, in the frame of a round: the relation at the claim carried. -/
def carriedRelation (relation : AtKept I Kept → Witness → Prop) (held : Before × AtKept I Kept)
    (witness : Unit × Witness) : Prop :=
  True ∧ relation held.2 witness.2

include selects in
/-- The export of a round in its frame, from the child's at the round. -/
noncomputable def calledRoundExport
    (evidence : ∀ round, Export (child round) (relation round) (relation (round + 1)))
    (round : Nat) :
    Export ((child round).inFrame (fun held : Before × AtKept I Kept => held.2)
        fun held packet _ => (held.1, claimAfter packet))
      (carriedRelation (relation round)) (carriedRelation (relation (round + 1))) :=
  Export.inFrame (evidence round) (fun held : Before × AtKept I Kept => held.2)
    (fun held packet _ => (held.1, claimAfter packet)) (fun _ after => after.2)
    (fun held path packet output reached accepted =>
      selects round held.2 path packet output reached accepted)
    (fun _ (_ : Unit) => True) (carriedRelation (relation (round + 1))) id
    (fun held path packet output packed reached accepted holds => by
      have same : claimAfter packet = output :=
        selects round held.2 path packet output reached accepted
      exact ⟨trivial, same ▸ holds.2⟩)

/-- **The export of the rounds from the child's export at every round**, at the child's
relation of the claim that the loop starts at and of the claim that it ends with. -/
noncomputable def calledRoundsExport
    (evidence : ∀ round, Export (child round) (relation round) (relation (round + 1))) :
    Export (calledRounds child start count)
      (fun frame (witness : Witness) => relation 0 (start frame) witness)
      (fun after (witness : Witness) => relation count after.1.2 witness) :=
  ((Export.ofInside
    (show (calledRounds child start count).Inside (calledInFrame child start count) by
      rw [calledRounds_eq]
      exact .refl _)
    (Export.inFrame
      (Export.iterate (fun _ held packet => (held.1, claimAfter packet))
        (fun round => carriedRelation (relation round))
        (calledRoundExport child relation selects evidence) count 0)
      (fun frame => (frame, start frame))
      (fun frame transcript last =>
        (last, loopWire callWires callFrame callKeep start count frame transcript))
      (fun _ after => after.1) (fun _ _ _ _ _ _ => rfl) (fun _ (_ : Unit) => True)
      (fun after witness => carriedRelation (relation (roundAfter 0 count)) after.1 witness)
      (fun witness => ((), witness)) (fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩))).changeInput
    (fun _ witness => witness.2.2) fun _ _ holds => holds.2.2).changeOutput
    (fun _ _ _ witness => ((), witness)) fun _ _ _ _ _ _ _ holds =>
      ⟨trivial, by simpa only [roundAfter_eq, Nat.zero_add] using holds⟩

/-- **The error of a position of the rounds is at most a round's**, where the child's hearing
does not start at a coin. -/
theorem calledRoundsExport_error_le
    (evidence : ∀ round, Export (child round) (relation round) (relation (round + 1)))
    (largest : ENNReal)
    (below : ∀ round claim path, (evidence round).error claim path ≤ largest)
    (hears : ∀ round claim, ((child round).hearing claim).atCoin = false) (frame : Before)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (calledRoundsExport child start count relation selects evidence).error frame path ≤
      largest :=
  Interaction.iterateError_le_of_start _ _
    (below := fun round (held : Before × AtKept I Kept) path => below round held.2 path)
    (start := fun round (held : Before × AtKept I Kept) => hears round held.2) count 0
    (frame, start frame) path

end Records

end

end Demonstrandum.Source
