module

public import Demonstrandum.Source.Follows.Loop
public import Demonstrandum.Theory.Compose.Complete
public import Demonstrandum.Theory.Compose.Decided

/-!
# A loop of calls that carries a claim

The commonest loop of a parent calls one child a round, at the claim that the loop carries, and
carries the output claim that the child's run returned to the next round. Its part
(`calledRounds`) is the part of a loop (`loopPart`) at a body that is the child in the frame of
a round, with the packet of the call kept; it is the theory's rounds of the child in a frame
(`calledRounds_eq`).

The records of the child cross the loop, where the output claim that the child accepts is the
one of its packet:

- an export of the child at every round, at one relation of its claim and of its output claim,
  gives the export of the rounds at that relation of the claim that the loop starts at and of
  the claim that it ends with (`calledRoundsExport`), and the error of a position is at most a
  round's where the child does not start at a coin (`calledRoundsExport_error_le`);
- a record of completeness of the child at every round that is run gives the record of the
  rounds, at the count of rounds times the failure of a round (`calledRoundsComplete`), and its
  prover says only what a round's prover says (`calledRoundsComplete_speak`).

The rounds have at most the count of rounds times the blocks of a round
(`calledRounds_blocksAtMost`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message Before : Type}

/-- The state of a loop that carries a claim, to each fold: the claim. -/
def carriedClaim : Frame I (Val I.carrier) := ⟨fun claim => [claim], fun claim => [claim]⟩

/-- The frame of the body after a call: the round's frame with the packet of the call. -/
abbrev callFrame : Nat → Before × Val I.carrier → Val I.carrier →
    (Before × Val I.carrier) × Val I.carrier :=
  fun _ frame packet => (frame, packet)

/-- The fields of a round of one call: the wire of the call's packet. -/
abbrev callWires : Nat → Before × Val I.carrier → Val I.carrier → List (Val I.carrier) :=
  fun _ _ packet => [wireOf packet]

/-- The claim that the next round starts at: the output claim of the call's packet. -/
abbrev callKeep : (Before × Val I.carrier) × Val I.carrier → Before × Val I.carrier :=
  fun after => (after.1.1, outputOf after.2)

variable (child : Nat → Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier))
  (start : Before → Val I.carrier) (count : Nat)

/-- A round of the loop: the child at the claim carried, with its packet kept. -/
def calledRound (round : Nat) : Part I Message (Before × Val I.carrier) (Val I.carrier)
    ((Before × Val I.carrier) × Val I.carrier) :=
  (child round).inFrame (fun held => held.2) fun frame packet _ => (frame, packet)

/-- **The rounds of a child called at the claim carried**, each at the output claim that the run
of the one before returned, from the claim that the loop starts at. -/
def calledRounds :=
  loopPart (calledRound (Before := Before) child) callFrame callWires callKeep start count

/-- The theory's rounds of the child in the frame of a round, each a put of the child. -/
def calledInFrame :=
  (Interaction.iterate (fun round =>
      (child round).inFrame (fun held : Before × Val I.carrier => held.2)
        fun held packet _ => (held.1, outputOf packet))
    (fun _ held packet => (held.1, outputOf packet)) count 0).inFrame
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
    (fun round (held : Before × Val I.carrier) => atMost round held.2) count 0
    (frame, start frame)

section Records

variable [∀ type, SampleableType (CoinOf I type)] {Witness : Type}
  (relation : Val I.carrier → Witness → Prop)
  (selects : ∀ round, (child round).Selects fun _ packet => outputOf packet)

/-- The relation of a round in its frame: the child's relation at the claim carried. -/
def carriedRelation (held : Before × Val I.carrier) (witness : Unit × Witness) : Prop :=
  True ∧ relation held.2 witness.2

include selects in
/-- The export of a round in its frame, from the child's at the round. -/
noncomputable def calledRoundExport
    (evidence : ∀ round, Export (child round) relation relation) (round : Nat) :
    Export ((child round).inFrame (fun held : Before × Val I.carrier => held.2)
        fun held packet _ => (held.1, outputOf packet))
      (carriedRelation relation) (carriedRelation relation) :=
  Export.inFrame (evidence round) (fun held : Before × Val I.carrier => held.2)
    (fun held packet _ => (held.1, outputOf packet)) (fun _ after => after.2)
    (fun held path packet output reached accepted =>
      selects round held.2 path packet output reached accepted)
    (fun _ (_ : Unit) => True) (carriedRelation relation) id
    (fun held path packet output packed reached accepted holds => by
      have same : outputOf packet = output :=
        selects round held.2 path packet output reached accepted
      exact ⟨trivial, same ▸ holds.2⟩)

/-- **The export of the rounds from the child's export at every round**, at the child's
relation of the claim that the loop starts at and of the claim that it ends with. -/
noncomputable def calledRoundsExport
    (evidence : ∀ round, Export (child round) relation relation) :
    Export (calledRounds child start count)
      (fun frame (witness : Witness) => relation (start frame) witness)
      (fun after (witness : Witness) => relation after.1.2 witness) :=
  ((Export.ofInside
    (show (calledRounds child start count).Inside (calledInFrame child start count) by
      rw [calledRounds_eq]
      exact .refl _)
    (Export.inFrame
      (Export.iterate (fun _ held packet => (held.1, outputOf packet))
        (fun _ => carriedRelation relation)
        (calledRoundExport child relation selects evidence) count 0)
      (fun frame => (frame, start frame))
      (fun frame transcript last =>
        (last, loopWire callWires callFrame callKeep start count frame transcript))
      (fun _ after => after.1) (fun _ _ _ _ _ _ => rfl) (fun _ (_ : Unit) => True)
      (fun after witness => carriedRelation relation after.1 witness)
      (fun witness => ((), witness)) (fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩))).changeInput
    (fun _ witness => witness.2.2) fun _ _ holds => holds.2.2).changeOutput
    (fun _ _ _ witness => ((), witness)) fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩

/-- **The error of a position of the rounds is at most a round's**, where the child's hearing
does not start at a coin. -/
theorem calledRoundsExport_error_le
    (evidence : ∀ round, Export (child round) relation relation) (largest : ENNReal)
    (below : ∀ round claim path, (evidence round).error claim path ≤ largest)
    (hears : ∀ round claim, ((child round).hearing claim).atCoin = false) (frame : Before)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (calledRoundsExport child start count relation selects evidence).error frame path ≤
      largest :=
  Interaction.iterateError_le_of_start _ _
    (below := fun round (held : Before × Val I.carrier) path => below round held.2 path)
    (start := fun round (held : Before × Val I.carrier) => hears round held.2) count 0
    (frame, start frame) path

include selects in
/-- The record of completeness of a round in its frame, from the child's at the round. -/
noncomputable def calledRoundComplete {failure : ENNReal} (round : Nat)
    (complete : Complete (child round) (fun _ packet => outputOf packet) relation relation
      failure) :
    Complete ((child round).inFrame (fun held : Before × Val I.carrier => held.2)
        fun held packet _ => (held.1, outputOf packet))
      (fun held packet => (held.1, outputOf packet)) (carriedRelation relation)
      (carriedRelation relation) failure :=
  Complete.ofInsideSelects
    (Interaction.inFrame_selected (selects round)
      (fun held : Before × Val I.carrier => held.2) fun held _ output => (held.1, output)).1
    (Complete.inFrame complete (fun held : Before × Val I.carrier => held.2)
      (fun held _ output => (held.1, output)) (fun _ (_ : Unit) => True)
      (carriedRelation relation) (fun part witness => (part, witness))
      (fun _ _ _ _ _ _ holds => ⟨trivial, holds⟩))
    (fun _ _ _ _ _ ⟨_, _, same⟩ => same.symm)

/-- **The record of completeness of the rounds from the child's at every round that is run**:
the count of rounds times the failure of a round, read by the frame after the loop. -/
noncomputable def calledRoundsComplete {failure : ENNReal}
    (complete : ∀ round, round < count →
      Complete (child round) (fun _ packet => outputOf packet) relation relation failure) :
    Complete (calledRounds child start count) (loopNext callFrame callWires callKeep start count)
      (fun frame (witness : Witness) => relation (start frame) witness)
      (fun after (witness : Witness) => relation after.1.2 witness) (count * failure) :=
  ((Complete.ofInsideSelects
    (show (calledInFrame child start count).Inside (calledRounds child start count) by
      rw [calledRounds_eq]
      exact .refl _)
    (Complete.inFrame
      (Complete.iterate (fun _ => carriedRelation relation) count 0
        fun round _ high => calledRoundComplete child relation selects round
          (complete round (by omega)))
      (fun frame => (frame, start frame))
      (fun frame transcript last =>
        (last, loopWire callWires callFrame callKeep start count frame transcript))
      (fun _ (_ : Unit) => True) (fun after witness => carriedRelation relation after.1 witness)
      (fun _ witness => witness) (fun _ _ _ _ _ _ holds => holds))
    (fun frame _ transcript _ _ ⟨output, accepted, same⟩ => by
      rw [same, Interaction.iterate_accepts _ _ count 0 _ transcript output accepted]
      rfl)).changeInput
    (fun _ witness => ((), (), witness)) fun _ _ holds => ⟨trivial, trivial, holds⟩).changeOutput
    (fun _ _ witness => witness.2) fun _ _ _ _ _ _ holds => holds.2

/-- **What the prover of the rounds says** is what the prover of a round says: where every value
that a round's prover says passes a test, so does every value that the prover of the rounds
says. -/
theorem calledRoundsComplete_speak {failure : ENNReal} {good : Message → Prop}
    (complete : ∀ round, round < count →
      Complete (child round) (fun _ packet => outputOf packet) relation relation failure)
    (eachGood : ∀ round below claim witness path message,
      (complete round below).speak claim witness path = some message → good message)
    (frame : Before) (witness : Witness) (path : Path Message (CoinTypeOf v) (CoinOf I))
    (message : Message)
    (said : (calledRoundsComplete child start count relation selects complete).speak frame
      witness path = some message) : good message :=
  Complete.speak_iterate count 0
    (fun round _ high => calledRoundComplete (Before := Before) child relation selects round
      (complete round (by omega)))
    (fun round _ high held witness path message spoken =>
      eachGood round (by omega) held.2 witness.2 path message spoken)
    (frame, start frame) ((), witness) path message said

end Records

end

end Demonstrandum.Source
