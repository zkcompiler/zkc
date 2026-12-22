module

public import Demonstrandum.Source.Follows.CallLoop

/-!
# The rounds of a linked child, over its part

The interaction of a linked child decides by what is kept, so at a claim that names what is not
kept it has no verdict, and evidence for it is not to be had there. Its part decides at every
claim. Where a condition of the claim holds at the first round and at what every round gives the
next, the rounds of the linked child agree with the rounds of the part (`calledRounds_over`), and
an export of the part at every round is one of its rounds (`calledOverExport`), with the error of
a round. So evidence is owed of parts alone.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message Kept Before Later : Type}

/-- The transcripts of rounds, each mapped. -/
def mapRounds {First Second : Type} (change : First → Second) :
    (rounds : Nat) → Rounds First rounds → Rounds Second rounds
  | 0, _ => ()
  | rounds + 1, transcript => (change transcript.1, mapRounds change rounds transcript.2)

variable (child : Nat → Part I Message (AtKept I Kept) (AtKept I Kept) (AtKept I Kept))
  (other : Nat → Part I Message (AtKept I Kept) Later (AtKept I Kept))
  (packetOf : Later → AtKept I Kept) (start : Before → AtKept I Kept) (count : Nat)

/-- The claim of the next round, at what a part heard. -/
abbrev overNext (_ : Nat) (held : Before × AtKept I Kept) (later : Later) :
    Before × AtKept I Kept :=
  (held.1, claimAfter (packetOf later))

/-- **The rounds of a part**, each read as the packet of the child that it is the part of. -/
def calledOver : Part I Message Before (Rounds Later count)
    ((Before × AtKept I Kept) × Val I.carrier) :=
  (Interaction.iterate (fun round =>
      (other round).inFrame (fun held : Before × AtKept I Kept => held.2)
        fun held later _ => overNext packetOf round held later)
    (overNext packetOf) count 0).inFrame
    (fun frame => (frame, start frame))
    fun frame transcript last =>
      (last, loopWire callWires callFrame callKeep start count frame
        (mapRounds packetOf count transcript))

section Agree

variable {child other packetOf start count} (holds : Nat → AtKept I Kept → Prop)
  (each : ∀ round claim, holds round claim →
    Hearing.InStep (fun packet later => packet = packetOf later ∧
        ∀ output, (child round).accepts claim packet output ↔
          (other round).accepts claim later output)
      ((child round).hearing claim) ((other round).hearing claim))
  (kept : ∀ round claim path packet, holds round claim →
    ((child round).hearing claim).advance path = some (.done packet) →
      holds (round + 1) (claimAfter packet))

include each kept in
theorem calledOver_inStep : (left round : Nat) → (held : Before × AtKept I Kept) →
    holds round held.2 →
    Hearing.InStep (fun transcript later => transcript = mapRounds packetOf left later ∧
        ∀ output, (Interaction.iterate (fun round =>
            (child round).inFrame (fun held : Before × AtKept I Kept => held.2)
              fun held packet _ => (held.1, claimAfter packet))
          (fun _ held packet => (held.1, claimAfter packet)) left round).accepts held transcript
            output ↔
          (Interaction.iterate (fun round =>
            (other round).inFrame (fun held : Before × AtKept I Kept => held.2)
              fun held later _ => overNext packetOf round held later)
          (overNext packetOf) left round).accepts held later output)
      ((Interaction.iterate (fun round =>
          (child round).inFrame (fun held : Before × AtKept I Kept => held.2)
            fun held packet _ => (held.1, claimAfter packet))
        (fun _ held packet => (held.1, claimAfter packet)) left round).hearing held)
      ((Interaction.iterate (fun round =>
          (other round).inFrame (fun held : Before × AtKept I Kept => held.2)
            fun held later _ => overNext packetOf round held later)
        (overNext packetOf) left round).hearing held)
  | 0, _, _, _ => .done ⟨rfl, fun _ => Iff.rfl⟩
  | left + 1, round, held, holding => by
    refine (each round held.2 holding).reached.bind ?_
    rintro _ later ⟨⟨rfl, accepts⟩, path, reached, -⟩
    refine (calledOver_inStep left (round + 1) (held.1, claimAfter (packetOf later))
      (kept round held.2 path _ holding reached)).map ?_
    rintro _ rest ⟨rfl, after⟩
    exact ⟨rfl, fun output => and_congr
      (exists_congr fun result => and_congr_left' (accepts result)) (after output)⟩

include each kept in
/-- The rounds of a linked child are in step with the rounds of its part, from a frame whose first
claim satisfies a condition that every round keeps: each packet is that of what the part heard,
and the two accept alike. -/
theorem calledRounds_inStep (frame : Before) (starts : holds 0 (start frame)) :
    Hearing.InStep (fun transcript later => transcript = mapRounds packetOf count later ∧
        ∀ output, (calledRounds child start count).accepts frame transcript output ↔
          (calledOver other packetOf start count).accepts frame later output)
      ((calledRounds child start count).hearing frame)
      ((calledOver other packetOf start count).hearing frame) := by
  rw [calledRounds_eq]
  refine (calledOver_inStep holds each kept count 0 (frame, start frame) starts).weaken ?_
  rintro _ later ⟨rfl, accepts⟩
  exact ⟨rfl, fun output => exists_congr fun last => and_congr_left' (accepts last)⟩

include each kept in
/-- **The rounds of a linked child agree with the rounds of its part**, at a frame whose first
claim satisfies a condition that every round keeps. -/
theorem calledRounds_over (frame : Before) (starts : holds 0 (start frame)) :
    (calledRounds child start count).AgreeAt frame (calledOver other packetOf start count) :=
  Interaction.agreeAt_iff.mpr ((calledRounds_inStep holds each kept frame starts).weaken
    fun _ _ both => both.2)

end Agree

section Records

variable [∀ type, SampleableType (CoinOf I type)] {Witness : Type}
  (relation : Nat → AtKept I Kept → Witness → Prop)
  (selects : ∀ round, (other round).Selects fun _ later => claimAfter (packetOf later))

include selects in
/-- The export of a round of the part in its frame. -/
noncomputable def calledOverRound
    (evidence : ∀ round, Export (other round) (relation round) (relation (round + 1)))
    (round : Nat) :
    Export ((other round).inFrame (fun held : Before × AtKept I Kept => held.2)
        fun held later _ => overNext packetOf round held later)
      (carriedRelation (relation round)) (carriedRelation (relation (round + 1))) :=
  Export.inFrame (evidence round) (fun held : Before × AtKept I Kept => held.2)
    (fun held later _ => overNext packetOf round held later) (fun _ after => after.2)
    (fun held path later output reached accepted =>
      selects round held.2 path later output reached accepted)
    (fun _ (_ : Unit) => True) (carriedRelation (relation (round + 1))) id
    (fun held path later output packed reached accepted holds => by
      have same : claimAfter (packetOf later) = output :=
        selects round held.2 path later output reached accepted
      exact ⟨trivial, same ▸ holds.2⟩)

/-- **The export of the rounds of a part**, from the part's at every round: from the first
relation of the claim that the loop starts at to the last of the claim that it ends with. -/
noncomputable def calledOverExport
    (evidence : ∀ round, Export (other round) (relation round) (relation (round + 1))) :
    Export (calledOver other packetOf start count)
      (fun frame (witness : Witness) => relation 0 (start frame) witness)
      (fun after (witness : Witness) => relation count after.1.2 witness) :=
  ((Export.inFrame
      (Export.iterate (overNext packetOf) (fun round => carriedRelation (relation round))
        (calledOverRound other packetOf relation selects evidence) count 0)
      (fun frame => (frame, start frame))
      (fun frame transcript last => (last, loopWire callWires callFrame callKeep start count frame
        (mapRounds packetOf count transcript)))
      (fun _ after => after.1) (fun _ _ _ _ _ _ => rfl) (fun _ (_ : Unit) => True)
      (fun after witness => carriedRelation (relation (roundAfter 0 count)) after.1 witness)
      (fun witness => ((), witness)) (fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩)).changeInput
    (fun _ witness => witness.2.2) fun _ _ holds => holds.2.2).changeOutput
    (fun _ _ _ witness => ((), witness)) fun _ _ _ _ _ _ _ holds =>
      ⟨trivial, by simpa only [roundAfter_eq, Nat.zero_add] using holds⟩

/-- The error of a position of the rounds of a part is at most a round's. -/
theorem calledOverExport_error_le
    (evidence : ∀ round, Export (other round) (relation round) (relation (round + 1)))
    (largest : ENNReal)
    (below : ∀ round claim path, (evidence round).error claim path ≤ largest)
    (hears : ∀ round claim, ((other round).hearing claim).atCoin = false) (frame : Before)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (calledOverExport other packetOf start count relation selects evidence).error frame path ≤
      largest :=
  Interaction.iterateError_le_of_start _ _
    (below := fun round (held : Before × AtKept I Kept) path => below round held.2 path)
    (start := fun round (held : Before × AtKept I Kept) => hears round held.2) count 0
    (frame, start frame) path

end Records

/-! ## A call -/

section Call

variable [∀ type, SampleableType (CoinOf I type)] {Frame Witness Given : Type}
  {relationIn : AtKept I Kept → Witness → Prop} {relationOut : AtKept I Kept → Given → Prop}
  {called : Part I Message (AtKept I Kept) Later (AtKept I Kept)}

/-- **The export of a part that is called**, in the frame of its caller: from the part's relation
of the claim of the call to its relation of the output claim of the packet. -/
noncomputable def callOverExport (evidence : Export called relationIn relationOut)
    (claimOf : Frame → AtKept I Kept)
    (selects : called.Selects fun _ later => claimAfter (packetOf later)) :
    Export (called.inFrame claimOf fun frame later _ => (frame, packetOf later))
      (fun frame witness => relationIn (claimOf frame) witness)
      (fun after (given : Given) => relationOut (claimAfter after.2) given) :=
  (Export.inFrame evidence claimOf (fun frame later _ => (frame, packetOf later))
    (fun _ after => claimAfter after.2)
    (fun frame path later output reached accepted =>
      selects (claimOf frame) path later output reached accepted)
    (fun _ (_ : Unit) => True) (fun after given => relationOut (claimAfter after.2) given)
    (fun given => ((), given)) (fun frame path later output _ reached accepted holds =>
      ⟨trivial, (selects (claimOf frame) path later output reached accepted) ▸ holds⟩)).changeInput
    (fun _ witness => witness.2) fun _ _ holds => holds.2

/-- The error of a part that is called is the part's, at the claim of the call. -/
theorem callOverExport_error (evidence : Export called relationIn relationOut)
    (claimOf : Frame → AtKept I Kept)
    (selects : called.Selects fun _ later => claimAfter (packetOf later)) (frame : Frame)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (callOverExport packetOf evidence claimOf selects).error frame path =
      evidence.error (claimOf frame) path := rfl

end Call

end

end Demonstrandum.Source
