module

public import Demonstrandum.Theory.Compose.Inside
public import Demonstrandum.Theory.Compose.Complete
import VCVio.EvalDist.ProbabilityBounds

/-!
# A record in a frame

A child is called from within a frame: what the caller holds at the call. The child carried in
the frame (`Interaction.inFrame`) reads its claim off the frame, hears as the child does at that
claim, and accepts, with the frame after it, where the child accepts the transcript with an
output and the frame after is the frame with the transcript and the output put in. A product
frame is the instance where the frame is the caller's part beside the child's claim and the
frame after is the caller's part beside the output (`Interaction.inProduct`); a caller that keeps
the child's transcript too puts it in the frame.

The caller still owes something on its part of the frame while the child runs. Its record in the
frame carries the child's:

- for soundness (`Export.inFrame`), the relation of the frame is what the caller owes with the
  child's relation at the claim read off the frame, and a candidate is the caller's part beside
  the child's candidate, which the child's backward maps take back while the caller's part is
  kept; at the end, what the caller's output relation asks of the frame after gives what the
  caller owed and the child's output relation, at the output read back off the frame;
- for completeness (`Complete.inFrame`), the child's prover at the claim read off the frame, its
  witness carried and packed with the caller's part, where what the caller owed and the child's
  output relation give the caller's output relation of the frame after.

The errors are the child's at the claim read off the frame. An output of the child fixed by its
acceptance gives a frame after fixed by the acceptance in the frame (`Interaction.inFrame_fixes`).

A part whose outputs are frames is closed by its last observation (`Interaction.observed`): the
frame that follows each transcript and what is read off it as the output.
The last observation of a child in a frame is a put of the child (`Interaction.observed_inFrame`),
and a put of the output that a function selects agrees with the put of the output accepted
(`Interaction.inFrame_selected`), so the records of a child cross both.
A record of completeness crosses the last observation (`Complete.observed`), and so does an
export (`Export.observed`), whose last backward map takes the frame that follows the transcript
of the path as the part's output.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Transcript Output Frame After : Type}

/-- **A child carried in a frame**: its claim read off the frame, its transcript its own, and
the frame after it the frame with the transcript and the output put in. -/
def Interaction.inFrame (child : Interaction Message CoinType Coin Claim Transcript Output)
    (claimOf : Frame → Claim) (put : Frame → Transcript → Output → After) :
    Interaction Message CoinType Coin Frame Transcript After where
  hearing frame := child.hearing (claimOf frame)
  accepts frame transcript after :=
    ∃ output, child.accepts (claimOf frame) transcript output ∧ after = put frame transcript output

/-- **A part with its last observation**: an interaction whose outputs are frames, closed by
the frame that follows each transcript and what is read off it. It accepts where the part
accepts that frame, with what is read off it as the output. -/
def Interaction.observed (part : Interaction Message CoinType Coin Claim Transcript After)
    (next : Claim → Transcript → After) (gives : After → Output) :
    Interaction Message CoinType Coin Claim Transcript Output where
  hearing := part.hearing
  accepts claim transcript output :=
    part.accepts claim transcript (next claim transcript) ∧ output = gives (next claim transcript)

/-- A child carried in a product frame: the caller's part beside the child's claim, and after it
the caller's part beside the output. -/
abbrev Interaction.inProduct {Part : Type}
    (child : Interaction Message CoinType Coin Claim Transcript Output) :
    Interaction Message CoinType Coin (Part × Claim) Transcript (Part × Output) :=
  child.inFrame Prod.snd fun frame _ output => (frame.1, output)

/-- The frame after a child's output fixed by acceptance is fixed by the acceptance of the child
in the frame. -/
theorem Interaction.inFrame_fixes {child : Interaction Message CoinType Coin Claim Transcript Output}
    {read : Claim → Transcript → Output} (fixes : child.Fixes read) (claimOf : Frame → Claim)
    (put : Frame → Transcript → Output → After) :
    (child.inFrame claimOf put).Fixes fun frame transcript =>
      put frame transcript (read (claimOf frame) transcript) := by
  rintro frame transcript after ⟨output, accepted, rfl⟩
  exact congrArg (put frame transcript) (fixes _ _ _ accepted)

/-- **Two children in step, carried in a frame**, agree there: their hearings at the claim read off
the frame are in step at a relation of their transcripts, at which they accept the same outputs
and the two puts give the same frame after. -/
theorem Interaction.inFrame_agreeAt [DecidableEq CoinType] {Later : Type}
    {child : Interaction Message CoinType Coin Claim Transcript Output}
    {other : Interaction Message CoinType Coin Claim Later Output}
    {claimOf : Frame → Claim} {put : Frame → Transcript → Output → After}
    {putOther : Frame → Later → Output → After} {frame : Frame}
    {related : Transcript → Later → Prop}
    (inStep : Hearing.InStep related (child.hearing (claimOf frame))
      (other.hearing (claimOf frame)))
    (accepts : ∀ transcript later, related transcript later → ∀ output,
      child.accepts (claimOf frame) transcript output ↔ other.accepts (claimOf frame) later output)
    (puts : ∀ transcript later, related transcript later → ∀ output,
      put frame transcript output = putOther frame later output) :
    (child.inFrame claimOf put).AgreeAt frame (other.inFrame claimOf putOther) :=
  Interaction.agreeAt_iff.mpr (inStep.weaken fun transcript later holds after => by
    simp only [Interaction.inFrame]
    constructor
    · rintro ⟨output, accepted, rfl⟩
      exact ⟨output, (accepts transcript later holds output).mp accepted,
        puts transcript later holds output⟩
    · rintro ⟨output, accepted, rfl⟩
      exact ⟨output, (accepts transcript later holds output).mpr accepted,
        (puts transcript later holds output).symm⟩)

/-- **A child carried in a frame at a put that does not read its output, closed by that put**,
is the child carried in the frame at what is read off the put: the last observation of a call is
a put of the call. -/
theorem Interaction.observed_inFrame {Read : Type}
    (child : Interaction Message CoinType Coin Claim Transcript Output) (claimOf : Frame → Claim)
    (next : Frame → Transcript → After) (gives : After → Read) :
    (child.inFrame claimOf fun frame transcript _ => next frame transcript).observed next gives =
      child.inFrame claimOf fun frame transcript _ => gives (next frame transcript) := by
  simp only [Interaction.observed, Interaction.inFrame, Interaction.mk.injEq, true_and]
  funext frame transcript read
  exact propext ⟨fun ⟨⟨output, accepted, _⟩, same⟩ => ⟨output, accepted, same⟩,
    fun ⟨output, accepted, same⟩ => ⟨⟨output, accepted, trivial⟩, same⟩⟩

/-- **A child carried in a frame agrees with itself at a put of the output that a function
selects**: where an output function selects, the frame after may be put from what the function
reads off the transcript in place of the output accepted. -/
theorem Interaction.inFrame_selected [DecidableEq CoinType]
    {child : Interaction Message CoinType Coin Claim Transcript Output}
    {read : Claim → Transcript → Output} (selects : child.Selects read) (claimOf : Frame → Claim)
    (put : Frame → Transcript → Output → After) :
    (child.inFrame claimOf put).Agree
      (child.inFrame claimOf fun frame transcript _ =>
        put frame transcript (read (claimOf frame) transcript)) := by
  refine Interaction.agree_of_agreeAt fun frame => Interaction.agreeAt_iff.mpr
    ((Hearing.InStep.refl (child.hearing (claimOf frame))).reached.weaken ?_)
  rintro transcript _ ⟨rfl, path, reached, -⟩ after
  constructor
  · rintro ⟨output, accepted, rfl⟩
    exact ⟨output, accepted,
      congrArg (put frame transcript) (selects _ path transcript output reached accepted).symm⟩
  · rintro ⟨output, accepted, rfl⟩
    exact ⟨output, accepted,
      congrArg (put frame transcript) (selects _ path transcript output reached accepted)⟩

/-- The backward maps in a frame: the child's on its candidate, the caller's part kept, and at
the end the child's at the output read back off the frame before and the frame after. -/
def Backward.inFrame {Witness OutputWitness Candidate Part Given : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claimOf : Frame → Claim) (outputOf : Frame → After → Output)
    (unpack : Given → Part × OutputWitness) :
    Backward Message CoinType Coin Frame After (Part × Witness) Given (Part × Candidate) where
  step frame path step candidate :=
    (back.step (claimOf frame) path step candidate.2).map (candidate.1, ·)
  first frame candidate := (back.first (claimOf frame) candidate.2).map (candidate.1, ·)
  last frame path after packed :=
    (back.last (claimOf frame) path (outputOf frame after) (unpack packed).2).map
      ((unpack packed).1, ·)

/-- Along a segment, the backward maps in a frame are the child's, the caller's part kept. -/
theorem Backward.inFrame_along {Witness OutputWitness Candidate Part Given : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claimOf : Frame → Claim) (outputOf : Frame → After → Output)
    (unpack : Given → Part × OutputWitness)
    (frame : Frame) (before segment : Path Message CoinType Coin) (candidate : Part × Candidate) :
    (back.inFrame claimOf outputOf unpack).along frame before segment candidate =
      (back.along (claimOf frame) before segment candidate.2).map (candidate.1, ·) := by
  induction segment generalizing before with
  | nil => rfl
  | cons step rest inner =>
    rw [Backward.along, inner, Backward.along]
    cases back.along (claimOf frame) (before ++ [step]) rest candidate.2 <;> rfl

variable [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
  {child : Interaction Message CoinType Coin Claim Transcript Output}
  {Witness OutputWitness Part Given : Type} {relationIn : Claim → Witness → Prop}
  {relationOut : Output → OutputWitness → Prop}

/-- **A child's export in a frame.** The relation of the frame is what the caller owes on it
with the child's relation at the claim read off it; at the end, the caller's output relation of
the frame after gives what the caller owed and the child's output relation at the output read
back off the frame before and the frame after. Both are asked only at an output that the child
accepts at an end that a path reaches. The candidates keep the caller's part, and the errors
are the child's. -/
noncomputable def Export.inFrame (evidence : Export child relationIn relationOut)
    (claimOf : Frame → Claim) (put : Frame → Transcript → Output → After)
    (outputOf : Frame → After → Output) (reads : ∀ frame path transcript output,
      (child.hearing (claimOf frame)).advance path = some (.done transcript) →
      child.accepts (claimOf frame) transcript output →
      outputOf frame (put frame transcript output) = output)
    (owed : Frame → Part → Prop) (relationAfter : After → Given → Prop)
    (unpack : Given → Part × OutputWitness)
    (gives : ∀ frame path transcript output packed,
      (child.hearing (claimOf frame)).advance path = some (.done transcript) →
      child.accepts (claimOf frame) transcript output →
      relationAfter (put frame transcript output) packed →
      owed frame (unpack packed).1 ∧ relationOut output (unpack packed).2) :
    Export (child.inFrame claimOf put)
      (fun frame (witness : Part × Witness) => owed frame witness.1 ∧
        relationIn (claimOf frame) witness.2) relationAfter where
  Candidate := Part × evidence.Candidate
  back := evidence.back.inFrame claimOf outputOf unpack
  error frame path := evidence.error (claimOf frame) path
  record := {
    holds := fun frame path candidate =>
      owed frame candidate.1 ∧ evidence.record.holds (claimOf frame) path candidate.2
    start := by
      rintro frame ⟨part, candidate⟩ ⟨owes, held⟩
      obtain ⟨witness, found, related⟩ := evidence.record.start (claimOf frame) candidate held
      exact ⟨(part, witness), by simp [Backward.inFrame, found], owes, related⟩
    heard := by
      rintro frame path message ⟨part, candidate⟩ ⟨owes, held⟩
      obtain ⟨before, found, kept⟩ := evidence.record.heard (claimOf frame) path message candidate held
      exact ⟨(part, before), by simp [Backward.inFrame, found], owes, kept⟩
    finish := by
      rintro frame path transcript after packed reached ⟨output, accepted, rfl⟩ related
      obtain ⟨owes, outputRelated⟩ := gives frame path transcript output packed reached accepted
        related
      obtain ⟨candidate, found, held⟩ := evidence.record.finish (claimOf frame) path transcript
        output (unpack packed).2 reached accepted outputRelated
      exact ⟨((unpack packed).1, candidate), by
        simp [Backward.inFrame, reads frame path transcript output reached accepted, found], owes,
        held⟩
    bound := by
      intro frame path hearing reached atCoin
      refine le_trans (prEvent_mono_of_support _ _ _ ?_)
        (evidence.record.bound (claimOf frame) path hearing reached atCoin)
      rintro drawn _ ⟨⟨part, candidate⟩, ⟨owes, held⟩, lost⟩
      refine ⟨candidate, held, ?_⟩
      rintro ⟨before, found, kept⟩
      exact lost ⟨(part, before), by simp [Backward.inFrame_along, found], owes, kept⟩ }

/-- **A child's record of completeness in a frame.** The child's prover at the claim read off the
frame, with the child's witness; the witness carried is packed with the caller's part, and what
the caller owed with the child's output relation gives the caller's output relation of the frame
after. The output of the frame is the frame after at the child's output. -/
noncomputable def Complete.inFrame {read : Claim → Transcript → Output} {failure : ENNReal}
    (complete : Complete child read relationIn relationOut failure)
    (claimOf : Frame → Claim) (put : Frame → Transcript → Output → After)
    (owed : Frame → Part → Prop) (relationAfter : After → Given → Prop)
    (pack : Part → OutputWitness → Given)
    (gives : ∀ frame transcript output part witness, owed frame part →
      relationOut output witness → relationAfter (put frame transcript output) (pack part witness)) :
    Complete (child.inFrame claimOf put)
      (fun frame transcript => put frame transcript (read (claimOf frame) transcript))
      (fun frame (witness : Part × Witness) => owed frame witness.1 ∧
        relationIn (claimOf frame) witness.2) relationAfter failure where
  speak frame witness := complete.speak (claimOf frame) witness.2
  carry frame witness path := (complete.carry (claimOf frame) witness.2 path).map (pack witness.1)
  fails frame witness related := by
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      (complete.fails (claimOf frame) witness.2 related.2)
    rintro (_ | ⟨path, transcript⟩) _ failed
    · simp [Interaction.passes]
    rintro ⟨accepted, outputWitness, carried, holds⟩
    exact failed ⟨⟨_, accepted, rfl⟩, pack witness.1 outputWitness,
      by simp only [carried, Option.map_some],
      gives frame transcript _ witness.1 outputWitness related.1 holds⟩

/-- **A record of completeness crosses the last observation.** The part's record, read by the
frame that follows each transcript, gives the record of the part closed by that frame and what
is read off it, where a witness of the frame after gives, through a function, a witness of what
is read: the prover and the error are the same. -/
def Complete.observed {part : Interaction Message CoinType Coin Claim Transcript After}
    {next : Claim → Transcript → After} {relationAfter : After → Given → Prop}
    {failure : ENNReal} {Read Other : Type}
    (complete : Complete part next relationIn relationAfter failure) (gives : After → Read)
    (relationRead : Read → Other → Prop) (change : Given → Other)
    (holds : ∀ after witness, relationAfter after witness →
      relationRead (gives after) (change witness)) :
    Complete (part.observed next gives) (fun claim transcript => gives (next claim transcript))
      relationIn relationRead failure where
  speak := complete.speak
  carry claim witness path := (complete.carry claim witness path).map change
  fails claim witness related := by
    refine le_trans (prEvent_mono_of_support _ _ _ ?_) (complete.fails claim witness related)
    rintro (_ | ⟨path, transcript⟩) _ failed
    · simp [Interaction.passes]
    rintro ⟨accepted, given, carried, held⟩
    exact failed ⟨⟨accepted, rfl⟩, change given, by simp only [carried, Option.map_some],
      holds _ _ held⟩

/-- The backward maps of a part closed by its last observation: at the end, the frame that
follows the transcript of the path is the part's output, and a witness of what is read off it is
taken to one of the frame through a function; every step and the first are the part's. -/
def Backward.observed {Candidate Read Other : Type}
    (back : Backward Message CoinType Coin Claim After Witness Given Candidate)
    (part : Interaction Message CoinType Coin Claim Transcript After)
    (next : Claim → Transcript → After) (change : After → Other → Given) :
    Backward Message CoinType Coin Claim Read Witness Other Candidate where
  step := back.step
  first := back.first
  last claim path _ witness :=
    match (part.hearing claim).advance path with
    | some (.done transcript) =>
      back.last claim path (next claim transcript) (change (next claim transcript) witness)
    | _ => none

omit [∀ type, SampleableType (Coin type)] in
/-- Along every segment the backward maps of the closed part are the part's: the end is not on
a segment. -/
theorem Backward.observed_along {Candidate Read Other : Type}
    (back : Backward Message CoinType Coin Claim After Witness Given Candidate)
    (part : Interaction Message CoinType Coin Claim Transcript After)
    (next : Claim → Transcript → After) (change : After → Other → Given) (claim : Claim) :
    ∀ (before segment : Path Message CoinType Coin) (candidate : Candidate),
      (back.observed (Read := Read) part next change).along claim before segment candidate =
        back.along claim before segment candidate
  | _, [], _ => rfl
  | before, step :: rest, candidate => by
    rw [Backward.along, Backward.along,
      Backward.observed_along back part next change claim (before ++ [step]) rest candidate]
    rfl

/-- **An export crosses the last observation.** The part's export gives the export of the part
closed by the frame that follows each transcript and what is read off it, where a witness of
what is read gives, through a function, a witness of the frame: the same candidates, predicate
and error. -/
def Export.observed {part : Interaction Message CoinType Coin Claim Transcript After}
    {relationAfter : After → Given → Prop} {Read Other : Type}
    (evidence : Export part relationIn relationAfter) (next : Claim → Transcript → After)
    (gives : After → Read) (relationRead : Read → Other → Prop) (change : After → Other → Given)
    (holds : ∀ after witness, relationRead (gives after) witness →
      relationAfter after (change after witness)) :
    Export (part.observed next gives) relationIn relationRead where
  Candidate := evidence.Candidate
  back := evidence.back.observed part next change
  error := evidence.error
  record := {
    holds := evidence.record.holds
    start := evidence.record.start
    heard := evidence.record.heard
    finish := fun claim path transcript read witness reached accepted related => by
      obtain ⟨candidate, found, held⟩ := evidence.record.finish claim path transcript
        (next claim transcript) (change (next claim transcript) witness) reached accepted.1
        (holds _ _ (accepted.2 ▸ related))
      refine ⟨candidate, ?_, held⟩
      have reachedPart : (part.hearing claim).advance path = some (.done transcript) := reached
      simp only [Backward.observed, reachedPart]
      exact found
    bound := fun claim path hearing reached atCoin => by
      simp only [Backward.observed_along]
      exact evidence.record.bound claim path hearing reached atCoin }

end

end Demonstrandum
