module

public import Demonstrandum.Theory.Compose.Export
public import Demonstrandum.Theory.Compose.Complete

/-!
# Records of an interaction whose acceptance settles the relation

Some steps of a protocol decide on what they hold and not on what they hear: a computation, a
told check, the frame entered at a claim or left with an output. Their records need no
predicate along the path.

**Soundness.** Where every output that the interaction accepts, at an end that a path reaches,
with a witness of the output relation gives, through a function, a witness of the claim
(`Export.ofAccepts`), the export is
perfect: the candidate is the witness, the predicate is the relation at the claim whatever the
path, the backward maps keep the candidate along every step (`Backward.pulled_along`), and at
the end take the output's witness to the claim's. No block of coins can then lose the predicate,
so the error is zero at every position, coins or not.

**Completeness.** An interaction that hears nothing (`Complete.ofDone`) has an honest run that is
its one end: where the relation gives acceptance of the output read at that end and a witness of
the output relation carried there, the record is perfect, with a prover that says nothing.

**Another output relation, read at the accepted ends.** A caller that drops a child's output
asks the child's record at an output relation that every output meets, and one that reads it
asks another. An export changes its output relation (`Export.changeOutput`) where, at every end
that a path reaches and every output accepted there, a witness of the new relation gives,
through a function of the claim, the path and the output, a witness of the old: the candidates,
the predicate and the error stay, and only the last backward map reads through the function,
which no segment reaches (`Backward.changeLast_along`). A record of completeness changes it
forward (`Complete.changeOutput`): where, at every end that a path reaches at which the output
read there is accepted, a witness of the old relation gives one of the new through a function of
the claim and the path, the prover and the error stay and the witness carried is taken through
the function, since the honest run ends only at ends that its path reaches. Both rules read
only the accepted ends: an output relation that some value meets and no accepted end gives
cannot be dropped, and an export that dropped it may be false.

**Another input relation.** A record composed of parts carries the witnesses of its parts side
by side. An export changes its input relation forward (`Export.changeInput`), where a witness of
the old relation gives one of the new through a function of the claim, and a record of
completeness changes it backward (`Complete.changeInput`); the first backward map alone reads
through the function (`Backward.changeFirst_along`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Transcript Output Witness OutputWitness : Type}

/-- The backward maps of an acceptance that settles the relation: a witness is its own candidate
along every step, and at the end the witness that a function pulls back from the output and its
witness. -/
def Backward.pulled (pull : Claim → Output → OutputWitness → Witness) :
    Backward Message CoinType Coin Claim Output Witness OutputWitness Witness where
  step _ _ _ witness := some witness
  first _ witness := some witness
  last claim _ output witness := some (pull claim output witness)

/-- Along every segment the pulled backward maps keep the candidate. -/
theorem Backward.pulled_along (pull : Claim → Output → OutputWitness → Witness) (claim : Claim) :
    ∀ (before segment : Path Message CoinType Coin) (witness : Witness),
      (Backward.pulled pull).along claim before segment witness = some witness
  | _, [], _ => rfl
  | before, _ :: rest, witness => by
    rw [Backward.along, Backward.pulled_along pull claim (before ++ _) rest witness]
    rfl

variable [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
  {interaction : Interaction Message CoinType Coin Claim Transcript Output}
  {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}

/-- **The export of an interaction whose acceptance settles the relation**: where an output
accepted at an end that a path reaches, with a witness of the output relation, gives, through
`pull`, a witness of the claim, the export at the pulled backward maps has no error. -/
def Export.ofAccepts (pull : Claim → Output → OutputWitness → Witness)
    (settles : ∀ claim path transcript output witness,
      (interaction.hearing claim).advance path = some (.done transcript) →
      interaction.accepts claim transcript output → relationOut output witness →
        relationIn claim (pull claim output witness)) :
    Export interaction relationIn relationOut where
  Candidate := Witness
  back := Backward.pulled pull
  error _ _ := 0
  record := {
    holds := fun claim _ witness => relationIn claim witness
    start := fun _ witness held => ⟨witness, rfl, held⟩
    heard := fun _ _ _ witness held => ⟨witness, rfl, held⟩
    finish := fun claim path transcript output witness reached accepted related =>
      ⟨pull claim output witness, rfl,
        settles claim path transcript output witness reached accepted related⟩
    bound := by
      intro claim path hearing _ _
      refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr ?_)
      rintro drawn _ ⟨witness, held, lost⟩
      exact lost ⟨witness, Backward.pulled_along pull claim path drawn.1 witness, held⟩ }

/-- **The record of completeness of an interaction that hears nothing**: at each claim its
hearing is done with a transcript, and the relation gives the acceptance of the output read
there and a witness of the output relation, which the prover, saying nothing, carries. -/
def Complete.ofDone {read : Claim → Transcript → Output} (transcriptOf : Claim → Transcript)
    (done : ∀ claim, interaction.hearing claim = .done (transcriptOf claim))
    (carry : Claim → Witness → OutputWitness)
    (passes : ∀ claim witness, relationIn claim witness →
      interaction.accepts claim (transcriptOf claim) (read claim (transcriptOf claim)) ∧
        relationOut (read claim (transcriptOf claim)) (carry claim witness)) :
    Complete interaction read relationIn relationOut 0 where
  speak _ _ _ := none
  carry claim witness _ := some (carry claim witness)
  fails claim witness related := by
    obtain ⟨accepted, holds⟩ := passes claim witness related
    rw [done claim]
    simp [Hearing.honest, Interaction.passes, accepted, holds]

/-! ## Another output relation, read at the accepted ends -/

/-- The backward maps with another witness of the output: at the end, a witness of the other
output relation is taken to one of this one through a function of the claim, the path and the
output, and then back as before; every step and the first are the same. -/
def Backward.changeLast {Candidate Other : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (change : Claim → Path Message CoinType Coin → Output → Other → OutputWitness) :
    Backward Message CoinType Coin Claim Output Witness Other Candidate where
  step := back.step
  first := back.first
  last claim path output witness := back.last claim path output (change claim path output witness)

omit [DecidableEq CoinType] [∀ type, SampleableType (Coin type)] in
/-- Along every segment the backward maps with another witness of the output are the same: the
end is not on a segment. -/
theorem Backward.changeLast_along {Candidate Other : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (change : Claim → Path Message CoinType Coin → Output → Other → OutputWitness)
    (claim : Claim) :
    ∀ (before segment : Path Message CoinType Coin) (candidate : Candidate),
      (back.changeLast change).along claim before segment candidate =
        back.along claim before segment candidate
  | _, [], _ => rfl
  | before, step :: rest, candidate => by
    rw [Backward.along, Backward.along,
      Backward.changeLast_along back change claim (before ++ [step]) rest candidate]
    rfl

/-- **An export at another output relation, read at the accepted ends.** Where, at every end
that a path reaches and every output accepted there, a witness of the other output relation
gives, through a function of the claim, the path and the output, a witness of this one, the
export gives one at the other relation: the same candidates, predicate and error, and at the end
the witness taken through the function. An output relation that some value meets and that no
accepted end gives cannot be left out this way. -/
def Export.changeOutput {Other : Type} {relationOther : Output → Other → Prop}
    (evidence : Export interaction relationIn relationOut)
    (change : Claim → Path Message CoinType Coin → Output → Other → OutputWitness)
    (gives : ∀ claim path transcript output witness,
      (interaction.hearing claim).advance path = some (.done transcript) →
      interaction.accepts claim transcript output → relationOther output witness →
        relationOut output (change claim path output witness)) :
    Export interaction relationIn relationOther where
  Candidate := evidence.Candidate
  back := evidence.back.changeLast change
  error := evidence.error
  record := {
    holds := evidence.record.holds
    start := evidence.record.start
    heard := evidence.record.heard
    finish := fun claim path transcript output witness reached accepted related =>
      evidence.record.finish claim path transcript output _ reached accepted
        (gives claim path transcript output witness reached accepted related)
    bound := fun claim path hearing reached atCoin => by
      simp only [Backward.changeLast_along]
      exact evidence.record.bound claim path hearing reached atCoin }

/-- The export at another output relation has the error of the export. -/
theorem Export.changeOutput_error {Other : Type} {relationOther : Output → Other → Prop}
    (evidence : Export interaction relationIn relationOut)
    (change : Claim → Path Message CoinType Coin → Output → Other → OutputWitness)
    (gives : ∀ claim path transcript output witness,
      (interaction.hearing claim).advance path = some (.done transcript) →
      interaction.accepts claim transcript output → relationOther output witness →
        relationOut output (change claim path output witness)) :
    (evidence.changeOutput change gives).error = evidence.error :=
  rfl

/-- **A record of completeness at another output relation, read at the accepted ends.** Where,
at every end that a path reaches at which the output read there is accepted, a witness of this
output relation gives, through a function of the claim and the path, a witness of the other at
that output, the record gives one at the other relation: the same prover and error, and the
witness carried taken through the function. -/
def Complete.changeOutput {read : Claim → Transcript → Output} {failure : ENNReal} {Other : Type}
    {relationOther : Output → Other → Prop}
    (complete : Complete interaction read relationIn relationOut failure)
    (change : Claim → Path Message CoinType Coin → OutputWitness → Other)
    (gives : ∀ claim path transcript witness,
      (interaction.hearing claim).advance path = some (.done transcript) →
      interaction.accepts claim transcript (read claim transcript) →
      relationOut (read claim transcript) witness →
        relationOther (read claim transcript) (change claim path witness)) :
    Complete interaction read relationIn relationOther failure where
  speak := complete.speak
  carry claim witness path := (complete.carry claim witness path).map (change claim path)
  fails claim witness related := by
    refine le_trans (prEvent_mono_of_support _ _ _ fun ended inside failed => ?_)
      (complete.fails claim witness related)
    rcases ended with _ | ⟨path, transcript⟩
    · simp [Interaction.passes]
    rintro ⟨accepted, outputWitness, carried, holds⟩
    exact failed ⟨accepted, change claim path outputWitness, by simp [carried],
      gives claim path transcript outputWitness
        (Hearing.honest_reaches _ _ path transcript inside) accepted holds⟩

/-- The record at another output relation has the prover of the record, and carries the
record's witness through the function. -/
theorem Complete.changeOutput_speak_carry {read : Claim → Transcript → Output} {failure : ENNReal}
    {Other : Type} {relationOther : Output → Other → Prop}
    (complete : Complete interaction read relationIn relationOut failure)
    (change : Claim → Path Message CoinType Coin → OutputWitness → Other)
    (gives : ∀ claim path transcript witness,
      (interaction.hearing claim).advance path = some (.done transcript) →
      interaction.accepts claim transcript (read claim transcript) →
      relationOut (read claim transcript) witness →
        relationOther (read claim transcript) (change claim path witness)) :
    (complete.changeOutput change gives).speak = complete.speak ∧
      ∀ claim witness path, (complete.changeOutput change gives).carry claim witness path =
        (complete.carry claim witness path).map (change claim path) :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-! ## Another input relation -/

/-- The backward maps with another witness of the claim: the witness that the first map gives is
taken through a function of the claim; every step and the last are the same. -/
def Backward.changeFirst {Candidate Other : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (change : Claim → Witness → Other) :
    Backward Message CoinType Coin Claim Output Other OutputWitness Candidate where
  step := back.step
  first claim candidate := (back.first claim candidate).map (change claim)
  last := back.last

omit [DecidableEq CoinType] [∀ type, SampleableType (Coin type)] in
/-- Along every segment the backward maps with another witness of the claim are the same: the
start is not on a segment. -/
theorem Backward.changeFirst_along {Candidate Other : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (change : Claim → Witness → Other) (claim : Claim) :
    ∀ (before segment : Path Message CoinType Coin) (candidate : Candidate),
      (back.changeFirst change).along claim before segment candidate =
        back.along claim before segment candidate
  | _, [], _ => rfl
  | before, step :: rest, candidate => by
    rw [Backward.along, Backward.along,
      Backward.changeFirst_along back change claim (before ++ [step]) rest candidate]
    rfl

/-- **An export at another input relation.** Where a witness of the claim gives, through a
function of the claim, a witness of the other relation, the export gives one at the other
relation: the same candidates, predicate and error, and at the start the witness taken through
the function. -/
def Export.changeInput {Other : Type} {relationOther : Claim → Other → Prop}
    (evidence : Export interaction relationIn relationOut) (change : Claim → Witness → Other)
    (gives : ∀ claim witness, relationIn claim witness →
      relationOther claim (change claim witness)) :
    Export interaction relationOther relationOut where
  Candidate := evidence.Candidate
  back := evidence.back.changeFirst change
  error := evidence.error
  record := {
    holds := evidence.record.holds
    start := fun claim candidate held => by
      obtain ⟨witness, found, related⟩ := evidence.record.start claim candidate held
      exact ⟨change claim witness, by simp only [Backward.changeFirst, found, Option.map_some],
        gives claim witness related⟩
    heard := evidence.record.heard
    finish := evidence.record.finish
    bound := fun claim path hearing reached atCoin => by
      simp only [Backward.changeFirst_along]
      exact evidence.record.bound claim path hearing reached atCoin }

/-- **A record of completeness at another input relation.** Where a witness of the other
relation gives, through a function of the claim, a witness of this one, the record gives one at
the other relation: the prover and the witness carried are the record's at the witness taken
through the function, and the error is the same. -/
def Complete.changeInput {read : Claim → Transcript → Output} {failure : ENNReal} {Other : Type}
    {relationOther : Claim → Other → Prop}
    (complete : Complete interaction read relationIn relationOut failure)
    (change : Claim → Other → Witness)
    (gives : ∀ claim witness, relationOther claim witness →
      relationIn claim (change claim witness)) :
    Complete interaction read relationOther relationOut failure where
  speak claim witness := complete.speak claim (change claim witness)
  carry claim witness := complete.carry claim (change claim witness)
  fails claim witness related :=
    complete.fails claim (change claim witness) (gives claim witness related)

end

end Demonstrandum
