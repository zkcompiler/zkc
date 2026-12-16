module

public import Demonstrandum.Theory.Compose.Export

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

**Another output relation, read at the accepted ends.** A caller that drops a child's output
asks the child's record at an output relation that every output meets, and one that reads it
asks another. An export changes its output relation (`Export.changeOutput`) where, at every end
that a path reaches and every output accepted there, a witness of the new relation gives,
through a function of the claim, the path and the output, a witness of the old: the candidates,
the predicate and the error stay, and only the last backward map reads through the function,
which no segment reaches (`Backward.changeLast_along`). The rule reads only the accepted ends:
an output relation that some value meets and no accepted end gives cannot be dropped, and an
export that dropped it may be false.

**Another input relation.** A record composed of parts carries the witnesses of its parts side
by side. An export changes its input relation forward (`Export.changeInput`), where a witness of
the old relation gives one of the new through a function of the claim; the first backward map
alone reads through the function (`Backward.changeFirst_along`).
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

end

end Demonstrandum
