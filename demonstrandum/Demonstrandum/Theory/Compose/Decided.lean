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

end

end Demonstrandum
