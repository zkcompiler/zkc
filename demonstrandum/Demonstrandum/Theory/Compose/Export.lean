module

public import Demonstrandum.Theory.Compose.Iterate
public import Demonstrandum.Theory.Compose.Acceptance

/-!
# What a protocol exports for reuse

What a protocol exports is its checked description; its interaction, the function of its
output and the bound on its blocks are computed from it. The evidence of soundness is over
that computed interaction: the round-by-round record with its backward maps and the error of
each block, at the relations of the claim and of the output. The relations are parameters, so
that two exports meet at one relation when the output relation of the first is the input
relation of the second. Where the backward maps are the unit, the evidence is of soundness;
where they extract, of knowledge.

The invoker reads the child's output claim off the child's claim and transcript with a function
of the child, and states its next part at that claim. Who the verifier of the child is in the
invoker is not part of an export: it is a condition on the invoker's role map at the site of
the invocation, which the description states over its data (`DescriptionSignature.protects`).

The evidence of the parts gives the evidence of the whole, with no further hypothesis: of two
interactions in sequence (`Export.seq`), of rounds of a body where the claim of each round is
the output of the round before (`Export.iterate`), and of an interaction that accepts only an
output with a witness (`Export.acceptedWhere`); an export carries to every interaction inside
(`Export.ofInside` in `Demonstrandum.Theory.Compose.Inside`). The bounds on
blocks follow the interaction: a sequence has at most the blocks of its parts together
(`Interaction.seq_blocksAtMost`) and rounds the rounds times the blocks of a round
(`Interaction.iterate_blocksAtMost`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- **What a protocol exports**: over its computed interaction, the round-by-round record with
its candidates, backward maps and the error of each position, at the relations of its claim and
of its output. -/
structure Export {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
    [∀ type, SampleableType (Coin type)] {Claim Transcript Output Witness OutputWitness : Type}
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop) where
  /-- The candidate witnesses of the record. -/
  Candidate : Type
  /-- The backward maps of the record. -/
  back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate
  /-- The error of each position of a path. -/
  error : Claim → Path Message CoinType Coin → ENNReal
  /-- The round-by-round record of the interaction. -/
  record : RoundByRound interaction relationIn relationOut back error

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)] {Claim Middle Output Witness MiddleWitness
    OutputWitness : Type}
  {relationIn : Claim → Witness → Prop} {relationMiddle : Middle → MiddleWitness → Prop}
  {relationOut : Output → OutputWitness → Prop}

/-- Two exports in sequence, the second at the output that a function reads off the first's
claim and transcript. -/
noncomputable def Export.seq {First Second : Type}
    {first : Interaction Message CoinType Coin Claim First Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    (output : Claim → First → Middle) (former : Export first relationIn relationMiddle)
    (latter : Export second relationMiddle relationOut) :
    Export (first.seq output second) relationIn relationOut where
  Candidate := former.Candidate ⊕ latter.Candidate
  back := Backward.seq first output former.back latter.back
  error := first.seqError output second former.error latter.error
  record := former.record.seq output latter.record

/-- The error of two exports in sequence is at most the sum of bounds of their errors. -/
theorem Export.seq_error_le {First Second : Type}
    {first : Interaction Message CoinType Coin Claim First Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    {output : Claim → First → Middle} (former : Export first relationIn relationMiddle)
    (latter : Export second relationMiddle relationOut) {formerLargest latterLargest : ENNReal}
    (formerBelow : ∀ claim path, former.error claim path ≤ formerLargest)
    (latterBelow : ∀ claim path, latter.error claim path ≤ latterLargest)
    (claim : Claim) (path : Path Message CoinType Coin) :
    (Export.seq output former latter).error claim path ≤ formerLargest + latterLargest :=
  Interaction.seqError_le formerBelow latterBelow claim path

/-- The export of rounds from the export of each round, where round `round` reduces a claim
of relation `round` to one of relation `round + 1`. -/
noncomputable def Export.iterate {Transcript : Type}
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    (output : Nat → Claim → Transcript → Claim) (relation : Nat → Claim → Witness → Prop)
    (each : ∀ round, Export (body round) (relation round) (relation (round + 1)))
    (rounds first : Nat) :
    Export (Interaction.iterate body output rounds first) (relation first)
      (relation (roundAfter first rounds)) where
  Candidate := RoundsCandidate (fun round => (each round).Candidate) Witness rounds first
  back := Backward.iterate body output (fun round => (each round).back) rounds first
  error := Interaction.iterateError body output (fun round => (each round).error) rounds first
  record := RoundByRound.iterate body output relation (fun round => (each round).record) rounds
    first

/-- The export of an interaction that accepts only an output with a witness of the output
relation: soundness of the claims that have a witness, with nothing extracted. -/
def Export.acceptedWhere {Transcript : Type}
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    (evidence : Export interaction relationIn relationOut) :
    Export (interaction.acceptedWhere fun result => ∃ witness, relationOut result witness)
      (fun claim (_ : Unit) => ∃ witness, relationIn claim witness)
      (fun _ (_ : Unit) => True) where
  Candidate := Unit
  back := Backward.unit Message CoinType Coin Claim
  error := evidence.error
  record := evidence.record.acceptedWhere

end

end Demonstrandum
