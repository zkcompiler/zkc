module

public import Demonstrandum.Theory.Compose.Seq

/-!
# What a protocol exports for reuse

A protocol that another invokes gives the invoker what the invoker's lemma needs of it: the
interaction that its verifier hears and decides, the function that gives its output claim
from its claim and transcript, the round-by-round record of the interaction with its backward
maps and the error of each block, and a bound on the number of blocks of a run, which the
route to a deployed bound counts. The relations of the claim and of the output are
parameters, so that two exports meet at one relation when the output relation of the first is
the input relation of the second.

The output is a function of what the verifier heard: the decision accepts at most the output
that the function gives. The invoker reads the child's output claim off the transcript with
that function and states its next part at that claim.

Who the verifier of the child is in the invoker is not part of an export: it is a condition
on the invoker's role map at the site of the invocation, which the description states over
its data (`DescriptionSignature.protects`).

Two exports in sequence are an export: the interaction, the backward maps, the error and the
record of the sequence, with the outputs composed and the numbers of blocks added.

SKELETON: real. Owed: the export of a description, read off its checked verifier and its
decision.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- What a protocol exports so that an invoker can use its lemma: its interaction, the
function that gives its output, its record and a bound on its blocks, at the relations of its
claim and of its output. -/
structure Export (Message CoinType : Type) (Coin : CoinType → Type) [DecidableEq CoinType]
    [∀ type, SampleableType (Coin type)] (Claim Output Witness OutputWitness : Type)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop) where
  /-- What the verifier hears and draws. -/
  Transcript : Type
  /-- The candidate witnesses of the record. -/
  Candidate : Type
  /-- What the verifier hears and draws, and what its decision accepts. -/
  interaction : Interaction Message CoinType Coin Claim Transcript Output
  /-- The output claim that the verifier reads off its claim and transcript. -/
  output : Claim → Transcript → Output
  /-- The decision accepts at most the output that the function gives. -/
  functional : ∀ claim transcript result, interaction.accepts claim transcript result →
    result = output claim transcript
  /-- The backward maps of the record. -/
  back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate
  /-- The error of each position of a path. -/
  error : Claim → Path Message CoinType Coin → ENNReal
  /-- The round-by-round record of the interaction. -/
  record : RoundByRound interaction relationIn relationOut back error
  /-- The most blocks of a run. -/
  blocks : Nat
  /-- No run has more blocks. -/
  atMost : ∀ claim, (interaction.hearing claim).blocksAtMost blocks

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)] {Claim Middle Output Witness MiddleWitness
    OutputWitness : Type}
  {relationIn : Claim → Witness → Prop} {relationMiddle : Middle → MiddleWitness → Prop}
  {relationOut : Output → OutputWitness → Prop}

/-- Two exports in sequence, the second at the output of the first. -/
noncomputable def Export.seq
    (first : Export Message CoinType Coin Claim Middle Witness MiddleWitness relationIn
      relationMiddle)
    (second : Export Message CoinType Coin Middle Output MiddleWitness OutputWitness
      relationMiddle relationOut) :
    Export Message CoinType Coin Claim Output Witness OutputWitness relationIn relationOut where
  Transcript := first.Transcript × second.Transcript
  Candidate := first.Candidate ⊕ second.Candidate
  interaction := first.interaction.seq first.output second.interaction
  output claim transcript := second.output (first.output claim transcript.1) transcript.2
  functional _ transcript _ accepted := second.functional _ transcript.2 _ accepted.2
  back := Backward.seq first.interaction first.output first.back second.back
  error := first.interaction.seqError first.output second.interaction first.error second.error
  record := first.record.seq first.output second.record
  blocks := first.blocks + second.blocks
  atMost := Interaction.seq_blocksAtMost first.atMost second.atMost

end

end Demonstrandum
