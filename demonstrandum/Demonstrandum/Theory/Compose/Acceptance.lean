module

public import Demonstrandum.Theory.Line.Verifier
public import Demonstrandum.Theory.Oracle
import VCVio.EvalDist.ProbabilityBounds

/-!
# A record at acceptance

A protocol with an output reduces its claim to the output, and its record says so: a witness
of an accepted output gives back a witness of the claim, but for the error of a block. A
deployed route and the line's theorem read less of a decision: only whether it accepts, with
nothing extracted. The interaction at its acceptance (`Interaction.acceptance`) decides
where the decision accepts with some output; where the output is checked afterwards, as a told
check of the last claim of a loop reads it, the record gives the record of the interaction that
accepts only an output that has a witness (`RoundByRound.acceptedWhere`), with no hypothesis. An
interaction with no output and the output relation that always holds is the case of a whole
protocol. The interaction at names with its output forgotten, read ideally, accepts where the
ideal interaction accepts with some output (`NamedInteraction.acceptance_ideal_accepts`). The
records at acceptance that these give are in `Demonstrandum.Theory.Compose.Inside`: an
interaction that hears alike and accepts no more is inside the other, and a record carries to an
interaction inside.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Transcript Output Witness OutputWitness Candidate : Type}

/-- An interaction that says only whether it accepts: it hears as the interaction does and
accepts a transcript where the interaction accepts it with some output. -/
def Interaction.acceptance (interaction : Interaction Message CoinType Coin Claim Transcript Output) :
    Interaction Message CoinType Coin Claim Transcript Unit where
  hearing := interaction.hearing
  accepts claim transcript _ := ∃ result, interaction.accepts claim transcript result

section Record

variable [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
  {interaction : Interaction Message CoinType Coin Claim Transcript Output}
  {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
  {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
  {error : Claim → Path Message CoinType Coin → ENNReal}

/-- An interaction that says only whether it accepts with an output that passes a check: it
hears as the interaction does and accepts a transcript where the interaction accepts it with an
output that passes. A told check of the output, read by the protocol that follows, is such a
check. -/
def Interaction.acceptedWhere
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (check : Output → Prop) : Interaction Message CoinType Coin Claim Transcript Unit where
  hearing := interaction.hearing
  accepts claim transcript _ :=
    ∃ result, interaction.accepts claim transcript result ∧ check result

/-- **The record of a checked output.** A record of an interaction with an output gives the
record of the interaction that accepts only an output with a witness of the output relation: a
claim with a witness is reduced to acceptance, with the unit backward maps and the same error.
A candidate of the new record holds where some candidate of the record holds. -/
def RoundByRound.acceptedWhere
    (sound : RoundByRound interaction relationIn relationOut back error) :
    RoundByRound (interaction.acceptedWhere fun result => ∃ witness, relationOut result witness)
      (fun claim (_ : Unit) => ∃ witness, relationIn claim witness) (fun _ (_ : Unit) => True)
      (Backward.unit Message CoinType Coin Claim) error where
  holds claim path _ := ∃ candidate, sound.holds claim path candidate
  start claim _ held := by
    obtain ⟨candidate, held⟩ := held
    obtain ⟨witness, _, related⟩ := sound.start claim candidate held
    exact ⟨(), rfl, witness, related⟩
  heard claim path message _ held := by
    obtain ⟨candidate, held⟩ := held
    obtain ⟨before, _, kept⟩ := sound.heard claim path message candidate held
    exact ⟨(), rfl, before, kept⟩
  finish claim path transcript _ _ reached accepted _ := by
    obtain ⟨result, accepted, witness, related⟩ := accepted
    obtain ⟨candidate, _, held⟩ :=
      sound.finish claim path transcript result witness reached accepted related
    exact ⟨(), rfl, candidate, held⟩
  bound claim path hearing reached atCoin := by
    refine le_trans (prEvent_mono_of_support _ _ _ fun drawn _ event => ?_)
      (sound.bound claim path hearing reached atCoin)
    obtain ⟨_, ⟨candidate, held⟩, lost⟩ := event
    exact ⟨candidate, held, fun ⟨before, _, kept⟩ =>
      lost ⟨(), Backward.unit_along _ _ _ _, before, kept⟩⟩

end Record

/-! ## At names, read ideally -/

section Named

variable {Plain Label : Type} {Position Reply : Label → Type} {View : Type}

/-- The interaction at names with its output forgotten, read ideally, accepts where the ideal
interaction accepts with some output. -/
theorem NamedInteraction.acceptance_ideal_accepts [DecidableEq Label]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (Salt : Label → Type) {Payload : Label → Type}
    (read : (label : Label) → Payload label → Position label → Reply label) (claim : Claim)
    (transcript : View × Handles Label (Salted Salt Payload)) :
    (names.acceptance.ideal Salt read).accepts claim transcript () ↔
      (names.ideal Salt read).acceptance.accepts claim transcript () := by
  simp only [NamedInteraction.ideal, NamedInteraction.acceptance, AskingInteraction.answered,
    NamedInteraction.over, Interaction.acceptance, decideWith_map, OptionT.run_map,
    simulateQ_map]
  constructor
  · intro accepted
    cases found : (simulateQ (reads read)
        (decideWith (byPosition transcript.2) (names.decision claim transcript.1)).run).run with
    | none => simp [found] at accepted
    | some result => exact ⟨result, rfl⟩
  · rintro ⟨result, found⟩
    simp [found]

end Named

end

end Demonstrandum
