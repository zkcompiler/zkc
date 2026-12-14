module

public import Demonstrandum.Theory.Interaction

/-!
# A round-by-round record over a path with no coin

A round-by-round record takes its predicate back over every heard value at no cost, and pays
an error only at the coins of a block. So along a path of heard values only, the predicate goes
back to the empty path (`RoundByRound.holds_back`), and an accepted path with no coin gives a
witness of the claim, whatever the error (`RoundByRound.coinless_perfect`): over such a path a
record is perfect soundness.

A scheme whose verifier's randomness is drawn by a setup before the prover speaks and kept
behind an encoding has, as an interaction, a hearing with no coin: the verifier hears the
proof and decides. Where some proof is accepted for a claim outside the relation, as the
proofs of a simulator with a trapdoor are, no record of soundness exists for it at any error.
Its soundness is a route from its ideal game to a problem, not a record: a record is one
constructor of that evidence, with no target, and not the only one.
-/

namespace Demonstrandum

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)]
  {Claim Transcript Output Witness OutputWitness Candidate : Type}

@[expose] public section

/-- A path with no coin: every step is a heard value. -/
def Path.NoCoin (path : Path Message CoinType Coin) : Prop :=
  ∀ step ∈ path, ∃ message, step = .heard message

end

public section

/-- Along a path of heard values only, the predicate of a record goes back to the empty path. -/
theorem RoundByRound.holds_back
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
    {error : Claim → Path Message CoinType Coin → ENNReal}
    (record : RoundByRound interaction relationIn relationOut back error) (claim : Claim) :
    ∀ (path : Path Message CoinType Coin) (candidate : Candidate),
      path.NoCoin → record.holds claim path candidate → ∃ first, record.holds claim [] first := by
  intro path
  induction path using List.reverseRecOn with
  | nil => exact fun candidate _ held => ⟨candidate, held⟩
  | append_singleton path step earlier =>
    intro candidate noCoin held
    obtain ⟨message, rfl⟩ := noCoin step (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨before, _, heldBefore⟩ := record.heard claim path message candidate held
    exact earlier before (fun step member => noCoin step (List.mem_append_left _ member))
      heldBefore

/-- **A record over a path with no coin is perfect soundness.** Whatever the error, an accepted
path with no coin gives a witness of the claim. -/
theorem RoundByRound.coinless_perfect
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
    {error : Claim → Path Message CoinType Coin → ENNReal}
    (record : RoundByRound interaction relationIn relationOut back error)
    (claim : Claim) (path : Path Message CoinType Coin) (transcript : Transcript)
    (output : Output) (witness : OutputWitness)
    (reached : (interaction.hearing claim).advance path = some (.done transcript))
    (noCoin : path.NoCoin) (accepted : interaction.accepts claim transcript output)
    (related : relationOut output witness) :
    ∃ found, relationIn claim found := by
  obtain ⟨candidate, _, held⟩ := record.finish claim path transcript output witness reached
    accepted related
  obtain ⟨first, heldFirst⟩ := record.holds_back claim path candidate noCoin held
  obtain ⟨found, _, valid⟩ := record.start claim first heldFirst
  exact ⟨found, valid⟩

end

end Demonstrandum
