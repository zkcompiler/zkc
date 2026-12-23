module

public import Demonstrandum.Bridge.Opening.Entry

/-!
# The goal of soundness of a deployed scheme

At a goal of soundness of a checked scheme that has no reductions and no construction, and at
its generated verifier, four routes state the goal (`goal_of_deployed`): the entry from the game
of soundness to the provider's game over wire messages, the provider's transfer of that game to
the ideal game at the names and to the provider's own game, the author's evidence for the ideal
game, and the bound of the provider's game. The condition is that their composition by
`deployedFrom` has at every budget an error at most the goal's.

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload Evidence : Label → Type}
  {Claim View Output : Type} [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]
  (P : Rules prim Com Payload Position Reply Evidence)

/-- **The goal of soundness of a deployed scheme**, from the entry of its generated
verifier, the interface's transfer, the author's evidence and the bound of the commitment's game. -/
theorem goal_of_deployed {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} {claim proof witness : GroundTy}
    (programs : scheme.GeneratedVerifier v deployments verify ⟨claim, proof, witness⟩)
    {Wire Bytes : Type} [DecidableEq Bytes]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (wire : Claim → Hearing Wire CoinType Coin
      (Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (tariff : Label → Nat) (count work : Nat)
    (entry : Route (model.sound verify scheme.relation scheme.naturals claim proof witness)
      [P.overWire drawing world start classes valid wire line])
    (transfer : Route (P.overWire drawing world start classes valid wire line)
      [names.idealGame Com P.read drawing valid, P.game tariff count work world start classes])
    (evidence : Route (names.idealGame Com P.read drawing valid) [])
    (bound : Route (P.game tariff count work world start classes) [])
    (stated : ∀ budget, ∃ value,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some value ∧
        (deployedFrom P names wire line drawing world start classes valid tariff count work
          entry transfer evidence bound).error budget [] ≤ value) :
    GoalStatement deployments model scheme position := by
  exact goal_of_closed model scheme position property alone unconstructed programs entry
    (deploy transfer evidence ⟨[], bound⟩) stated

end Demonstrandum.Opening

end
