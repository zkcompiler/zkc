module

public import Demonstrandum.Bridge.Table.OracleTable
public import Demonstrandum.Theory.StateRestoration.Bound
public import Demonstrandum.Theory.StateRestoration.TableRuns

/-!
# From a verifier in code to a round-by-round bound

For the table service, it suffices to identify the final check on a
projected cache with replay. This includes failures to parse and draws
that give no coins. The statement allows history-dependent blocks,
outputs and extraction. The other oracles here are private draws.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {Message Kind : Type} {Coin : Kind → Type} [∀ k, SampleableType (Coin k)]
  {Claim Transcript Output Witness OutputWitness Candidate : Type}
  [DecidableEq Claim] [DecidableEq Message]

/-- The value of a submission against an arbitrary cache left by the player. -/
noncomputable def Interaction.replayScore
    (interaction : Interaction Message Kind Coin Claim Transcript Output)
    (drawing : Drawing Kind Coin)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path Message Kind Coin → Output → OutputWitness → Option Witness)
    (submission : Claim × List Message × Output × OutputWitness)
    (cache : (Cells Claim Message drawing.Seed).QueryCache) : ProbComp Bool :=
  (fun result => match result.1 with
    | none => false
    | some (path, transcript) =>
      interaction.wins relationIn relationOut extract submission.1 path transcript submission.2.2) <$>
    (replay drawing.draw
      (fun before => tableWorld ownDraws (fun _ s => s) (.inr (submission.1, before)))
      (interaction.hearing submission.1) [] submission.2.1).run ((), cache)

variable {v : Vocabulary} {X A : Type} [DecidableEq X] [DecidableEq Kind]
  {interaction : Interaction Message Kind Coin Claim Transcript Output}
  {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
  {back : Backward Message Kind Coin Claim Output Witness OutputWitness Candidate}
  {error : Claim → Path Message Kind Coin → ENNReal}

/-- An injective placement protects even queries outside the image of
the transcript encoding. The same simulation works for every player. -/
theorem OracleTable.restoration_bound (drawing : Drawing Kind Coin)
    (a : OracleTable v X drawing.Seed)
    (sound : RoundByRound interaction relationIn relationOut back error)
    (blocks : Nat) (atMost : ∀ claim, (interaction.hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest)
    (valid : a.assembly.valid = true)
    (place : X → Claim × List Message) (apart : Function.Injective place)
    (read : A → Claim × List Message × Output × OutputWitness)
    (check : A → StateT a.model.world.State ProbComp Bool)
    (same : ∀ submission cache,
      (check submission).run' (a.state (project place cache)) =
        interaction.replayScore drawing relationIn relationOut back.extract (read submission) cache) :
    (a.model.search check).bounded fun budget =>
      ((budget a.charge + blocks : Nat) : ENNReal) * (drawing.ratio * largest) := by
  intro budget player held
  let target := interaction.stateRestoration drawing relationIn relationOut back.extract
  let translatedPlayer : target.Player := fun u => read <$> translated (a.handler place) () player u
  have agrees : (a.model.search check).advantage player = target.advantage translatedPlayer := by
    refine a.advantage place valid apart check _ read ?_ player
    intro submission cache
    rw [same]
    unfold Interaction.replayScore
    conv_rhs => rw [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
    rw [map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun result => ?_
    rcases result with ⟨_ | ⟨path, transcript⟩, state, table⟩ <;> simp [Interaction.wins]
  rw [agrees]
  have within : target.within (fun key => if key = cells then budget a.charge else 0)
      translatedPlayer := a.within_budget place check _ read budget player held
  refine (sound.stateRestoration drawing blocks atMost largest below _ _ within).trans ?_
  simp

end

end Demonstrandum
