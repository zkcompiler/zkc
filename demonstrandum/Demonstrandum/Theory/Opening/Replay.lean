module

public import Demonstrandum.Theory.Opening.Resources
public import Demonstrandum.Theory.Opening.Players
public import Demonstrandum.Theory.StateRestoration.TableWorld
import Demonstrandum.Theory.Route.Draws

/-!
# One recorded play for the committed referee and the provider's referee

The compiled interaction (`Rules.compile`) is the interaction at names, positioned at commitments,
followed by its opening phase (`openingHearing`), which hears one plain value for each query of the
decision and draws no coin. `walkThenReplay` is its replay in two parts: the walk of the interaction
along the heard values to its end (`splitAtEnd`, in `Interaction.Split`), with the coins of each
block drawn from the cell at the values heard before the block, and then the replay of the opening
phase on the values after the end (`replayAfterSplit`). Where the replay of the compiled hearing
gives a path and a transcript, the path forgotten, it is `walkThenReplay` (`Rules.forget_path`),
since the opening phase does not stand at a coin when it starts (`openingHearing_hears_first`, in
`Opening.Resources`). `walkThenReplay_unfold` writes a run of `walkThenReplay` followed by a
continuation as the run of the walk and then the run of the replay after it.

The two games of the transfer are both read after one play of a given player in one world: the world
of the primitive that logs its queries, beside a table of cells that, at each cell asked, takes note
of the commitments among its first `messages` values at what the log holds
(`CommitmentPackage.logged`, `CommitmentPackage.notes`). The advantage of the committed game
(`Rules.committed`) is the chance that `walkThenReplay`, at the claim and values that the player
gives, finds a transcript at which `Rules.verdict` says yes: the check passes and the claim is not
valid (`Rules.committed_noted`). The advantage of the player built for the provider's game
(`Rules.providerPlayer`, in `Opening.Players`) in that game (`Rules.game`) is the chance that the
provider's referee (`Rules.referee`) wins at the trace of the same play and at the occurrences of
the transcript that `walkThenReplay` finds, or at no occurrence where it finds none
(`Rules.claims_noted`). The two verdicts are so read off the same play and the same replay.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable [DecidableEq Label] (P : Rules prim Com Payload Position Reply Evidence)
  (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

variable [DecidableEq Plain] [DecidableEq Claim] [∀ l, DecidableEq (Com l)]
  [∀ t, SampleableType (Coin t)]
  (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
  (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)

variable (extract : ∀ l, Com l → QueryLog prim → Payload l)
  (tariff : Label → Nat) (messages count work : Nat)

/-- The walk of the interaction at names to its end, then the replay of the queries'
transcript. Only the interaction at names draws coins. -/
noncomputable def walkThenReplay (claim : Claim) (heard : List (Heard Plain Label Com)) :
    StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache ProbComp
      (Option (Transcript Com Position Reply Evidence View Output)) :=
  splitAtEnd drawing.draw
      (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (claim, before))
      ((names.over Com).hearing claim) [] heard >>=
    replayAfterSplit drawing.draw
      (fun before => (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle
        (claim, before))
      (openingHearing format names claim)

/-- The replay of the compiled hearing, with its path forgotten, is `walkThenReplay`: the opening
phase does not stand at a coin when it starts (`openingHearing_hears_first`). -/
theorem Rules.forget_path (claim : Claim) (heard : List (Heard Plain Label Com))
    (cache : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache) :
    Option.map Prod.snd <$> (replay drawing.draw (fun before =>
        (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
      ((P.compile format names).hearing claim) [] heard).run' cache =
      (walkThenReplay format names drawing claim heard).run' cache := by
  have eq : Option.map Prod.snd <$> replay drawing.draw (fun before =>
        (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
      ((P.compile format names).hearing claim) [] heard =
      walkThenReplay format names drawing claim heard :=
    replay_bind_split (m := StateT (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache
      ProbComp) drawing.draw _ (openingHearing format names claim)
        (openingHearing_hears_first format names claim) _ [] heard
  rw [← eq]
  simp [StateT.run'_eq, StateT.run_map]

/-- The advantage of the committed game, read after one play in the world that logs the
primitive and notes commitments: the chance that `walkThenReplay` finds a transcript at which
`Rules.verdict` says yes. -/
theorem Rules.committed_noted
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (P.committed format names drawing world start classes valid).advantage player =
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
        fun played => (walkThenReplay format names drawing played.1.1
            played.1.2.1).run' played.2.2 >>=
          fun o => o.elim (pure false) fun t =>
            (P.verdict world valid played.2.1.1 played.1.1
              ([] : Path (Heard Plain Label Com) CoinType Coin) t ()).run'
                played.2.1.1}[outcome = true] := by
  unfold Rules.committed
  rw [stateRestoration_advantage, ← map_run_simulateQ_eq_of_query_map_eq _ _ _
    (CommitmentPackage.committedWorld_forget world messages) (player ()) ((start, [], []), ∅),
    bind_map_left]
  congr 2
  refine bind_congr fun played => ?_
  rw [← P.forget_path format names drawing, bind_map_left]
  refine bind_congr fun replayed => ?_
  rcases replayed with _ | ⟨path, found⟩ <;> rfl

/-- The advantage of `Rules.providerPlayer` in the provider's game, read after the same play: the
chance that `Rules.referee` wins at the play's trace and at the occurrences of the transcript
that `walkThenReplay` finds, or at none. -/
theorem Rules.claims_noted
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (P.game tariff count work world start classes).advantage
        (P.providerPlayer format names drawing messages player) =
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
        fun played => (walkThenReplay format names drawing played.1.1
            played.1.2.1).run' played.2.2 >>=
          fun o => P.referee tariff count work world played.2.1
            (o.elim [] fun t => t.2.2)}[outcome = true] := by
  simp only [Rules.game, Rules.providerPlayer, simulateQ_bind, StateT.run_bind]
  rw [run_simulateQ_extractionHandler world _ messages ?draws ?hashes ?declares]
  case draws => intro asked trace; rfl
  case hashes => intro asked trace; rfl
  case declares => intro entry trace; rfl
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  congr 2
  refine bind_congr fun played => ?_
  rw [← P.forget_path format names drawing, run_simulateQ_liftComp _ (fun _ _ => rfl),
    bind_map_left, bind_map_left]
  refine bind_congr fun replayed => ?_
  rcases replayed with _ | ⟨path, found⟩ <;> rfl

/-- A run of `walkThenReplay` followed by a continuation is the run of the walk to the end of the
interaction, then the run of the replay of the opening phase after it, then the continuation. -/
theorem walkThenReplay_unfold (claim : Claim) (heard : List (Heard Plain Label Com))
    (cache : (Cells Claim (Heard Plain Label Com) drawing.Seed).QueryCache)
    (continuation : Option (Transcript Com Position Reply Evidence View Output) → ProbComp Bool) :
    (walkThenReplay format names drawing claim heard).run' cache >>= continuation =
      (splitAtEnd drawing.draw (fun before =>
          (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
        ((names.hearing claim).positioned []) [] heard).run cache >>= fun split =>
        (replayAfterSplit drawing.draw (fun before =>
          (Cells Claim (Heard Plain Label Com) drawing.Seed).randomOracle (claim, before))
          (openingHearing format names claim) split.1).run' split.2 >>= continuation := by
  simp only [walkThenReplay, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
  rfl

end

end Demonstrandum.Opening
