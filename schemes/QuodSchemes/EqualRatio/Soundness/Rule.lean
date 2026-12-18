module

public import Demonstrandum.Bridge.Goal
public import Demonstrandum.Bridge.Restoration
import Demonstrandum.Theory.Line.Route
public import Demonstrandum.Theory.Interaction.Drawing
public import QuodSchemes.EqualRatio.Protocol.Bound
public import QuodSchemes.EqualRatio.Services
public import QuodSchemes.EqualRatio.Installation

/-!
# Soundness of equal ratio

The installation's random oracle of the challenge is a table of seeds, and a challenge is
the cell at its claim after its commitment. The game is the template's, at the generated
verifier, which takes the transcript (the proof) and runs the decision on it. The scheme owes
one equation: the referee in code, from the state that a table of cells is, gives the verdict
of the protocol's replay of the claim, the commitment and the response from that table. The
bound, at the exact count of queries, is then the bound of state restoration for every player.
-/

namespace QuodSchemes.EqualRatio.Soundness

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodLibrary.Arithmetic (carrier same times plus)
open QuodLibrary.Hash (challenge Asked)

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-! ## The game of soundness at the scheme -/

/-- The game of soundness of the scheme's generated verifier and its relation in the model. -/
noncomputable def game : Game :=
  (model F).sound linkedVerify linkedRelation [] claimG transcriptG fieldG

omit [Fintype F] in
/-- The theory's template of soundness at the scheme, at a goal with no constructed algorithm,
gives that game. -/
theorem plays (size : Nat) (budget : Budget) :
    soundness.play .transcriptAndChannel (model F) (scheme size) none budget = some (game F) :=
  soundness_of_generated (model F) (scheme size) (verifier_generated size) rfl (inputs size)
    budget

/-! ## The game carried onto state restoration -/

/-- What a player of the game gives, as what a player of state restoration gives: the claim,
the commitment and the response as heard values, and no output. -/
def heard (values : ByteArray × (F × F × F × F × Unit) × (((F × F × Unit) × F × Unit) × Unit) ×
    Unit) : Protocol.Claim F × List (Protocol.Said F) × (Unit × Unit) :=
  (⟨values.2.1.1, values.2.1.2.1, values.2.1.2.2.1, values.2.1.2.2.2.1⟩,
    [.commitment values.2.2.1.1.1.1 values.2.2.1.1.1.2.1, .response values.2.2.1.1.2.1],
    ((), ()))

open Protocol in
/-- The cell of state restoration that a challenge is: at the claim, after the commitment. -/
def cellOf (asked : Asked F) : Claim F × List (Said F) :=
  (⟨asked.1.1, asked.1.2.1, asked.1.2.2.1, asked.1.2.2.2⟩, [.commitment asked.2.1 asked.2.2])

/-- The installation's random oracle of the challenge, as a table of seeds at what is asked. -/
def table : OracleTable vocabulary (Asked F) F :=
  ⟨library F, sampling F, cache, oracle, [QuodLibrary.Hash.typed], port F⟩

/-- The state of the model's world that a table of cells is: the random oracle of the challenge
holds what the cells after a commitment hold, and nothing was said or sent. -/
noncomputable abbrev carry
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) : (model F).world.State :=
  (table F).state (OracleTable.project (cellOf F) cells)

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- Two challenges at different claims or commitments are different cells. -/
theorem cellOf_injective : Function.Injective (cellOf F) := by
  rintro ⟨⟨g, h, u, v⟩, a, b⟩ ⟨⟨g', h', u', v'⟩, a', b'⟩ same
  simp only [cellOf, Prod.mk.injEq, Protocol.Claim.mk.injEq, List.cons.injEq,
    Protocol.Said.commitment.injEq, and_true] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ := same
  rfl

/-! ## The referee -/

omit [Fintype F] in
open Classical in
/-- The verdict of the scheme's game from a carried table: the check at the random oracle's
answer, and no witness of the claim in the relation in code. -/
theorem verdict_code (tag : ByteArray) (g h u v a b z : F)
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    Prod.fst <$> (do
        let outcome ← (model F).runs linkedVerify []
          (encodeAll (carrier F) [.bytes, claimG, transcriptG]
            (tag, (g, h, u, v, ()), (((a, b, ()), z, ()), ()), ()))
        pure (accepts outcome && decide (¬ ∃ witnessed,
          relates (interpretation F) linkedRelation []
            [encode (carrier F) claimG (g, h, u, v, ()), encode (carrier F) fieldG witnessed])) :
        StateT (model F).world.State ProbComp Bool).run (carry F cells) =
      (fun drawn => passes F g h u v a b drawn.1 z && decide (¬ ∃ witnessed,
          relates (interpretation F) linkedRelation []
            [encode (carrier F) claimG (g, h, u, v, ()), encode (carrier F) fieldG witnessed])) <$>
        ((Asked F →ₒ F).randomOracle ((g, h, u, v), (a, b))).run (OracleTable.project (cellOf F) cells) := by
  rw [runs_verify, runIn_verifier]
  have collapse : ∀ {σ α β γ : Type} (computation : StateT σ ProbComp α) (first : α → β)
      (second : β → γ) (state : σ),
      Prod.fst <$> ((computation >>= fun value => pure (first value)) >>= fun value =>
        pure (second value)).run state =
        (fun result => second (first result.1)) <$> computation.run state := by
    intros
    simp
  refine (collapse _ _ _ _).trans ?_
  refine (congrArg (_ <$> ·) (world_challenge F g h u v a b _ [] [] (OracleTable.project (cellOf F) cells))).trans ?_
  refine (Functor.map_map _ _ _).trans ?_
  refine congrArg (· <$> _) (funext fun drawn => ?_)
  dsimp only
  cases passes F g h u v a b drawn.1 z <;> rfl

omit [Fintype F] [SampleableType F] in
/-- The scheme's check in code is the protocol's check. -/
theorem passes_iff (g h u v a b c z : F) :
    passes F g h u v a b c z = true ↔ Protocol.checks F ⟨g, h, u, v⟩ ⟨a, b, c, z⟩ := by
  simp only [passes, same, times, plus, Protocol.checks, Bool.and_eq_true]
  exact ⟨fun ⟨first, second⟩ => ⟨of_decide_eq_true first, of_decide_eq_true second⟩,
    fun ⟨first, second⟩ => ⟨decide_eq_true first, decide_eq_true second⟩⟩

omit [Fintype F] in
open Classical in
/-- **The referee in code.** The verdict of the scheme's game from a carried table is drawn
from the table's cell at the claim after the commitment: the protocol's check at that seed,
and the claim not in the relation. -/
theorem referee_code (tag : ByteArray) (g h u v a b z : F)
    (cells : (Cells (Protocol.Claim F) (Protocol.Said F) F).QueryCache) :
    Prod.fst <$> (do
        let outcome ← (model F).runs linkedVerify []
          (encodeAll (carrier F) [.bytes, claimG, transcriptG]
            (tag, (g, h, u, v, ()), (((a, b, ()), z, ()), ()), ()))
        pure (accepts outcome && decide (¬ ∃ witnessed,
          relates (interpretation F) linkedRelation []
            [encode (carrier F) claimG (g, h, u, v, ()), encode (carrier F) fieldG witnessed])) :
        StateT (model F).world.State ProbComp Bool).run (carry F cells) =
      (fun drawn => decide (Protocol.checks F ⟨g, h, u, v⟩ ⟨a, b, drawn.1, z⟩ ∧
          ¬ Protocol.related F ⟨g, h, u, v⟩ ())) <$>
        ((Cells (Protocol.Claim F) (Protocol.Said F) F).randomOracle
          (cellOf F ((g, h, u, v), (a, b)))).run cells := by
  refine (verdict_code F tag g h u v a b z cells).trans ?_
  rw [← randomOracle_run_map (OracleTable.project (cellOf F)) (cellOf F ((g, h, u, v), (a, b)))
    ((g, h, u, v), (a, b)) (fun _ => rfl)
    (fun cache seed => OracleTable.project_store (cellOf F) (cellOf_injective F) cache _ seed) cells,
    Functor.map_map]
  refine congrArg (· <$> _) (funext fun drawn => ?_)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr (passes_iff F g h u v a b drawn.1 z)
    (not_congr (exists_congr fun witnessed => relates_iff F g h u v witnessed))

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The protocol's extractor gives the claim's empty witness along every path. -/
theorem extract_keeps (claim : Protocol.Claim F)
    (path : Path (Protocol.Said F) Unit fun _ => F) :
    (Protocol.keeps F).extract claim path () () = some () := by
  show (some ()).bind (fun candidate => ((Protocol.keeps F).along claim [] path candidate).bind
    ((Protocol.keeps F).first claim)) = some ()
  rw [Option.bind_some, Protocol.keeps_along]
  rfl

omit [Field F] [Fintype F] [DecidableEq F] in
/-- The replay of a commitment and a response asks the cell after the commitment once, and
gives the path and the transcript at its seed. -/
theorem replay_heard {m : Type → Type} [Monad m] [LawfulMonad m]
    (cell : List (Protocol.Said F) → m F) (a b z : F) :
    replay (Drawing.oneCoin F).draw cell (Protocol.hearing F) []
      [.commitment a b, .response z] =
      (fun seed => some ([.heard (.commitment a b), .coin () seed, .heard (.response z)],
        (⟨a, b, seed, z⟩ : Protocol.Transcript F))) <$> cell [.commitment a b] := by
  simp [replay, settle, Protocol.hearing, Hearing.blockFrom, Drawing.oneCoin]

omit [Fintype F] [DecidableEq F] in
/-- The replay of what a player of the scheme's game gives, as state restoration replays it. -/
theorem replay_heard_at {m : Type → Type} [Monad m] [LawfulMonad m] (tag : ByteArray)
    (g h u v a b z : F) (cell : List (Protocol.Said F) → m (Drawing.oneCoin F).Seed) :
    replay (Drawing.oneCoin F).draw cell ((Protocol.interaction F).hearing
        (heard F (tag, (g, h, u, v, ()), (((a, b, ()), z, ()), ()), ())).1) []
      (heard F (tag, (g, h, u, v, ()), (((a, b, ()), z, ()), ()), ())).2.1 =
      (fun seed => some ([.heard (.commitment a b), .coin () seed, .heard (.response z)],
        (⟨a, b, seed, z⟩ : Protocol.Transcript F))) <$> cell [.commitment a b] :=
  replay_heard F cell a b z

/-! ## The bound -/

open Classical in
/-- The game is bounded: a player that asks a number of challenges wins with at most that
number and one, over the size of the field. -/
theorem bounded (unique : UniqueChallenge) :
    (game F).bounded fun budget =>
      ((budget (oracle) + 1 : Nat) : ENNReal) * ((1 : ENNReal) / Fintype.card F) := by
  have bound := (table F).restoration_bound (Drawing.oneCoin F) (Protocol.soundOfUniqueChallenge F unique) 1
    (Protocol.oneBlock F) _ (fun _ _ => le_rfl) (valid F) (cellOf F) (cellOf_injective F)
    (heard F)
    (fun (given : ElAll (carrier F) [.bytes, claimG, transcriptG]) => do
      let outcome ← (model F).runs linkedVerify [] (encodeAll (carrier F) _ given)
      pure (accepts outcome && decide (¬ ∃ witnessed : El (carrier F) fieldG,
        relates (interpretation F) linkedRelation []
          [encode (carrier F) claimG given.2.1, encode (carrier F) fieldG witnessed]))) (by
      -- The referee of state restoration replays the heard values from the table: it asks the
      -- cell after the commitment, which is what the referee in code draws from.
      rintro ⟨tag, ⟨g, h, u, v, ⟨⟩⟩, ⟨⟨⟨a, b, ⟨⟩⟩, z, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩ cells
      refine (referee_code F tag g h u v a b z cells).trans ?_
      unfold Interaction.replayScore
      rw [replay_heard_at]
      erw [StateT.run_map, tableWorld_run_inr, Functor.map_map, Functor.map_map]
      refine congrArg (· <$> _) (funext fun drawn => ?_)
      refine decide_eq_decide.mpr ?_
      simp only [heard, Protocol.interaction, extract_keeps, true_and, and_congr_right_iff]
      exact fun _ => not_congr ⟨fun held => ⟨(), held⟩, fun ⟨_, held⟩ => held⟩)
  intro budget player held
  refine (bound budget player held).trans (le_of_eq ?_)
  simp [Drawing.oneCoin, table]

/-! ## The statement of the goal -/

end

/-- Soundness for the generated verifier at the approved installation. -/
public theorem of_unique_challenge (unique : UniqueChallenge)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] :
    statement F request ⟨0, Nat.zero_lt_two⟩ := by
  refine (statement_iff F _ _).mpr ⟨rfl, ?_⟩
  exact
    goalStatement_of_route (model F) (scheme (Fintype.card F)) ⟨0, Nat.zero_lt_two⟩
      (template := soundness)
      (by simp [scheme, goal, property, Property.soundness, Property.completeness])
      (plays F _) (fun _ _ absent => nomatch absent) (Route.ofBounded (bounded F unique))
      (fun _ _ => rfl) (fun _ => .nil)
      fun budget _ _ => by
        have positive : Fintype.card F ≠ 0 := Fintype.card_ne_zero
        refine ⟨((budget oracle : ENNReal) + (1 : ENNReal) / 1) * ((1 : ENNReal) / Fintype.card F), ?_, ?_⟩
        · simp [scheme, goal, errorAt, ratioTerms, NatExpr.eval?, positive, oracle]
        · show ((budget oracle + 1 : Nat) : ENNReal) * _ ≤ _
          simp

end QuodSchemes.EqualRatio.Soundness
