module

public import Demonstrandum.Bridge.Goal
import Demonstrandum.Bridge.Worlds
import Demonstrandum.Bridge.Coverage
import Demonstrandum.Theory.Route.Carried
public import QuodSchemes.EqualRatio.Algebra
public import QuodSchemes.EqualRatio.Services
public import QuodSchemes.EqualRatio.Installation

/-!
# Completeness of equal ratio

The generated prover and verifier ask at the same claim and commitment. The cache retains
that answer, so the verifier accepts every honest transcript for a valid witness, even from a
state chosen by the player. The prover says its proof in public, which the model's world adds
to what was said.
-/

namespace QuodSchemes.EqualRatio.Completeness

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodLibrary.Arithmetic (carrier same times plus)
open QuodLibrary.Hash (challenge Asked)

@[expose] public section

variable (F : Type) [Field F] [DecidableEq F]

namespace WithFormats

variable (formats : Formats (carrier F))

/-- A nonce of the prover. -/
def samples : Operation (EqualRatio.WithFormats.view F formats) := ⟨Core.sample, [], [fieldG], rfl, ()⟩

/-- The proof said in public. -/
def publishes (a b z : F) : Operation (EqualRatio.WithFormats.view F formats) :=
  ⟨Core.send, [], [proofG], rfl, (((a, b, ()), z, ()), ())⟩

/-- The prover, written by hand: it draws a nonce, asks the challenge at the claim and the
commitment, says the proof, and gives the transcript. -/
def prover (g h u v x : F) : Process (EqualRatio.WithFormats.view F formats) (Val (carrier F)) := do
  let nonce : F ← perform (samples F formats)
  let coin : F ← perform (EqualRatio.WithFormats.asks F formats g h u v (times F nonce g) (times F nonce h))
  let _ ← perform (publishes F formats (times F nonce g) (times F nonce h)
    (plus F nonce (times F coin x)))
  pure (ofTranscript F (times F nonce g) (times F nonce h) (plus F nonce (times F coin x)))

set_option maxHeartbeats 1000000 in
/-- The generated prover is the prover. -/
theorem meaning_prove (tag : ByteArray) (g h u v x : F) :
    meaning (EqualRatio.WithFormats.view F formats) linkedProve []
        [.bytes tag, ofClaim F g h u v, ofField F x] =
      prover F formats g h u v x := by
  rfl

end WithFormats

abbrev samples := WithFormats.samples F (typedOnly F)
abbrev publishes := WithFormats.publishes F (typedOnly F)
abbrev prover := WithFormats.prover F (typedOnly F)

variable [Fintype F] [SampleableType F]

/-- The game of completeness of the scheme's generated prover and verifier and its relation
in the model. -/
noncomputable def game : Game :=
  (model F).complete linkedVerify linkedProve linkedRelation [] claimG transcriptG fieldG

omit [Fintype F] in
/-- The theory's template of completeness at the scheme, at a goal with no constructed
algorithm, gives that game. -/
theorem plays (size : Nat) (budget : Budget) :
    completeness.play .transcriptAndChannel (model F) (scheme size) none budget =
      some (game F) :=
  completeness_of_generated (model F) (scheme size) (verifier_generated size)
    (prover_generated size) rfl (by simp [scheme, Deployment.direct]) (proverInputs size)
    budget

/-! ## The honest run -/

omit [Fintype F] in
theorem samples_provided : within (model F).serviceKeys (samples F) = true := rfl

omit [Fintype F] in
theorem publishes_provided (a b z : F) :
    within (model F).serviceKeys (publishes F a b z) = true := rfl

omit [Fintype F] [SampleableType F] in
/-- The wire adds the said proof to what was said. -/
theorem wire_publishes (a b z : F) (inSend : within [Core.send.key] (publishes F a b z) = true)
    (said : List (Val (carrier F))) :
    ((World.wire (interpretation F)).handler ⟨publishes F a b z, inSend⟩).run said =
      pure ((), said ++ [ofProof F a b z]) := rfl

omit [Fintype F] in
/-- The run of the scheme's prover under the model's world is the run of the prover's process
at the claim and the witness under those worlds side by side. -/
theorem runs_prove (tag : ByteArray) (g h u v x : F) :
    (model F).runs linkedProve [] [.bytes tag, ofClaim F g h u v, ofField F x] =
      Execution.run (model F).services (prover F g h u v x) := by
  exact congrArg (Execution.run (model F).services)
    (WithFormats.meaning_prove F (typedOnly F) tag g h u v x)

omit [Fintype F] in
/-- The prover's process draws a nonce, asks the challenge at the claim and the commitment, says
the proof, and gives the transcript. -/
theorem runIn_prover (g h u v x : F) :
    Execution.run (model F).services (prover F g h u v x) =
      (model F).world.handler ⟨samples F, samples_provided F⟩ >>= fun (nonce : F) =>
        (model F).world.handler ⟨asks F g h u v (times F nonce g) (times F nonce h),
            asks_provided F _ _ _ _ _ _⟩ >>= fun (coin : F) =>
          (model F).world.handler ⟨publishes F (times F nonce g) (times F nonce h)
              (plus F nonce (times F coin x)), publishes_provided F _ _ _⟩ >>= fun _ =>
            pure (.ok (ofTranscript F (times F nonce g) (times F nonce h)
              (plus F nonce (times F coin x)))) := by
  unfold prover WithFormats.prover
  refine (Execution.run_service_bind (model F).services (samples F) rfl rfl _).trans ?_
  refine bind_congr fun nonce => ?_
  refine (Execution.run_service_bind (model F).services _ rfl rfl _).trans ?_
  refine bind_congr fun coin => ?_
  refine (Execution.run_service_bind (model F).services _ rfl rfl _).trans ?_
  refine bind_congr fun _ => ?_
  exact Execution.run_pure _ _

omit [Fintype F] in
/-- The scheme's verifier, run from a state whose random oracle holds a coin at the claim and
the commitment, decides by the check at that coin and leaves the state as it was. -/
theorem runs_verify_cached (tag : ByteArray) (g h u v a b z coin : F)
    (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache)
    (cached : cache ((g, h, u, v), (a, b)) = some coin) :
    ((model F).runs linkedVerify []
        [.bytes tag, ofClaim F g h u v, ofTranscript F a b z]).run (stateOf F said sent cache) =
      pure (if passes F g h u v a b coin z then .ok (.tuple []) else .error .reject,
        stateOf F said sent cache) := by
  rw [show (model F).runs linkedVerify [] [.bytes tag, ofClaim F g h u v, ofTranscript F a b z] =
      _ from runs_verify F tag g h u v a b z, runIn_verifier]
  erw [StateT.run_bind, world_challenge, QueryImpl.withCaching_run_some _ cached, pure_bind]
  rfl

omit [Fintype F] in
/-- Every outcome of the scheme's prover, run from a state of the model's world, is the
transcript at a nonce and a coin, with the coin held by the random oracle at the claim and the
commitment, the proof added to what was said, and the rest of the state as it was. -/
theorem prove_support (tag : ByteArray) (g h u v x : F)
    (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache) :
    ∀ outcome ∈ support (((model F).runs linkedProve []
        [.bytes tag, ofClaim F g h u v, ofField F x]).run (stateOf F said sent cache)),
      ∃ (nonce coin : F) (held : (Asked F →ₒ F).QueryCache),
        held ((g, h, u, v), (times F nonce g, times F nonce h)) = some coin ∧
        outcome = (.ok (ofTranscript F (times F nonce g) (times F nonce h)
          (plus F nonce (times F coin x))),
          stateOf F (said ++ [ofProof F (times F nonce g) (times F nonce h)
            (plus F nonce (times F coin x))]) sent held) := by
  rw [runs_prove, runIn_prover]
  erw [StateT.run_bind, world_sample F (samples F) _ rfl]
  intro outcome mem
  erw [bind_map_left, mem_support_bind_iff] at mem
  obtain ⟨nonce, -, mem⟩ := mem
  erw [StateT.run_bind, world_challenge, bind_map_left, mem_support_bind_iff] at mem
  obtain ⟨answer, answered, mem⟩ := mem
  erw [StateT.run_bind, world_send F (publishes F _ _ _) _ rfl, bind_map_left, wire_publishes,
    pure_bind] at mem
  erw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at mem
  exact ⟨nonce, answer.1, answer.2,
    QueryImpl.withCaching_run_caches _ _ _ answer answered, mem⟩

omit [Fintype F] [SampleableType F] in
/-- The check passes at the honest proof of a related claim, whatever the nonce and the coin. -/
theorem passes_honest (response : HonestResponse) (g h x nonce coin : F) :
    passes F g h (times F x g) (times F x h) (times F nonce g) (times F nonce h) coin
      (plus F nonce (times F coin x)) = true := by
  simp only [passes, same, times, plus, Bool.and_eq_true]
  exact ⟨decide_eq_true (response g x nonce coin), decide_eq_true (response h x nonce coin)⟩

omit [Fintype F] in
/-- The honest run of a related claim, from any state of the model's world, accepts: the
verifier asks the challenge where the prover asked it, and the random oracle answers it with
the coin that the prover was answered. -/
theorem honest_accepts (response : HonestResponse) (tag : ByteArray) (g h x : F)
    (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache) :
    ∀ result ∈ support (((model F).honest linkedVerify linkedProve [] transcriptG
        [.bytes tag, ofClaim F g h (times F x g) (times F x h)] (ofField F x)).run
          (stateOf F said sent cache)), result.1 = true := by
  have reads : ∀ initial, ∀ ended ∈ support (((model F).runs linkedProve []
      [.bytes tag, ofClaim F g h (times F x g) (times F x h), ofField F x]).run initial),
      ∀ value, ended.1 = .ok value → Reads (model F).interpretation transcriptG value := by
    intro initial ended member value returned
    obtain ⟨said, sent, ⟨cache, ⟨⟩⟩, rfl⟩ := (model F).state_cases initial
    obtain ⟨nonce, coin, held, -, made⟩ :=
      prove_support F tag g h (times F x g) (times F x h) x said sent cache ended member
    rw [made] at returned
    cases returned
    rfl
  rw [(model F).honest_of_reads (leading := [.bytes tag, ofClaim F g h (times F x g) (times F x h)])
    (known := ofField F x) reads]
  intro result mem
  erw [StateT.run_bind, mem_support_bind_iff] at mem
  obtain ⟨outcome, proved, mem⟩ := mem
  obtain ⟨nonce, coin, held, cached, rfl⟩ :=
    prove_support F tag g h _ _ x said sent cache outcome proved
  erw [StateT.run_map, runs_verify_cached F tag g h _ _ _ _ _ coin _ sent held cached] at mem
  rw [passes_honest F response] at mem
  erw [ite_eq_left rfl, map_pure, support_pure, Set.mem_singleton_iff] at mem
  rw [mem]
  rfl

omit [Fintype F] in
open Classical in
/-- The verdict of the game on a tag, a claim and a witness, from a state of the model's world,
is never a win: where the witness is in the relation with the claim, the honest run accepts. -/
theorem verdict_false (response : HonestResponse) (tag : ByteArray) (g h u v x : F)
    (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache) :
    ∀ won ∈ support ((do
        let accepted ← (model F).honest linkedVerify linkedProve [] transcriptG
          [.bytes tag, ofClaim F g h u v] (ofField F x)
        pure (decide (relates (interpretation F) linkedRelation [] [ofClaim F g h u v, ofField F x]) && !accepted) :
        StateT (model F).world.State ProbComp Bool).run' (stateOf F said sent cache)),
      won = false := by
  intro won mem
  erw [StateT.run'_eq, StateT.run_bind, map_bind, mem_support_bind_iff] at mem
  obtain ⟨result, honest, mem⟩ := mem
  erw [StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at mem
  subst mem
  by_cases related : relates (interpretation F) linkedRelation [] [ofClaim F g h u v, ofField F x]
  · obtain ⟨rfl, rfl⟩ := (relates_iff F g h u v x).mp related
    rw [honest_accepts F response tag g h x said sent cache result honest]
    simp
  · simp [related]

/-! ## No player wins -/

omit [Fintype F] in
/-- No player wins the game: the honest prover's proof of a related claim is accepted. -/
theorem advantage_eq_zero (response : HonestResponse) (player : (game F).Player) :
    (game F).advantage player = 0 := by
  refine (Game.search_advantage _ _ _ _ _ player).trans ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won mem winning => ?_
  rw [mem_support_bind_iff] at mem
  obtain ⟨⟨⟨tag, ⟨g, h, u, v, ⟨⟩⟩, x, ⟨⟩⟩, state⟩, -, mem⟩ := mem
  obtain ⟨said, sent, ⟨cache, ⟨⟩⟩, rfl⟩ := (model F).state_cases state
  rw [verdict_false F response tag g h u v x said sent cache won mem] at winning
  exact Bool.false_ne_true winning

end

/-- Completeness for the generated prover and verifier at the same installation. -/
public theorem of_honest_response (response : HonestResponse)
    (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F] :
    statement F request ⟨1, Nat.one_lt_two⟩ := by
  refine (statement_iff F _ _).mpr ⟨rfl, ?_⟩
  exact
    goalStatement_of_route (model F) (scheme (Fintype.card F)) ⟨1, Nat.one_lt_two⟩
      (template := completeness)
      (by simp [scheme, complete, property])
      (plays F _) (fun _ _ absent => nomatch absent)
      (Route.ofBounded (error := fun _ => 0) fun _ player _ =>
        le_of_eq (advantage_eq_zero F response player))
      (fun _ _ => rfl) (fun _ => .nil)
      fun budget _ _ => ⟨0, by simp [scheme, complete, errorAt, ratioTerms, NatExpr.eval?], le_rfl⟩

end QuodSchemes.EqualRatio.Completeness
