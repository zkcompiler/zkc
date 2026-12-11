module

public import Demonstrandum.Security.GoalStatement
import Demonstrandum.Security.Commitment.Referee
import Demonstrandum.Security.Worlds
public import DemonstrandumTests.Security.EqualRatioSound

/-!
The statement of the goal of completeness of the scheme in code, closed: in the model whose
`challenge` is a random oracle, the honest prover's proof of a related claim is accepted by
the verifier, with the error zero. The prover and the verifier ask the challenge at the same
claim and commitment, so the verifier reads the coin that the prover was answered.

The chain: the run of the prover's code under the model's world draws a nonce, asks the
challenge and gives the proof, and leaves the coin in the random oracle's cache
(`prove_support`); the run of the verifier's code from a cache that holds the coin decides by
the check at it (`runs_verify_cached`); the check passes at the honest proof of a related claim
(`passes_honest`). So the honest run accepts from every state that a player may leave
(`honest_accepts`), and no verdict of the game is a win (`verdict_false`).
-/

namespace DemonstrandumTests.Security.EqualRatioComplete

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Security.EqualRatioScheme DemonstrandumTests.Security.EqualRatioSound

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

local notation "I" => interpretation F

/-- The game of completeness of the scheme's prover and verifier and the goal's relation in
the model. -/
noncomputable def game (size : Nat) : Game :=
  (model F).complete (scheme size).verify (scheme size).prove complete.relation
    (scheme size).naturals claimG fieldG

omit [Fintype F] in
/-- The theory's game of completeness at the scheme and its goal is that game. -/
theorem plays (size : Nat) :
    completeness (model F) (scheme size) complete = some (game F size) := by
  have verifies : parametersAt (scheme size).verify (scheme size).naturals =
      [.bytes, claimG, proofG] := rfl
  have proves : parametersAt (scheme size).prove (scheme size).naturals =
      [.bytes, claimG, fieldG] := rfl
  have relates : parametersAt complete.relation (scheme size).naturals = [claimG, fieldG] := rfl
  simp only [completeness, verifies, proves, relates]
  split
  · rfl
  · next wrong => exact absurd ⟨trivial, trivial, trivial, rfl⟩ wrong

/-! ## The honest run -/

omit [Fintype F] [SampleableType F] in
/-- A nonce is answered by the model's world. -/
theorem samples_provided :
    within ([Core.send.key] ++ ([Core.coin.key] ++ ([Core.sample.key] ++
      (storeKeys vocabulary ++ ([challenge.key] ++ []))))) (samples F) = true := rfl

omit [Fintype F] in
/-- The run of the scheme's prover under the model's world is the run of the prover's process
at the claim and the witness under those worlds side by side. -/
theorem runs_prove (size : Nat) (tag : ByteArray) (g h u v x : F) :
    (model F).runs (scheme size).prove (scheme size).naturals
        [.bytes tag, ofClaim F g h u v, ofField F x] =
      (whole F).runIn (confine I _ (prover F g h u v x)) := rfl

omit [Fintype F] in
/-- The prover's process draws a nonce, asks the challenge at the claim and the commitment, and
gives the proof. -/
theorem runIn_prover (g h u v x : F) :
    (whole F).runIn (confine I _ (prover F g h u v x)) =
      (whole F).handler ⟨samples F, samples_provided F⟩ >>= fun (nonce : F) =>
        (whole F).handler ⟨asks F g h u v (times F nonce g) (times F nonce h),
            asks_provided F _ _ _ _ _ _⟩ >>= fun (coin : F) =>
          pure (.ok (ofProof F (times F nonce g) (times F nonce h)
            (plus F nonce (times F coin x)))) := by
  rw [prover]
  refine (World.runIn_confine_perform_bind (whole F) (samples F) rfl _).trans ?_
  refine bind_congr fun nonce => ?_
  refine (World.runIn_confine_perform_bind (whole F) _ rfl _).trans ?_
  refine bind_congr fun coin => ?_
  exact World.runIn_confine_pure _ _

omit [Fintype F] in
/-- The scheme's verifier, run from a state whose random oracle holds a coin at the claim and
the commitment, decides by the check at that coin and leaves the state as it was. -/
theorem runs_verify_cached (size : Nat) (tag : ByteArray) (g h u v a b z coin : F)
    (said : List (Val (I).carrier)) (sent : List (Sent I)) (cache : (Asked F →ₒ F).QueryCache)
    (cached : cache ((g, h, u, v), (a, b)) = some coin) :
    ((model F).runs (scheme size).verify (scheme size).naturals
        [.bytes tag, ofClaim F g h u v, ofProof F a b z]).run (stateOf F said sent cache) =
      pure (if passes F g h u v a b coin z then .ok (.tuple []) else .error .reject,
        stateOf F said sent cache) := by
  rw [show (model F).runs (scheme size).verify (scheme size).naturals
      [.bytes tag, ofClaim F g h u v, ofProof F a b z] = _ from runs_verify F size tag g h u v a b z,
    runIn_verifier]
  erw [StateT.run_bind, world_challenge, QueryImpl.withCaching_run_some _ cached, pure_bind]
  rfl

omit [Fintype F] in
/-- Every outcome of the scheme's prover, run from a state of the model's world, is the proof at
a nonce and a coin, with the coin held by the random oracle at the claim and the commitment, and
the rest of the state as it was. -/
theorem prove_support (size : Nat) (tag : ByteArray) (g h u v x : F)
    (said : List (Val (I).carrier)) (sent : List (Sent I)) (cache : (Asked F →ₒ F).QueryCache) :
    ∀ outcome ∈ support (((model F).runs (scheme size).prove (scheme size).naturals
        [.bytes tag, ofClaim F g h u v, ofField F x]).run (stateOf F said sent cache)),
      ∃ (nonce coin : F) (held : (Asked F →ₒ F).QueryCache),
        held ((g, h, u, v), (times F nonce g, times F nonce h)) = some coin ∧
        outcome = (.ok (ofProof F (times F nonce g) (times F nonce h)
          (plus F nonce (times F coin x))), stateOf F said sent held) := by
  rw [runs_prove, runIn_prover]
  erw [StateT.run_bind, world_sample F (samples F) _ rfl]
  intro outcome mem
  erw [bind_map_left, mem_support_bind_iff] at mem
  obtain ⟨nonce, -, mem⟩ := mem
  erw [StateT.run_bind, world_challenge, bind_map_left, mem_support_bind_iff] at mem
  obtain ⟨answer, answered, mem⟩ := mem
  erw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at mem
  exact ⟨nonce, answer.1, answer.2,
    QueryImpl.withCaching_run_caches _ _ _ answer answered, mem⟩

omit [Fintype F] [SampleableType F] in
/-- The check passes at the honest proof of a related claim, whatever the nonce and the coin. -/
theorem passes_honest (g h x nonce coin : F) :
    passes F g h (times F x g) (times F x h) (times F nonce g) (times F nonce h) coin
      (plus F nonce (times F coin x)) = true := by
  simp only [passes, same, times, plus, Bool.and_eq_true]
  exact ⟨decide_eq_true (by ring), decide_eq_true (by ring)⟩

omit [Fintype F] in
/-- The honest run of a related claim, from any state of the model's world, accepts: the
verifier asks the challenge where the prover asked it, and the random oracle answers it with
the coin that the prover was answered. -/
theorem honest_accepts (size : Nat) (tag : ByteArray) (g h x : F)
    (said : List (Val (I).carrier)) (sent : List (Sent I)) (cache : (Asked F →ₒ F).QueryCache) :
    ∀ result ∈ support (((model F).honest (scheme size).verify (scheme size).prove
        (scheme size).naturals (.bytes tag) (ofClaim F g h (times F x g) (times F x h))
        (ofField F x)).run (stateOf F said sent cache)), result.1 = true := by
  intro result mem
  erw [StateT.run_bind, mem_support_bind_iff] at mem
  obtain ⟨outcome, proved, mem⟩ := mem
  obtain ⟨nonce, coin, held, cached, rfl⟩ :=
    prove_support F size tag g h _ _ x said sent cache outcome proved
  erw [StateT.run_map, runs_verify_cached F size tag g h _ _ _ _ _ coin said sent held cached] at mem
  rw [passes_honest] at mem
  erw [ite_eq_left rfl, map_pure, support_pure, Set.mem_singleton_iff] at mem
  rw [mem]
  rfl

omit [Fintype F] in
open Classical in
/-- The verdict of the game on a tag, a claim and a witness, from a state of the model's world,
is never a win: where the witness is in the relation with the claim, the honest run accepts. -/
theorem verdict_false (size : Nat) (tag : ByteArray) (g h u v x : F)
    (said : List (Val (I).carrier)) (sent : List (Sent I)) (cache : (Asked F →ₒ F).QueryCache) :
    ∀ won ∈ support ((do
        let accepted ← (model F).honest (scheme size).verify (scheme size).prove
          (scheme size).naturals (.bytes tag) (ofClaim F g h u v) (ofField F x)
        pure (decide (relates I linkedRelation [] [ofClaim F g h u v, ofField F x]) && !accepted) :
        StateT (model F).world.State ProbComp Bool).run' (stateOf F said sent cache)),
      won = false := by
  intro won mem
  erw [StateT.run'_eq, StateT.run_bind, map_bind, mem_support_bind_iff] at mem
  obtain ⟨result, honest, mem⟩ := mem
  erw [StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at mem
  subst mem
  by_cases related : relates I linkedRelation [] [ofClaim F g h u v, ofField F x]
  · obtain ⟨rfl, rfl⟩ := (relates_iff F g h u v x).mp related
    rw [honest_accepts F size tag g h x said sent cache result honest]
    simp
  · simp [related]

/-! ## No player wins -/

omit [Fintype F] in
/-- No player wins the game: the honest prover's proof of a related claim is accepted. -/
theorem advantage_eq_zero (size : Nat) (player : (game F size).Player) :
    (game F size).advantage player = 0 := by
  refine (Game.search_advantage _ _ _ _ _ player).trans ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won mem winning => ?_
  rw [mem_support_bind_iff] at mem
  obtain ⟨⟨⟨tag, ⟨g, h, u, v, ⟨⟩⟩, x, ⟨⟩⟩, ⟨said, ⟨⟩, ⟨⟩, sent, cache, ⟨⟩⟩⟩, -, mem⟩ := mem
  rw [verdict_false F size tag g h u v x said sent cache won mem] at winning
  exact Bool.false_ne_true winning

/-- **The scheme is complete**: the statement of its goal of completeness, in the model. -/
theorem complete_holds :
    GoalStatement (model F) (scheme (Fintype.card F)) ⟨1, Nat.one_lt_two⟩ :=
  goalStatement_of_route (model F) (scheme (Fintype.card F)) ⟨1, Nat.one_lt_two⟩
    (game := completeness (model F))
    (by simp [scheme, complete, property])
    (plays F _)
    (Route.ofBounded (error := fun _ => 0) fun _ player _ => le_of_eq (advantage_eq_zero F _ player))
    (fun _ => rfl) (fun _ => .nil)
    fun budget _ _ => ⟨0, by simp [scheme, complete, errorAt, NatExpr.eval?], le_rfl⟩

end

end DemonstrandumTests.Security.EqualRatioComplete
