module

public import QuodSchemes.EqualRatio.Code
public import QuodSchemes.EqualRatio.Installation
import Demonstrandum.Bridge.World.Services
import Demonstrandum.Bridge.World.RandomOracle
import Demonstrandum.Bridge.World.Direct

/-!
# The installed oracle and the verifier

Both security proofs use these equations. The query includes the whole
claim and commitment. The cache may already contain an answer.
-/

namespace QuodSchemes.EqualRatio

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodLibrary.Hash (challenge Asked)
open QuodLibrary.Arithmetic (carrier times same)

@[expose] public section

variable (F : Type) [Field F] [DecidableEq F]

def port : Ideal.Port (interpretation F) [challenge.key] (Asked F) F :=
  QuodLibrary.Hash.port (interpretation F) rfl

theorem projection (g h u v a b : F) :
    ((port F).project ⟨asks F g h u v a b, rfl⟩).val = ((g, h, u, v), (a, b)) := rfl

/-- The relation in code holds of a claim and a value where the value is the multiple. -/
theorem relates_iff (g h u v x : F) :
    relates (interpretation F) linkedRelation [] [ofClaim F g h u v, ofField F x] ↔ u = x * g ∧ v = x * h := by
  rw [relates, meaning_relation, OracleComp.pure_inj]
  simp only [relatedBy, same, times, Val.bool.injEq, Bool.and_eq_true]
  exact ⟨fun ⟨first, second⟩ => ⟨of_decide_eq_true first, of_decide_eq_true second⟩,
    fun ⟨first, second⟩ => ⟨decide_eq_true first, decide_eq_true second⟩⟩

variable [SampleableType F]

def challengeService : Ideal (interpretation F) := (service F).install

theorem playerKeys : (model F).asked = [Core.sample.key, challenge.key] := rfl

/-- The model's draws, at the interpretation. -/
noncomputable abbrev drawing : Sampling (interpretation F) := (model F).sampling

/-- The model state with the chosen service cache. -/
noncomputable abbrev stateOf (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache) : (model F).world.State :=
  (model F).state said sent ((challengeService F).single cache)

theorem oracle_handler (g h u v a b : F)
    (inside : within [challenge.key] (asks F g h u v a b) = true)
    (cache : (Asked F →ₒ F).QueryCache) :
    ((challengeService F).world.handler ⟨asks F g h u v a b, inside⟩).run cache =
      ((Asked F →ₒ F).randomOracle ((g, h, u, v), (a, b))).run cache := by
  refine ((port F).answer ⟨asks F g h u v a b, inside⟩ cache).trans ?_
  change id <$> ((Asked F →ₒ F).randomOracle ((g, h, u, v), (a, b))).run cache = _
  exact id_map _

/-- The model's world answers a node of the challenge by the random oracle, and leaves every
other part of its state as it was. -/
theorem world_challenge (g h u v a b : F)
    (inside : within (model F).serviceKeys (asks F g h u v a b) = true)
    (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache) :
    ((model F).world.handler ⟨asks F g h u v a b, inside⟩).run (stateOf F said sent cache) =
      (fun result => (result.1, stateOf F said sent result.2)) <$>
        ((Asked F →ₒ F).randomOracle ((g, h, u, v), (a, b))).run cache := by
  let ref : Ideal.Reference (challengeService F) (model F).ideals := .here []
  refine (Assembly.service_step (valid F) ref _ inside rfl said sent
    ((challengeService F).single cache)).trans ?_
  exact congrArg (_ <$> ·) (oracle_handler F g h u v a b rfl cache)

/-- The model's world answers a sample by the model's sampling, and leaves its state as it
was. -/
theorem world_sample (operation : Operation (interpretation F))
    (inside : within (model F).serviceKeys operation = true)
    (inSample : within [Core.sample.key] operation = true)
    (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache) :
    ((model F).world.handler ⟨operation, inside⟩).run (stateOf F said sent cache) =
      (fun value => (value, stateOf F said sent cache)) <$>
        ((drawing F).samples.handler ⟨operation, inSample⟩).run' () := by
  exact (model F).sample_step operation inside inSample said sent ((challengeService F).single cache)

/-- The model's world answers a send by adding the sent value to what was said, and leaves
every other part of its state as it was. -/
theorem world_send (operation : Operation (interpretation F))
    (inside : within (model F).serviceKeys operation = true)
    (inSend : within [Core.send.key] operation = true)
    (said : List (Val (carrier F))) (sent : List (Sent (interpretation F)))
    (cache : (Asked F →ₒ F).QueryCache) :
    ((model F).world.handler ⟨operation, inside⟩).run (stateOf F said sent cache) =
      (fun answer => (answer.1, stateOf F answer.2 sent cache)) <$>
        ((World.wire (interpretation F)).handler ⟨operation, inSend⟩).run said :=
  (model F).send_step operation inside inSend said sent ((challengeService F).single cache)

/-- The run of the scheme's verifier under the model's world is the run of the verifier's
process at the claim and the transcript under those worlds side by side. -/
theorem runs_verify (tag : ByteArray) (g h u v a b z : F) :
    (model F).runs linkedVerify []
        (encodeAll (carrier F) [.bytes, claimG, transcriptG]
          (tag, (g, h, u, v, ()), (((a, b, ()), z, ()), ()), ())) =
      Execution.run (model F).services (verifier F g h u v a b z) := by
  show Execution.run (model F).services
    (meaning (interpretation F) linkedVerify [] [.bytes tag, ofClaim F g h u v,
      ofTranscript F a b z]) = _
  rw [meaning_verify]
  rfl

/-- The challenge is answered by the model's world. -/
theorem asks_provided (g h u v a b : F) :
    within (model F).serviceKeys (asks F g h u v a b) = true := rfl

/-- The verifier's process asks the challenge once and passes or rejects by the check. -/
theorem runIn_verifier (g h u v a b z : F) :
    Execution.run (model F).services (verifier F g h u v a b z) =
      (model F).world.handler ⟨asks F g h u v a b, asks_provided F g h u v a b⟩ >>= fun coin =>
        pure (if passes F g h u v a b coin z then .ok (.tuple []) else .error .reject) := by
  unfold verifier WithFormats.verifier
  refine (Execution.run_service_bind (model F).services (asks F g h u v a b) rfl rfl _).trans ?_
  refine bind_congr fun coin => ?_
  split
  · exact Execution.run_pure _ _
  · exact Execution.run_exit _ _

end

end QuodSchemes.EqualRatio
