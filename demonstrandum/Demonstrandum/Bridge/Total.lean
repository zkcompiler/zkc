module

public import Demonstrandum.Bridge.Safety
public import Demonstrandum.Semantics.Checked.Stops
public import Quod.Datum.Check.Total
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Signature

/-!
# A verifier that cannot stop is total

A run ends with a stop only where code asks for it: an exit `stop`, a guarded function outside
its domain, a natural with no strict value. Code that the check of totality admits
(`Resolved.stopFree`) has none of the three, in itself or in what it calls or runs under, so
no path of its meaning ends with a stop at any reply (`meaning_neverStops`, owed); a run under
the model's world is one way of replying, so no run of it ends with a stop
(`Model.runs_no_stop`). With the law of checked code, under which no run of code that reads the
world's table rightly (`Execution.readsRightly`) and whose operations the model answers ends
with a fault (`Model.runs_no_fault`), every run of a checked verifier that reads the table
rightly and that the check admits ends with a verdict: the verifier is total at the model
(`Model.total_of_stopFree`), and the game of
soundness and the game in which the verifier does not reject a false claim are won alike by
every player.
-/

namespace Demonstrandum

open Quod.Datum OracleComp

public section

namespace Execution

variable {v : Vocabulary} {I : Interpretation v} {keys : List OperationKey} (base : World I keys)

/-- The world ends an operation with its reply or a fault, never with a stop: a step of the
store that does not stand is a fault, a service replies, and an operation of neither is a
fault. -/
theorem handle_no_stop (op : Operation I) (st : State base)
    {handled : Except Ending (El I.carrier op.reply) × State base}
    (hit : handled ∈ support (((handle base op).run).run st)) : handled.1 ≠ .error .stop := by
  simp only [handle] at hit
  split at hit
  · simp only [ExceptT.run_mk, StateT.run_mk, support_pure] at hit
    obtain rfl := Set.mem_singleton_iff.mp hit
    cases step op st.sent <;> simp [finish]
  · split at hit
    · simp only [ExceptT.run_mk] at hit
      erw [StateT.run_map, support_map] at hit
      obtain ⟨_, _, rfl⟩ := hit
      intro same
      cases same
    · simp only [ExceptT.run_mk, StateT.run_pure, support_pure] at hit
      obtain rfl := Set.mem_singleton_iff.mp hit
      intro same
      cases same

/-- **A run under a world is one way of replying**: a process no path of which ends with a stop,
at every reply, ends no run with a stop. -/
theorem run_no_stop {α : Type} {process : Process I α} (never : NeverStops process)
    (st : State base) {result : Except Ending α} {out : State base}
    (hit : (result, out) ∈ support ((run base process).run st)) : result ≠ .error .stop := by
  induction process using OracleComp.inductionOn generalizing st with
  | pure x =>
    change _ ∈ support (pure (.ok x, st) : ProbComp (Except Ending α × State base)) at hit
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hit
    rw [hit.1]
    simp
  | query_bind asked rest ih =>
    cases asked with
    | inr which =>
      change which ≠ .stop at never
      have done := run_exit_bind base which rest st
      simp only [OracleSpec.query_def] at done hit
      simp only [done, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hit
      rw [hit.1]
      exact fun same => never (Except.error.inj same)
    | inl op =>
      change _ ∈ support ((run base (perform op >>= rest)).run st) at hit
      erw [run_perform_bind, mem_support_bind_iff] at hit
      obtain ⟨⟨reply, after⟩, handled, continued⟩ := hit
      cases reply with
      | ok answer => exact ih answer (never answer) after continued
      | error which =>
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at continued
        rw [continued.1]
        exact fun same => handle_no_stop base op st handled (by
          rw [Except.error.inj same]
          rfl)

end Execution

/-- No run of checked code that cannot stop, at as many naturals as its signature has and at
values that read at its parameters, from any state of the model's world, ends with a stop: no
path of its meaning does, at any reply (`meaning_neverStops`), and a run is one way of
replying. -/
theorem Model.runs_no_stop {v : Vocabulary} (model : Model v) (st : model.world.State)
    (stmt : Bool) (r : Resolved) (accepted : r.checked v stmt = true)
    (free : r.stopFree = true) (sizes : List Nat)
    (args : List (Val model.interpretation.carrier))
    (arity : sizes.length = r.signature.naturals)
    (types : ReadsAll model.interpretation (parametersAt r sizes) args)
    (out : model.world.State) :
    (.error .stop, out) ∉ support ((model.runs r sizes args).run st) :=
  fun hit => Execution.run_no_stop model.services
    (meaning_neverStops model.interpretation stmt r accepted free sizes args arity types) st hit
    rfl

/-- **A verifier that cannot stop is total**: a checked verifier that reads the world's table
rightly (it makes no handle, or its operations hold no query of a kind) and that the check of
totality admits, of a tag, a claim and a proof of data, whose operations the model's services
answer, ends every run with a verdict. -/
theorem Model.total_of_stopFree {v : Vocabulary} (model : Model v) (verify : Resolved)
    (naturals : List Nat) (claim proof : GroundTy) (accepted : verify.checked v false = true)
    (rightly : Execution.readsRightly verify = true) (free : verify.stopFree = true)
    (arity : naturals.length = verify.signature.naturals)
    (parameters : parametersAt verify naturals = [.bytes, claim, proof])
    (data : GroundTy.isDataAll [.bytes, claim, proof] = true)
    (domain : Execution.covers v model.serviceKeys verify = true) :
    model.total verify naturals claim proof := by
  intro given state ended member
  have types : ReadsAll model.interpretation (parametersAt verify naturals)
      (encodeAll model.interpretation.carrier _ given) := by
    rw [parameters]
    exact readsAll_encodeAll _ _ _
  have plain := anyHoldsHandle_encodeAll model.interpretation.carrier _ data given
  obtain ⟨result, out⟩ := ended
  cases result with
  | ok _ => simp [verdict]
  | error which =>
    cases which with
    | reject => simp [verdict]
    | stop =>
      exact absurd member (model.runs_no_stop state false verify accepted free naturals _ arity
        types out)
    | fault =>
      exact absurd member (model.runs_no_fault state false verify accepted rightly naturals _
        arity types plain domain out)

end

end Demonstrandum
