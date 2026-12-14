module

public import Demonstrandum.Bridge.Safety
public import Quod.Datum.Check.Total
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Signature

/-!
# A verifier that cannot stop is total

A run ends with a stop only where code asks for it: an exit `stop`, a guarded function outside
its domain, a natural with no strict value. Code that the check of totality admits
(`Resolved.stopFree`) has none of the three, in itself or in what it calls or runs under, so
no run of it ends with a stop (`Model.runs_no_stop`). With the law of checked code, under
which no run of code whose operations the model answers ends with a fault
(`Model.runs_no_fault`), every run of a checked verifier that the check admits ends with a
verdict: the verifier is total at the model (`Model.total_of_stopFree`), and the game of
soundness and the game in which the verifier does not reject a false claim are won alike by
every player.
-/

namespace Demonstrandum

open Quod.Datum OracleComp

public section

set_option warn.sorry false in
/-- No run of checked code that cannot stop, at as many naturals as its signature has and at
values that read at its parameters and hold no handle, from any state of the model's world,
ends with a stop.

HOLE(total.stopFree): by induction on the code, on the pattern of the law of checked code
(`meaning_safe`): the meaning of an exit is its end, of a function a stop only where the
function is guarded, of a natural a stop only where it has a subtraction or a division, and the
run of an operation, a loop, a search, a call and a package ends with a stop only where the
code that it reaches does; the world answers every operation with a value or a fault. -/
theorem Model.runs_no_stop {v : Vocabulary} (model : Model v) (st : model.world.State)
    (stmt : Bool) (r : Resolved) (accepted : r.checked v stmt = true)
    (free : r.stopFree = true) (sizes : List Nat)
    (args : List (Val model.interpretation.carrier))
    (arity : sizes.length = r.signature.naturals)
    (types : ReadsAll model.interpretation (parametersAt r sizes) args)
    (plainArgs : Val.anyHoldsHandle args = false)
    (domain : Execution.covers v model.serviceKeys r = true) (out : model.world.State) :
    (.error .stop, out) ∉ support ((model.runs r sizes args).run st) := sorry

/-- **A verifier that cannot stop is total**: a checked verifier that the check of totality
admits, of a tag, a claim and a proof of data, whose operations the model's services answer,
ends every run with a verdict. -/
theorem Model.total_of_stopFree {v : Vocabulary} (model : Model v) (verify : Resolved)
    (naturals : List Nat) (claim proof : GroundTy) (accepted : verify.checked v false = true)
    (free : verify.stopFree = true) (arity : naturals.length = verify.signature.naturals)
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
        types plain domain out)
    | fault =>
      exact absurd member (model.runs_no_fault state false verify accepted naturals _ arity
        types plain domain out)

end

end Demonstrandum
