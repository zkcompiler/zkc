import Zkc.Tests.Core.Deployment.LineResolution

/-!
Who acts in a protocol: three rules of a typed protocol, each with a protocol that differs from
an admitted one in the one respect.

A computation has a role (`ProtocolOp.compute`): a computation can stop, and a stop is
somebody's. Inside an attempt only its owner stops with the reason `abort`, also through an
application, and no attempt is inside an attempt at its own site (`Shape.attemptsOwned`).
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- The rule of the first refusal of an admission that refuses a definition. -/
def admissionRule {V : Vocabulary} {α : Type} :
    Except (List (AdmissionRefusal V)) α → Option Rule
  | .error (.definition (.protocol refusal) :: _) => some refusal.rule
  | .error (.definition (.fn refusal) :: _) => some refusal.rule
  | .error _ => some .scope
  | .ok _ => none

/-- The fixtures' functions with some protocols, admitted or not. -/
def admitsWith (protocols : List (Definition deployVocab)) : Option Rule :=
  admissionRule (admit ⟨suiteAndLayoutDefs ++ protocols⟩ noAssociation)

/-- The exchange after a literal that the prover computes. -/
def proverComputesProto : Definition deployVocab :=
  .protocol ⟨340⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨4001⟩ [40] (.compute [0] (.literal .nat [1])) []] ++
      schnorrRound 4010 60) [])

/-- The same with the literal computed by nobody. -/
def nobodyComputesProto : Definition deployVocab :=
  .protocol ⟨341⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨4101⟩ [40] (.compute [] (.literal .nat [1])) []] ++
      schnorrRound 4110 60) [])

/-- An attempt of the prover with a guard of the reason `abort`, on a literal: of the prover
(`who = [0]`), or of the verifier. -/
def abortInAttemptProto (key : Nat) (who : Role) : Definition deployVocab :=
  .protocol ⟨key⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4200⟩ [0] [] (.mk [50] [
        .op ⟨4201⟩ [2] (.compute [who] (.literal .bool [1])) [],
        .guard ⟨4202⟩ [who] 2 .abort] [])] [])

/-- An attempt of the prover in which the callee whose second role holds a guard of the reason
`abort` (`literalAbortProto`) is applied, that role the caller's `second`. -/
def abortAppliedProto (key : Nat) (second : Role) : Definition deployVocab :=
  .protocol ⟨key⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4300⟩ [0] [] (.mk [50] [
        .op ⟨4301⟩ [] (.apply ⟨326⟩ [1 - second, second]) []] [])] [])

/-- An attempt of the prover whose body holds, in a block, an attempt at `inner`. -/
def attemptInAttemptProto (key inner : Nat) : Definition deployVocab :=
  .protocol ⟨key⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4400⟩ [0] [] (.mk [50] [
        .block ⟨4401⟩ 0 [] (.mk [] [
          .attempt ⟨inner⟩ [0] [] (.mk [51] [
            .op ⟨4402⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) []] [])] []),
        .op ⟨4403⟩ [3] (.event (.given (.coin ()) 0 []) dScalar) []] [])] [])

/-- An attempt of the prover that holds an attempt of the verifier, with the verifier's guard of
the reason `abort` on a literal in the inner one: the guard is the inner attempt's owner's and
not the outer one's. -/
def abortInInnerAttemptProto : Definition deployVocab :=
  .protocol ⟨348⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4500⟩ [0] [] (.mk [50] [
        .attempt ⟨4501⟩ [1] [] (.mk [51] [
          .op ⟨4502⟩ [2] (.compute [1] (.literal .bool [1])) [],
          .guard ⟨4503⟩ [1] 2 .abort] [])] [])] [])

/-- The same attempt of the verifier alone. -/
def abortInOwnAttemptProto : Definition deployVocab :=
  .protocol ⟨349⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4601⟩ [1] [] (.mk [51] [
        .op ⟨4602⟩ [2] (.compute [1] (.literal .bool [1])) [],
        .guard ⟨4603⟩ [1] 2 .abort] [])] [])

/-- **A computation has a role.** The exchange after a literal of the prover is admitted; with
the literal computed by nobody it is refused. -/
theorem computation_has_a_role :
    admitsWith [proverComputesProto] = none ∧
    admitsWith [nobodyComputesProto] = some .participants := by
  decide +kernel

/-- **Inside an attempt only its owner aborts.** A guard of the reason `abort` in the prover's
attempt: the prover's is admitted and the verifier's refused; and the same through an
application, by the role that the callee's second role is. -/
theorem attempt_aborts_are_its_owners :
    admitsWith [abortInAttemptProto 342 0] = none ∧
    admitsWith [abortInAttemptProto 343 1] = some .attempt ∧
    admitsWith [literalAbortProto, abortAppliedProto 344 0] = none ∧
    admitsWith [literalAbortProto, abortAppliedProto 345 1] = some .attempt := by
  decide +kernel

/-- **Of every attempt around, not of the innermost alone.** The verifier's guard of the reason
`abort` in the verifier's own attempt is admitted; with that attempt inside an attempt of the
prover it is refused, though the guard is still the innermost attempt's owner's. -/
theorem attempt_aborts_are_every_owners :
    admitsWith [abortInOwnAttemptProto] = none ∧
    admitsWith [abortInInnerAttemptProto] = some .attempt := by
  decide +kernel

/-- **No attempt inside an attempt at its own site.** An attempt in a block of an attempt's
body is admitted at another key and refused at the same one. -/
theorem no_attempt_inside_itself :
    admitsWith [attemptInAttemptProto 346 4404] = none ∧
    admitsWith [attemptInAttemptProto 347 4400] = some .attempt := by
  decide +kernel

end Zkc.Core.Tests.Deployment
