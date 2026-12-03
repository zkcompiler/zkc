import Zkc.Tests.CoreExec.Fixtures

/-!
Native admission regression suite for protocol role ownership rules:
every computation has a participant role, only attempt owners abort (including through subprotocol
application and nested attempts), and no attempt nests inside itself at the same site.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

private def admissionRule {V : Vocabulary} {α : Type} :
    Except (List (AdmissionRefusal V)) α → Option Rule
  | .error (.definition (.protocol refusal) :: _) => some refusal.rule
  | .error (.definition (.fn refusal) :: _) => some refusal.rule
  | .error _ => some .scope
  | .ok _ => none

private def admitsWith (protocols : List (Definition deployVocab)) : Option Rule :=
  admissionRule (admit ⟨suiteAndLayoutDefs ++ protocols⟩ noAssociation)

private def proverComputesProto : Definition deployVocab :=
  .protocol ⟨340⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨4001⟩ [40] (.compute [0] (.literal .nat [1])) []] ++
      schnorrRound 4010 60) [])

private def nobodyComputesProto : Definition deployVocab :=
  .protocol ⟨341⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨4101⟩ [40] (.compute [] (.literal .nat [1])) []] ++
      schnorrRound 4110 60) [])

private def abortInAttemptProto (key : Nat) (who : Role) : Definition deployVocab :=
  .protocol ⟨key⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4200⟩ [0] [] (.mk [50] [
        .op ⟨4201⟩ [2] (.compute [who] (.literal .bool [1])) [],
        .guard ⟨4202⟩ [who] 2 .abort] [])] [])

private def abortAppliedProto (key : Nat) (second : Role) : Definition deployVocab :=
  .protocol ⟨key⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4300⟩ [0] [] (.mk [50] [
        .op ⟨4301⟩ [] (.apply ⟨326⟩ [1 - second, second]) []] [])] [])

private def attemptInAttemptProto (key inner : Nat) : Definition deployVocab :=
  .protocol ⟨key⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4400⟩ [0] [] (.mk [50] [
        .block ⟨4401⟩ 0 [] (.mk [] [
          .attempt ⟨inner⟩ [0] [] (.mk [51] [
            .op ⟨4402⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) []] [])] []),
        .op ⟨4403⟩ [3] (.event (.given (.coin .scalar) 0 []) dScalar) []] [])] [])

private def abortInInnerAttemptProto : Definition deployVocab :=
  .protocol ⟨348⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4500⟩ [0] [] (.mk [50] [
        .attempt ⟨4501⟩ [1] [] (.mk [51] [
          .op ⟨4502⟩ [2] (.compute [1] (.literal .bool [1])) [],
          .guard ⟨4503⟩ [1] 2 .abort] [])] [])] [])

private def abortInOwnAttemptProto : Definition deployVocab :=
  .protocol ⟨349⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨4601⟩ [1] [] (.mk [51] [
        .op ⟨4602⟩ [2] (.compute [1] (.literal .bool [1])) [],
        .guard ⟨4603⟩ [1] 2 .abort] [])] [])

def runWhoActsSuite (_env : SuiteEnv) : Nat × Array String := runChecks do
  expect "computation_has_a_role" <|
    admitsWith [proverComputesProto] == none &&
    admitsWith [nobodyComputesProto] == some .participants

  expect "attempt_aborts_are_its_owners" <|
    admitsWith [abortInAttemptProto 342 0] == none &&
    admitsWith [abortInAttemptProto 343 1] == some .attempt &&
    admitsWith [literalAbortProto, abortAppliedProto 344 0] == none &&
    admitsWith [literalAbortProto, abortAppliedProto 345 1] == some .attempt

  expect "attempt_aborts_are_every_owners" <|
    admitsWith [abortInOwnAttemptProto] == none &&
    admitsWith [abortInInnerAttemptProto] == some .attempt

  expect "no_attempt_inside_itself" <|
    admitsWith [attemptInAttemptProto 346 4404] == none &&
    admitsWith [attemptInAttemptProto 347 4400] == some .attempt

end Zkc.Core.Tests.CoreExec
