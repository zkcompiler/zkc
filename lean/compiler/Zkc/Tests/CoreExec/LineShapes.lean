import Zkc.Tests.CoreExec.LineHelpers

/-!
Native regression suite for declaration shape variants not covered by the main suite:
multi-input statements, non-`message` flow kinds (`opening`/`rows`), suites omitting scalar
encoders when no coin follows a scalar message, retry bound exhaustion, exchanged two-law suite
members, derived samples under compact recovery, and occurrence path frame ordering.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-- The Schnorr exchange on the first of two points of the statement. -/
private def twoStatementProto : Definition deployVocab :=
  .protocol ⟨320⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1, 2] [
      .op ⟨3010⟩ [3] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨3011⟩ [4] (.compute [0] (.row .base)) [3],
      .op ⟨3012⟩ [5] (.event (.flow .message 0 [1]) dPoint) [4],
      .op ⟨3013⟩ [6] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨3014⟩ [7] (.compute [0] (.row .mul)) [6, 0],
      .op ⟨3015⟩ [8] (.compute [0] (.row .add)) [3, 7],
      .op ⟨3016⟩ [9] (.event (.flow .message 0 [1]) dScalar) [8],
      .op ⟨3017⟩ [10] (.compute [1] (.row .base)) [9],
      .op ⟨3018⟩ [11] (.compute [1] (.row .scale)) [6, 1],
      .op ⟨3019⟩ [12] (.compute [1] (.row .plus)) [5, 11],
      .op ⟨3020⟩ [13] (.compute [1] (.row .same)) [10, 12],
      .guard ⟨3021⟩ [1] 13 .reject] [])

/-- The Schnorr exchange with its commitment given as an opening and its response as rows. -/
private def openingProto : Definition deployVocab :=
  .protocol ⟨303⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨1300⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨1301⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨1302⟩ [4] (.event (.flow .opening 0 [1]) dPoint) [3],
      .op ⟨1303⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨1304⟩ [6] (.compute [0] (.row .mul)) [5, 0],
      .op ⟨1305⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨1306⟩ [8] (.event (.flow .rows 0 [1]) dScalar) [7],
      .op ⟨1307⟩ [9] (.compute [1] (.row .base)) [8],
      .op ⟨1308⟩ [10] (.compute [1] (.row .scale)) [5, 1],
      .op ⟨1309⟩ [11] (.compute [1] (.row .plus)) [4, 10],
      .op ⟨1310⟩ [12] (.compute [1] (.row .same)) [9, 11],
      .guard ⟨1311⟩ [1] 12 .reject] [])

private def shapesProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [twoStatementProto, openingProto]

private def twoStatementInputs (second : Nat) (ins : List (LTy deployVocab))
    (witness statement : Nat) : Option (HList (LVal deployModel) ins) :=
  match ins with
  | [⟨.nominal .scalar, [0]⟩, ⟨.nominal .point, [0, 1]⟩, ⟨.nominal .point, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) (.cons (second : Nat) .nil)))
  | _ => none

private def twoStatementDecl : Declaration := { schnorrDecl with key := ⟨70⟩, entry := ⟨320⟩ }
private def openingDecl : Declaration := { schnorrDecl with key := ⟨71⟩, entry := ⟨303⟩ }

private def pointOnlySuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.absorb, ⟨101⟩), (SuiteSlot.encode, ⟨103⟩),
    (SuiteSlot.derive, ⟨104⟩)]

private def pointOnlyDecl : Declaration :=
  { schnorrDecl with key := ⟨73⟩, construction := .derived pointOnlySuite none }

private def retryOnceDecl : Declaration :=
  { retryPlainDecl with key := ⟨72⟩, retry := some (1, ⟨[], ⟨409⟩⟩) }

private def twoLawSuiteExchanged : ModuleRef where
  members := twoLawSuite.members
  lawMembers := [
    (SuiteSlot.derive, twoLawEncoder.lawKey .uniform, ⟨105⟩),
    (SuiteSlot.derive, twoLawEncoder.lawKey .nonzero, ⟨104⟩)]

private def twoLawExchangedDecl : Declaration :=
  { twoLawDecl with construction := .derived twoLawSuiteExchanged none }

private def schnorrCompactSamplesDecl : Declaration :=
  { schnorrCompactDecl with key := ⟨84⟩, samples := some ⟨109⟩ }

def runLineShapesSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  match admit shapesProgram noAssociation with
  | .error _ =>
      expect "admit_shapesProgram" false "shapesProgram failed to admit"
  | .ok admittedShapes =>
      match deploy deployEncoder admittedShapes twoStatementDecl with
      | .error _ =>
          expect "deploy_twoStatementDecl" false "twoStatementDecl failed to deploy"
      | .ok twoStatementDeployed =>
          expect "lines_two_statement_inputs" <|
            rowHolds deployModel 512 (twoStatementInputs 2) deployEncoder admittedShapes
              twoStatementDecl twoStatementDeployed (fixedNonceSource 5) (fixedNonceSource 0)
              7 13 &&
            ((Declaration.resolve deployEncoder admittedShapes twoStatementDecl).toOption.join.map fun L =>
              (linedProve deployModel 512 (twoStatementInputs 2) (fixedNonceSource 5) L 7 13,
                linedProve deployModel 512 (twoStatementInputs 5) (fixedNonceSource 5) L 7 13)) ==
              some (some [9, 4], some [9, 9])

      match deploy deployEncoder admittedShapes openingDecl with
      | .error _ =>
          expect "deploy_openingDecl" false "openingDecl failed to deploy"
      | .ok openingDeployed =>
          expect "lines_opening" <|
            rowHolds deployModel 512 schnorrInputs deployEncoder admittedShapes openingDecl
              openingDeployed (fixedNonceSource 5) (fixedNonceSource 0) 7 13 &&
            rowHolds deployModel 512 schnorrInputs deployEncoder admittedShapes openingDecl
              openingDeployed (fixedNonceSource 5) (fixedNonceSource 0) 2 4 &&
            (Declaration.resolve deployEncoder admittedShapes openingDecl).toOption.join.map (fun L =>
              linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13) ==
              some (some [9, 5])

  match deploy deployEncoder env.admittedSuite pointOnlyDecl with
  | .error _ =>
      expect "deploy_pointOnlyDecl" false "pointOnlyDecl failed to deploy"
  | .ok pointOnlyDeployed =>
      expect "lines_absorb_only_before_a_coin" <|
        toyRow env.admittedSuite pointOnlyDecl pointOnlyDeployed

  expect "lines_retry_bound" <|
    (env.linesOf retryOnceDecl).bind (fun L =>
      (schnorrInputs L.entry.ins 7 13).map fun ins =>
        let run := runProcess deployModel (fixedNonceSource 5) L.prover
          (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512
        (askedOfWorld run.2,
          match run.1 with
          | .ended (.stopped why) => some why
          | _ => none)) ==
      some ([(none, ⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩)],
        some (.declared .exhausted ⟨[], ⟨409⟩⟩)) &&
    ((deploy deployEncoder env.admittedSuite retryOnceDecl).toOption.map fun d =>
      layeredProve deployModel 512 schnorrInputs (fixedNonceSource 5) d 7 13) == some none

  match deploy twoLawEncoder env.admittedTwoLaw twoLawExchangedDecl with
  | .error _ =>
      expect "deploy_twoLawExchangedDecl" false "twoLawExchangedDecl failed to deploy"
  | .ok twoLawExchangedDeployed =>
      expect "lines_two_laws_exchanged" <|
        rowHolds twoLawModel 128 twoLawInputs twoLawEncoder env.admittedTwoLaw twoLawExchangedDecl
          twoLawExchangedDeployed (fun _ _ => none) (fun _ _ => none) 4 4 &&
        [twoLawDecl, twoLawSwappedDecl, twoLawExchangedDecl].map (fun declaration =>
          (Declaration.resolve twoLawEncoder env.admittedTwoLaw declaration).toOption.join.bind fun L =>
            linedProve twoLawModel 128 twoLawInputs (fun _ _ => none) L 4 4) ==
          [some [4, 10], some [4, 6], some [4, 0]]

  match deploy deployEncoder env.admittedSuite schnorrCompactSamplesDecl with
  | .error _ =>
      expect "deploy_schnorrCompactSamplesDecl" false "schnorrCompactSamplesDecl failed to deploy"
  | .ok schnorrCompactSamplesDeployed =>
      expect "lines_sampled_recovering" <|
        sampledRow env schnorrCompactSamplesDecl schnorrCompactSamplesDeployed 7 13 [3, 10] [3, 10]

  expect "place_frames_in_order" <|
    encodePlace ⟨[.application ⟨740⟩, .iteration ⟨809⟩ 1], ⟨710⟩⟩ ==
      sampleDomainTag ++ [2, 0, 228, 5, 1, 169, 6, 1, 198, 5] &&
    encodePlace ⟨[.iteration ⟨809⟩ 1, .application ⟨740⟩], ⟨710⟩⟩ ==
      sampleDomainTag ++ [2, 1, 169, 6, 1, 0, 228, 5, 198, 5]

end Zkc.Core.Tests.CoreExec
