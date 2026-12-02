import Zkc.Tests.CoreExec.Fixtures

/-!
Native finite-model behavioral and regression suite for:
- Canonical wire formats (`Zkc.Core.Format.Canonical`).
- Standard, multi-draw, compact, authored, branching, subprotocol-apply, looped, retried,
  interactive, and ideal random-oracle deployments (`Core.deploy`, `Core.deployIdeal`, `Core.execute`).
- Distribution-aware `V.LawKey` dispatch in `SuiteSlot.derive` (`ModuleRef.lawMembers`).
- Linear-size DAG-preserving multi-procedure specialization (`Core.specialize` on depth-8 diamond
  DAG with 256 call paths).
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

private def tlInputs (insTys : List (LTy twoLawVocab)) (witness statement : Nat) :
    Option (HList (LVal twoLawModel) insTys) :=
  match insTys with
  | [⟨.fin 11, [0]⟩, ⟨.fin 11, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) .nil))
  | _ => none

private def tlExtractProof : {ts : List (Ty Empty)} → HList twoLawModel.Val ts → Option (List Nat)
  | [.seq (.fin 256) none], .cons bs .nil => some bs
  | _, _ => none

private def tlPackProof (bs : List Nat) : (ts : List (Ty Empty)) → Option (HList twoLawModel.Val ts)
  | [.seq (.fin 256) none] => some (.cons bs .nil)
  | _ => none

private def runTwoLawProve (d : Deployed twoLawVocab) (w y : Nat) : Option (List Nat) :=
  if hEmpty : Stack.Takes (d.stack 0) = [] then
    (tlInputs d.entry.ins w y).bind fun ins =>
      (prove execute d twoLawModel 0 (hideAll twoLawModel 0 ins) hEmpty
        (fun _ _ => none) 128).bind tlExtractProof
  else none

private def runTwoLawProveSpec (d : Deployed twoLawVocab) (w y : Nat) : Option (List Nat) :=
  if hEmpty : Stack.Takes (d.stack 0) = [] then
    (tlInputs d.entry.ins w y).bind fun ins =>
      let cr := specialize d 0
      let p := cr.denote twoLawModel (Defs.fnTable twoLawModel d.admitted.program.defs)
        (hideAll twoLawModel 0 ins) (cast (congrArg (HList twoLawModel.Val) hEmpty.symm) .nil)
      match (runProcess twoLawModel (fun _ _ => none) 0 p 128).1 with
      | .ended (.returned (_, gives)) => tlExtractProof gives
      | _ => none
  else none

private def runTwoLawVerify (d : Deployed twoLawVocab) (y : Nat) (proof : List Nat) : Bool :=
  match tlInputs d.entry.ins 0 y, tlPackProof proof (Stack.Takes (d.stack 1)) with
  | some ins, some taken =>
      (verify execute d twoLawModel 1 (hideAll twoLawModel 1 ins) taken
        (fun _ _ => none) 128).isSome
  | _, _ => false

private def runTwoLawVerifySpec (d : Deployed twoLawVocab) (y : Nat) (proof : List Nat) : Bool :=
  match tlInputs d.entry.ins 0 y, tlPackProof proof (Stack.Takes (d.stack 1)) with
  | some ins, some taken =>
      let cr := specialize d 1
      let p := cr.denote twoLawModel (Defs.fnTable twoLawModel d.admitted.program.defs)
        (hideAll twoLawModel 1 ins) taken
      match (runProcess twoLawModel (fun _ _ => none) 1 p 128).1 with
      | .ended (.returned _) => true
      | _ => false
  | _, _ => false

def runBehaviorSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  -- Canonical wire format checks
  expect "byteWidth_cases" <|
    byteWidth 0 == 0 &&
    byteWidth 1 == 0 &&
    byteWidth 2 == 1 &&
    byteWidth 256 == 1 &&
    byteWidth 257 == 2 &&
    byteWidth (2 ^ 64) == 8 &&
    byteWidth (2 ^ 65) == 9

  expect "formatFin_roundtrip_and_reject" <|
    (formatFin 257).write 256 == [0, 1] &&
    (formatFin 257).read [0, 1, 99] == some (256, [99]) &&
    (formatFin 257).read [1, 1] == none &&
    (formatFin 257).read [256, 0] == none &&
    (formatFin 17).write 16 == [16] &&
    (formatFin 17).read [17] == none &&
    (formatFin 17).read [] == none

  expect "formatBool_roundtrip_and_reject" <|
    formatBool.write false == [0] &&
    formatBool.write true == [1] &&
    formatBool.read [0, 42] == some (false, [42]) &&
    formatBool.read [1] == some (true, []) &&
    formatBool.read [2] == none &&
    formatBool.read [] == none

  expect "formatNat_leb128_roundtrip_and_canonical" <|
    formatNat.write 0 == [0] &&
    formatNat.write 127 == [127] &&
    formatNat.write 128 == [128, 1] &&
    formatNat.write 300 == [172, 2] &&
    formatNat.read [0, 7] == some (0, [7]) &&
    formatNat.read [128, 1, 9] == some (128, [9]) &&
    formatNat.read [172, 2] == some (300, []) &&
    formatNat.read [128, 0] == none &&
    formatNat.read [129, 0] == none &&
    formatNat.read [128, 128, 0] == none &&
    formatNat.read [256] == none

  expect "formatSeq_roundtrip_and_reject" <|
    (formatSeqSized (formatFin 17) 3).write [1, 5, 16] == [1, 5, 16] &&
    (formatSeqSized (formatFin 17) 3).read [1, 5, 16, 99] == some ([1, 5, 16], [99]) &&
    (formatSeqSized (formatFin 17) 3).read [1, 5] == none &&
    (formatSeqSized (formatFin 17) 3).read [1, 5, 17] == none &&
    (formatSeqUnsized formatBool).write [true, false, true] == [3, 1, 0, 1] &&
    (formatSeqUnsized formatBool).read [3, 1, 0, 1, 88] == some ([true, false, true], [88]) &&
    (formatSeqUnsized formatBool).read [3, 1, 0] == none &&
    (formatSeqUnsized formatBool).read [128, 0] == none

  -- Deployment roles, layer stacks, and identity binding
  expect "schnorr_roles_and_distinct_identities" <|
    env.schnorrDeployed.roles == some (0, 1) &&
    env.interactiveDeployed.roles == none &&
    (env.interactiveDeployed.stack 0).isEmpty &&
    (env.interactiveDeployed.stack 1).isEmpty &&
    env.authoredDeployed.roles == some (0, 1) &&
    (env.authoredDeployed.stack 0).map (·.line) == [.layout] &&
    (env.authoredDeployed.stack 1).map (·.line) == [.layout] &&
    (env.schnorrDeployed.stack 0).map (·.line) == [.construction, .layout] &&
    (env.schnorrDeployed.stack 1).map (·.line) == [.construction, .layout] &&
    (env.retrySchnorrDeployed.stack 0).map (·.line) == [.samples, .construction, .layout] &&
    (env.retrySchnorrDeployed.stack 1).map (·.line) == [.construction, .layout] &&
    deployedIdentity deployEncoder env.schnorrDeployed !=
      deployedIdentity deployEncoder env.schnorrTaggedDeployed &&
    deployedIdentity deployEncoder env.schnorrTaggedDeployed !=
      deployedIdentity deployEncoder env.schnorrTaggedOtherAppDeployed &&
    deployedIdentity deployEncoder env.schnorrDeployed !=
      deployedIdentity deployEncoder env.schnorrAppCtxDeployed &&
    deployedIdentity deployEncoder env.schnorrDeployed !=
      deployedIdentity deployEncoder env.schnorrCompactDeployed

  -- Standard Schnorr prove, verify, specialization agreement, and negative controls
  expect "schnorr_honest_and_specialized" <|
    match runProve env.schnorrDeployed 7 13 5, runProveSpecialized env.schnorrDeployed 7 13 5 with
    | some p1, some p2 =>
        p1 == p2 &&
        p1.length == 2 &&
        p1.all (fun b => decide (b < 256)) &&
        runVerify env.schnorrDeployed 13 p1 &&
        runVerifySpecialized env.schnorrDeployed 13 p1
    | _, _ => false

  expect "schnorr_negative_controls" <|
    match runProve env.schnorrDeployed 7 13 5, runProve env.schnorrDeployed 6 13 5 with
    | some goodProof, some badWitnessProof =>
        !runVerify env.schnorrDeployed 12 goodProof &&
        !runVerify env.schnorrDeployed 13 [goodProof.getD 0 0, (goodProof.getD 1 0 + 1) % 11] &&
        !runVerify env.schnorrDeployed 13 (goodProof.take 1) &&
        !runVerify env.schnorrDeployed 13 (goodProof ++ [0]) &&
        !runVerify env.schnorrDeployed 13 [goodProof.getD 0 0, 11] &&
        !runVerify env.schnorrDeployed 13 badWitnessProof &&
        !runVerifySpecialized env.schnorrDeployed 12 goodProof &&
        !runVerifySpecialized env.schnorrDeployed 13 (goodProof ++ [0])
    | _, _ => false

  -- Weak Fiat-Shamir prevention and session-tag + application binding
  expect "schnorr_weak_fs_stmt_sep" <|
    match runProve env.schnorrDeployed 7 13 5, runProve env.schnorrDeployed 1 2 5 with
    | some p1, some p2 =>
        p1.getD 0 0 == p2.getD 0 0 &&
        p1 != p2 &&
        runVerify env.schnorrDeployed 13 p1 &&
        runVerify env.schnorrDeployed 2 p2 &&
        !runVerify env.schnorrDeployed 13 p2 &&
        !runVerify env.schnorrDeployed 2 p1
    | _, _ => false

  expect "schnorr_tag_sep" <|
    match runProve env.schnorrDeployed 7 13 5, runProve env.schnorrTaggedDeployed 7 13 5 with
    | some p1, some pTag =>
        p1 != pTag &&
        runVerify env.schnorrTaggedDeployed 13 pTag &&
        !runVerify env.schnorrDeployed 13 pTag
    | _, _ => false

  expect "schnorr_tag_app_sep" <|
    match runProve env.schnorrTaggedDeployed 7 13 5,
        runProve env.schnorrTaggedOtherAppDeployed 7 13 5 with
    | some pTag, some pTagApp =>
        pTag != pTagApp &&
        runVerify env.schnorrTaggedOtherAppDeployed 13 pTagApp &&
        !runVerify env.schnorrTaggedDeployed 13 pTagApp &&
        !runVerify env.schnorrTaggedOtherAppDeployed 13 pTag
    | _, _ => false

  expect "schnorr_app_ctx_sep" <|
    match runProve env.schnorrDeployed 7 13 5, runProve env.schnorrAppCtxDeployed 7 13 5 with
    | some p1, some pApp =>
        p1 != pApp &&
        runVerify env.schnorrAppCtxDeployed 13 pApp &&
        !runVerify env.schnorrDeployed 13 pApp
    | _, _ => false

  -- Authored, branching, subprotocol, and looped deployments
  expect "authored_and_branching_executed" <|
    match runProve env.authoredDeployed 7 13 5, runProveSpecialized env.authoredDeployed 7 13 5,
        runProve env.branchingStreamingDeployed 7 13 5,
        runProveSpecialized env.branchingStreamingDeployed 7 13 5 with
    | some pa1, some pa2, some pb1, some pb2 =>
        pa1 == pa2 &&
        pa1.length == 2 &&
        runVerify env.authoredDeployed 13 pa1 &&
        runVerifySpecialized env.authoredDeployed 13 pa1 &&
        !runVerify env.authoredDeployed 12 pa1 &&
        !runVerify env.authoredDeployed 13 (pa1 ++ [0]) &&
        pb1 == pb2 &&
        pb1.length == 2 &&
        runVerify env.branchingStreamingDeployed 13 pb1 &&
        runVerifySpecialized env.branchingStreamingDeployed 13 pb1 &&
        !runVerify env.branchingStreamingDeployed 12 pb1 &&
        !runVerify env.branchingStreamingDeployed 13 [pb1.getD 0 0, (pb1.getD 1 0 + 1) % 11]
    | _, _, _, _ => false

  expect "schnorr_hardened_samples" <|
    match runProve env.schnorrSamplesDeployed 7 13 0,
        runProve env.schnorrSamplesDeployed 1 2 0,
        runProve env.schnorrSamplesAppDeployed 7 13 0 with
    | some ps1, some ps2, some psApp =>
        ps1.getD 0 0 != ps2.getD 0 0 &&
        ps1.getD 0 0 != psApp.getD 0 0 &&
        runVerify env.schnorrSamplesDeployed 13 ps1 &&
        runVerify env.schnorrSamplesDeployed 2 ps2 &&
        runVerify env.schnorrSamplesAppDeployed 13 psApp
    | _, _, _ => false

  expect "double_apply_executed" <|
    match runProve env.doubleApplyDeployed 7 13 5,
        runProveSpecialized env.doubleApplyDeployed 7 13 5 with
    | some pd1, some pd2 =>
        pd1 == pd2 &&
        pd1.length == 4 &&
        runVerify env.doubleApplyDeployed 13 pd1 &&
        runVerifySpecialized env.doubleApplyDeployed 13 pd1 &&
        !runVerify env.doubleApplyDeployed 12 pd1
    | _, _ => false

  expect "double_apply_samples_executed" <|
    match runProve env.doubleApplySamplesDeployed 7 13 0,
        runProveSpecialized env.doubleApplySamplesDeployed 7 13 0 with
    | some pds1, some pds2 =>
        pds1 == pds2 &&
        pds1.length == 4 &&
        pds1.getD 0 0 != pds1.getD 2 0 &&
        runVerify env.doubleApplySamplesDeployed 13 pds1 &&
        runVerifySpecialized env.doubleApplySamplesDeployed 13 pds1 &&
        !runVerify env.doubleApplySamplesDeployed 12 pds1
    | _, _ => false

  expect "loop_schnorr_executed" <|
    match runProve env.loopSchnorrDeployed 7 13 5,
        runProveSpecialized env.loopSchnorrDeployed 7 13 5 with
    | some pl1, some pl2 =>
        pl1 == pl2 &&
        pl1.length == 4 &&
        runVerify env.loopSchnorrDeployed 13 pl1 &&
        runVerifySpecialized env.loopSchnorrDeployed 13 pl1 &&
        !runVerify env.loopSchnorrDeployed 12 pl1
    | _, _ => false

  expect "loop_schnorr_samples_executed" <|
    match runProve env.loopSchnorrSamplesDeployed 7 13 0,
        runProveSpecialized env.loopSchnorrSamplesDeployed 7 13 0 with
    | some pls1, some pls2 =>
        pls1 == pls2 &&
        pls1.length == 4 &&
        pls1.getD 0 0 != pls1.getD 2 0 &&
        runVerify env.loopSchnorrSamplesDeployed 13 pls1 &&
        runVerifySpecialized env.loopSchnorrSamplesDeployed 13 pls1 &&
        !runVerify env.loopSchnorrSamplesDeployed 12 pls1
    | _, _ => false

  -- Multi-draw, compact layout, and retried attempt execution
  expect "multiDraw_honest_and_specialized" <|
    match runProve env.multiDrawDeployed 7 13 4, runProveSpecialized env.multiDrawDeployed 7 13 4,
        runProve env.multiDrawDeployed 7 13 6, runProveSpecialized env.multiDrawDeployed 7 13 6 with
    | some p1, some p2, some q1, some q2 =>
        p1 == p2 &&
        q1 == q2 &&
        p1 != q1 &&
        p1.length == 2 &&
        runVerify env.multiDrawDeployed 13 p1 &&
        runVerifySpecialized env.multiDrawDeployed 13 p1 &&
        !runVerify env.multiDrawDeployed 12 p1 &&
        runVerify env.multiDrawDeployed 13 q1 &&
        runVerifySpecialized env.multiDrawDeployed 13 q1 &&
        !runVerify env.multiDrawDeployed 12 q1
    | _, _, _, _ => false

  expect "schnorr_compact_layout" <|
    match runProve env.schnorrCompactDeployed 7 13 5,
        runProveSpecialized env.schnorrCompactDeployed 7 13 5 with
    | some p1, some p2 =>
        let c0 := p1.getD 0 0
        let z0 := p1.getD 1 0
        let wrongCh := [(c0 + 1) % 11, (c0 + 2) % 11, (c0 + 3) % 11, (c0 + 4) % 11]
        let wrongResp := [(z0 + 1) % 11, (z0 + 2) % 11, (z0 + 3) % 11, (z0 + 4) % 11]
        let wrongStmts := [1, 2, 3, 4]
        let rejCh := (wrongCh.filter fun c => !runVerify env.schnorrCompactDeployed 13 [c, z0]).length
        let rejResp := (wrongResp.filter fun z => !runVerify env.schnorrCompactDeployed 13 [c0, z]).length
        let rejStmts := (wrongStmts.filter fun y => !runVerify env.schnorrCompactDeployed y p1).length
        p1 == p2 &&
        p1.length == 2 &&
        runVerify env.schnorrCompactDeployed 13 p1 &&
        runVerifySpecialized env.schnorrCompactDeployed 13 p1 &&
        !runVerify env.schnorrCompactDeployed 13 [11, z0] &&
        !runVerify env.schnorrCompactDeployed 13 (p1 ++ [0]) &&
        !runVerify env.schnorrCompactDeployed 13 (p1.take 1) &&
        decide (rejCh ≥ 3) &&
        decide (rejResp ≥ 3) &&
        decide (rejStmts ≥ 3)
    | _, _ => false

  expect "retry_schnorr_rollback_and_specialized" <|
    match resolveSessionBytes deployEncoder env.admittedSuite retrySchnorrDecl none,
        runProve env.retrySchnorrDeployed 7 13 0,
        runProveSpecialized env.retrySchnorrDeployed 7 13 0 with
    | .ok ⟨sessBytes, _⟩, some p1, some p2 =>
        let baseHash := mixBytes (mixBytes 7 sessBytes + 13) (encodeSite ⟨[], ⟨410⟩⟩)
        let r0 := baseHash % 11
        let r1 := (baseHash + 17 + 1) % 11
        let commit0 := powMod 2 r0 23
        let commit1 := powMod 2 r1 23
        p1 == p2 &&
        p1.length == 2 &&
        commit0 != commit1 &&
        p1.getD 0 0 == commit1 &&
        runVerify env.retrySchnorrDeployed 13 p1 &&
        runVerifySpecialized env.retrySchnorrDeployed 13 p1 &&
        !runVerify env.retrySchnorrDeployed 14 p1
    | _, _, _ => false

  -- Pure collision-free ideal random-oracle deployment (`deployIdeal`)
  expect "schnorr_ideal_verifier_and_answerService" <|
    match runProve env.schnorrDeployed 7 13 5,
        schnorrInputs env.schnorrIdealDeployed.entry.ins 0 13,
        packProofBytes (runProve env.schnorrDeployed 7 13 5 |>.getD [])
          (Stack.Takes (env.schnorrIdealDeployed.stack 1)) with
    | some goodProof, some ins, some taken =>
        let pGood := env.schnorrIdealDeployed.run deployModel 1 (hideAll deployModel 1 ins) taken
        let (resGood, queriesGood) := runIdealOracle pGood 64
        let pAnswered := Process.answerService idealServiceKey
          (LayerBuild.IdealRO.asOracle deployModel schnorrIdealRO) pGood
        let ansGood := match (runProcess deployModel (fixedNonceSource 0) 1 pAnswered 128).1 with
          | .ended (.returned _) => true
          | _ => false
        match packProofBytes [goodProof.getD 0 0, (goodProof.getD 1 0 + 1) % 11]
            (Stack.Takes (env.schnorrIdealDeployed.stack 1)) with
        | some badTaken =>
            let pBad := env.schnorrIdealDeployed.run deployModel 1 (hideAll deployModel 1 ins) badTaken
            let (resBad, _) := runIdealOracle pBad 64
            let pBadAnswered := Process.answerService idealServiceKey
              (LayerBuild.IdealRO.asOracle deployModel schnorrIdealRO) pBad
            let ansBad := match (runProcess deployModel (fixedNonceSource 0) 1 pBadAnswered 128).1 with
              | .ended (.returned _) => true
              | _ => false
            resGood.isSome && queriesGood.length == 1 && resBad.isNone &&
            ansGood && !ansBad
        | none => false
    | _, _, _ => false

  expect "multiDraw_ideal_verifier" <|
    match runProve env.multiDrawDeployed 7 13 4,
        schnorrInputs env.multiDrawIdealDeployed.entry.ins 0 13,
        packProofBytes (runProve env.multiDrawDeployed 7 13 4 |>.getD [])
          (Stack.Takes (env.multiDrawIdealDeployed.stack 1)) with
    | some goodMulti, some insMulti, some takenMulti =>
        let (resMulti, qsMulti) := runIdealOracle
          (env.multiDrawIdealDeployed.run deployModel 1 (hideAll deployModel 1 insMulti) takenMulti) 64
        match packProofBytes [goodMulti.getD 0 0, (goodMulti.getD 1 0 + 1) % 11]
            (Stack.Takes (env.multiDrawIdealDeployed.stack 1)) with
        | some badTaken =>
            let (resBad, _) := runIdealOracle
              (env.multiDrawIdealDeployed.run deployModel 1 (hideAll deployModel 1 insMulti) badTaken) 64
            resMulti.isSome && qsMulti.length == 2 && qsMulti[0]? != qsMulti[1]? &&
            resBad.isNone
        | none => false
    | _, _, _ => false

  expect "doubleApply_ideal_verifier" <|
    match runProve env.doubleApplyDeployed 7 13 5,
        schnorrInputs env.doubleApplyIdealDeployed.entry.ins 0 13,
        packProofBytes (runProve env.doubleApplyDeployed 7 13 5 |>.getD [])
          (Stack.Takes (env.doubleApplyIdealDeployed.stack 1)) with
    | some _goodApp, some insApp, some takenApp =>
        let (resApp, qsApp) := runIdealOracle
          (env.doubleApplyIdealDeployed.run deployModel 1 (hideAll deployModel 1 insApp) takenApp) 64
        resApp.isSome && qsApp.length == 2 && qsApp[0]? != qsApp[1]?
    | _, _, _ => false

  expect "loopSchnorr_ideal_verifier" <|
    match runProve env.loopSchnorrDeployed 7 13 5,
        schnorrInputs env.loopSchnorrIdealDeployed.entry.ins 0 13,
        packProofBytes (runProve env.loopSchnorrDeployed 7 13 5 |>.getD [])
          (Stack.Takes (env.loopSchnorrIdealDeployed.stack 1)) with
    | some _goodLoop, some insLoop, some takenLoop =>
        let (resLoop, qsLoop) := runIdealOracle
          (env.loopSchnorrIdealDeployed.run deployModel 1 (hideAll deployModel 1 insLoop) takenLoop) 64
        resLoop.isSome && qsLoop.length == 2 && qsLoop[0]? != qsLoop[1]?
    | _, _, _ => false

  expect "schnorr_ideal_only_suite_no_hash_slots" <|
    match schnorrInputs env.schnorrIdealOnlyDeployed.entry.ins 0 13,
        packProofBytes [9, 0] (Stack.Takes (env.schnorrIdealOnlyDeployed.stack 1)) with
    | some ins, some taken =>
        let p := env.schnorrIdealOnlyDeployed.run deployModel 1 (hideAll deployModel 1 ins) taken
        let (_, qs) := runIdealOracle p 64
        qs.length == 1 &&
        match qs with
        | [(metaLog, dataLog, _)] =>
            metaLog.length == 3 && dataLog.length == 2
        | _ => false
    | _, _ => false

  -- Interactive two-role scheduler, trailing-message elision, and site label separation
  expect "schnorr_interactive_accepts" <|
    match schnorrInputs env.schnorrDeployed.entry.ins 7 13 with
    | some ins =>
        let pProg := roleMeaning deployModel env.schnorrDeployed.admitted.program
          env.schnorrDeployed.callee 0 [] (hideAll deployModel 0 ins)
        let vProg := roleMeaning deployModel env.schnorrDeployed.admitted.program
          env.schnorrDeployed.callee 1 [] (hideAll deployModel 1 ins)
        match runInteractive deployModel (fixedNonceSource 5) 0 1 pProg vProg 32 with
        | (.ended (.returned _), .ended (.returned _), _) => true
        | _ => false
    | none => false

  expect "schnorr_trailing_message_elision" <|
    (⟨[], ⟨12⟩⟩ : Site) ∈ constructionClauseSites env.schnorrDeployed 0 &&
    (⟨[], ⟨13⟩⟩ : Site) ∈ constructionClauseSites env.schnorrDeployed 0 &&
    !((⟨[], ⟨16⟩⟩ : Site) ∈ constructionClauseSites env.schnorrDeployed 0) &&
    (⟨[], ⟨12⟩⟩ : Site) ∈ constructionClauseSites env.schnorrDeployed 1 &&
    (⟨[], ⟨13⟩⟩ : Site) ∈ constructionClauseSites env.schnorrDeployed 1 &&
    !((⟨[], ⟨16⟩⟩ : Site) ∈ constructionClauseSites env.schnorrDeployed 1) &&
    (⟨[], ⟨12⟩⟩ : Site) ∈ constructionClauseSites env.schnorrIdealDeployed 1 &&
    (⟨[], ⟨13⟩⟩ : Site) ∈ constructionClauseSites env.schnorrIdealDeployed 1 &&
    !((⟨[], ⟨16⟩⟩ : Site) ∈ constructionClauseSites env.schnorrIdealDeployed 1)

  expect "site_label_through_path_separation" <|
    msgLabel ⟨[⟨1⟩], ⟨5⟩⟩ != msgLabel ⟨[⟨2⟩], ⟨5⟩⟩ &&
    msgLabel ⟨[], ⟨5⟩⟩ != msgLabel ⟨[⟨1⟩], ⟨5⟩⟩ &&
    drawLabel ⟨[⟨1⟩], ⟨5⟩⟩ != drawLabel ⟨[⟨2⟩], ⟨5⟩⟩ &&
    msgLabel ⟨[⟨1⟩], ⟨5⟩⟩ != drawLabel ⟨[⟨1⟩], ⟨5⟩⟩

  -- Distribution-aware `V.LawKey` dispatch (`uniform` vs `nonzero` on `.fin 11`)
  expect "twoLaw_distribution_dispatch_and_execution" <|
    let dUnif := (findSuiteDerive twoLawEncoder env.admittedTwoLaw twoLawSuite .nat .uniform [] tlElem).map (·.hdr.key)
    let dNonZ := (findSuiteDerive twoLawEncoder env.admittedTwoLaw twoLawSuite .nat .nonzero [] tlElem).map (·.hdr.key)
    match runTwoLawProve env.twoLawDeployed 4 4, runTwoLawProveSpec env.twoLawDeployed 4 4,
        runTwoLawProve env.twoLawSwappedDeployed 4 4 with
    | some p1, some p2, some pSwap =>
        dUnif == some ⟨104⟩ &&
        dNonZ == some ⟨105⟩ &&
        deployedIdentity twoLawEncoder env.twoLawDeployed !=
          deployedIdentity twoLawEncoder env.twoLawSwappedDeployed &&
        p1 == p2 &&
        p1 != pSwap &&
        runTwoLawVerify env.twoLawDeployed 4 p1 &&
        runTwoLawVerifySpec env.twoLawDeployed 4 p1 &&
        !runTwoLawVerify env.twoLawDeployed 5 p1 &&
        !runTwoLawVerify env.twoLawDeployed 4 pSwap &&
        runTwoLawVerify env.twoLawSwappedDeployed 4 pSwap
    | _, _, _ => false

  -- Depth-8 diamond-DAG specialization (`2^8 = 256` call paths, linear `astSize`)
  let crP := specialize env.dagSchnorrDeployed 0
  let crV := specialize env.dagSchnorrDeployed 1
  expect "dag_specialize_linear_size" <|
    crP.procSigs.length == 9 &&
    crV.procSigs.length == 9 &&
    decide (crP.astSize < 160) &&
    decide (crV.astSize < 160)

  let dagProof := runProve env.dagSchnorrDeployed 7 13 5
  expectEq "dag_specialize_prove_agreement" dagProof (some [9, 2])
  expectEq "dag_specialize_prove_specialized"
    (runProveSpecialized env.dagSchnorrDeployed 7 13 5) dagProof
  match dagProof with
  | some p =>
      expect "dag_specialize_verify_honest" <|
        runVerify env.dagSchnorrDeployed 13 p &&
        runVerifySpecialized env.dagSchnorrDeployed 13 p
      expect "dag_specialize_verify_rejects_wrong_statement" <|
        !runVerify env.dagSchnorrDeployed 12 p
  | none =>
      expect "dag_specialize_proof_present" false "dagSchnorr prover returned none"

end Zkc.Core.Tests.CoreExec
