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
      .op ⟨3010⟩ [3] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨3011⟩ [4] (.compute [0] (.row .base)) [3],
      .op ⟨3012⟩ [5] (.event (.flow .message 0 [1]) dPoint) [4],
      .op ⟨3013⟩ [6] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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
      .op ⟨1300⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨1301⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨1302⟩ [4] (.event (.flow .opening 0 [1]) dPoint) [3],
      .op ⟨1303⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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

/-- The fixtures' suite with no leaf of a scalar in its unit layout. -/
private def pointOnlySuite : ModuleRef where
  members := toySuite.members.filter fun member => member.2 ≠ ⟨102⟩ ∧ member.2 ≠ ⟨105⟩

private def pointOnlyDecl : Declaration :=
  { schnorrDecl with key := ⟨73⟩, construction := .derived pointOnlySuite none }

private def retryOnceDecl : Declaration :=
  { retryPlainDecl with key := ⟨72⟩, retry := some (1, ⟨[], ⟨409⟩⟩) }

private def twoLawSuiteExchanged : ModuleRef where
  members := twoLawSuite.members
  lawMembers := [
    (SuiteSlot.decode, twoLawEncoder.lawKey .uniform, ⟨105⟩),
    (SuiteSlot.decode, twoLawEncoder.lawKey .nonzero, ⟨104⟩)]

private def twoLawExchangedDecl : Declaration :=
  { twoLawDecl with construction := .derived twoLawSuiteExchanged none }

private def schnorrCompactSamplesDecl : Declaration :=
  { schnorrCompactDecl with key := ⟨84⟩, samples := [⟨109⟩] }

def runLineShapesSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  match admit shapesProgram noAssociation with
  | .error _ =>
      expect "admit_shapesProgram" false "shapesProgram failed to admit"
  | .ok admittedShapes =>
      expect "lines_two_statement_inputs" <|
        rowHolds deployModel 512 (twoStatementInputs 2) deployEncoder admittedShapes
          twoStatementDecl (fixedNonceSource 5) (fixedNonceSource 0) 7 13
      expectEq "lines_two_statement_inputs_proofs"
        ((Declaration.resolve deployEncoder admittedShapes twoStatementDecl).toOption.join.map fun L =>
          (linedProve deployModel 512 (twoStatementInputs 2) (fixedNonceSource 5) L 7 13,
            linedProve deployModel 512 (twoStatementInputs 5) (fixedNonceSource 5) L 7 13))
          (some (some [9, 4], some [9, 3]))
      -- By the schedule written out: the statement is both points, each under the label of its
      -- number, and the challenge is drawn at the sites `3012` and `3013`: `3` with the second
      -- point `2`, and `6` with `5`
      expectEq "lines_two_statement_inputs_by_the_schedule"
        ((Declaration.resolve deployEncoder admittedShapes twoStatementDecl).toOption.join.bind
          fun L => (sessionOf L).map fun session =>
            [2, 5].map fun second =>
              (linedProve deployModel 512 (twoStatementInputs second) (fixedNonceSource 5) L 7 13,
                (scheduleDraws (· % 256)
                  (scheduleCoin labelBytes
                    (scheduleMessage labelBytes
                      (scheduleStart labelBytes session [[13], [second]]) ⟨[], ⟨3012⟩⟩ [9])
                    ⟨[], ⟨3013⟩⟩) 1).1.map fun byte => schnorrProof 5 7 (byte % 11)))
        (some [(some [9, 4], [[9, 4]]), (some [9, 3], [[9, 3]])])

      expect "lines_opening" <|
        rowHolds deployModel 512 schnorrInputs deployEncoder admittedShapes openingDecl
          (fixedNonceSource 5) (fixedNonceSource 0) 7 13 &&
        rowHolds deployModel 512 schnorrInputs deployEncoder admittedShapes openingDecl
          (fixedNonceSource 5) (fixedNonceSource 0) 2 4 &&
        (Declaration.resolve deployEncoder admittedShapes openingDecl).toOption.join.map (fun L =>
          linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13) ==
          some (some [9, 9])
      expectEq "lines_opening_proof"
        ((Declaration.resolve deployEncoder admittedShapes openingDecl).toOption.join.map (fun L =>
          linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13))
        (some (some [9, 9]))
      -- The commitment is absorbed as an opening and the response is a message of rows: by the
      -- schedule written out the challenge drawn at the sites `1302` and `1303` is `10`, and
      -- the response `5 + 10 · 7 = 9` modulo `11`, the same bytes as before the suite's
      -- members by chance
      expectEq "lines_opening_by_the_schedule"
        ((Declaration.resolve deployEncoder admittedShapes openingDecl).toOption.join.map fun L =>
          (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13,
            (scheduledChallenge L ⟨[], ⟨1302⟩⟩ ⟨[], ⟨1303⟩⟩ 13 9).map fun c =>
              (c, schnorrProof 5 7 c)))
        (some (some [9, 9], some (10, [9, 9])))

  expect "lines_absorb_only_before_a_coin" <|
    toyRow env.admittedSuite pointOnlyDecl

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
        some (.declared .exhausted ⟨[], ⟨409⟩⟩))

  expect "lines_two_laws_exchanged" <|
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder env.admittedTwoLaw twoLawExchangedDecl
      (fun _ _ => none) (fun _ _ => none) 4 4
  expectEq "lines_two_laws_proofs"
    ([twoLawDecl, twoLawSwappedDecl, twoLawExchangedDecl].map (fun declaration =>
      (Declaration.resolve twoLawEncoder env.admittedTwoLaw declaration).toOption.join.bind fun L =>
        linedProve twoLawModel 128 twoLawInputs (fun _ _ => none) L 4 4))
    [some [4, 7], some [4, 0], some [4, 8]]
  -- By the schedule written out: the statement `4`, the message `4` at the site `10`, the coin
  -- `11` and the coin `12`, each after its label; the response is the sum of the two challenges
  -- with the witness. The decoder that the suite binds to the law `uniform` is a byte modulo
  -- `11` and to `nonzero` one more than a byte modulo `10`; the second declaration binds the
  -- second to both laws, the third exchanges them (and each has its own session)
  let uniform := fun (byte : Nat) => byte % 11
  let nonzero := fun (byte : Nat) => 1 + byte % 10
  expectEq "lines_two_laws_by_the_schedule"
    ([(twoLawDecl, uniform, nonzero), (twoLawSwappedDecl, nonzero, nonzero),
        (twoLawExchangedDecl, nonzero, uniform)].map fun entry =>
      (Declaration.resolve twoLawEncoder env.admittedTwoLaw entry.1).toOption.join.bind fun L =>
        (sessionOf L).map fun session =>
          let afterMessage :=
            scheduleMessage labelBytes (scheduleStart labelBytes session [[4]]) ⟨[], ⟨10⟩⟩ [4]
          let first := scheduleDraws (· % 256) (scheduleCoin labelBytes afterMessage ⟨[], ⟨11⟩⟩) 1
          let second := scheduleDraws (· % 256) (scheduleCoin labelBytes first.2 ⟨[], ⟨12⟩⟩) 1
          (linedProve twoLawModel 128 twoLawInputs (fun _ _ => none) L 4 4,
            (first.1.zip second.1).map fun bytes =>
              [4, (entry.2.1 bytes.1 + entry.2.2 bytes.2 + 4) % 11]))
    [some (some [4, 7], [[4, 7]]), some (some [4, 0], [[4, 0]]), some (some [4, 8], [[4, 8]])]

  expect "lines_sampled_recovering" <|
    sampledRow env schnorrCompactSamplesDecl 7 13 [2, 4]
  -- By the schedule written out: the sampler's nonce, the challenge drawn after the commitment
  -- that it gives, and the response; the proof holds the challenge and the response
  expectEq "lines_sampled_recovering_by_the_schedule"
    ((env.linesOf schnorrCompactSamplesDecl).map fun L =>
      (linedProve deployModel 512 schnorrInputs noCoins L 7 13,
        (scheduledNonce L 7 13 ⟨[], ⟨10⟩⟩).bind fun nonce =>
          (scheduledChallenge L ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ 13 (powMod 2 nonce 23)).map fun c =>
            [c, (nonce + c * 7) % 11]))
    (some (some [2, 4], some [2, 4]))

  expect "place_frames_in_order" <|
    encodePlace ⟨[.application ⟨740⟩, .iteration ⟨809⟩ 1], ⟨710⟩⟩ ==
      sampleDomainTag ++ [2, 0, 228, 5, 1, 169, 6, 1, 198, 5] &&
    encodePlace ⟨[.iteration ⟨809⟩ 1, .application ⟨740⟩], ⟨710⟩⟩ ==
      sampleDomainTag ++ [2, 1, 169, 6, 1, 0, 228, 5, 198, 5]

end Zkc.Core.Tests.CoreExec
