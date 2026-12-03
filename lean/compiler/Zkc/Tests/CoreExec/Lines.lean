import Zkc.Tests.CoreExec.LineHelpers

/-!
The rows of a scheme as its lines: on every fixture that has lines, the verifier under its
lines accepts the proof that the prover under its lines gives and refuses changed proofs and
statements; a proof under one session tag or application is refused under another; the exact
bytes of some proofs; the stops of a carried coin that differs and of a trailing unit.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-- The occurrences at which the prover under its lines asked a private coin. -/
private def askedAt (L : Lines deployVocab) (witness statement : Nat) : Option (List (List Frame)) :=
  (schnorrInputs L.entry.ins witness statement).map fun ins =>
    (runProcess deployModel (fixedNonceSource 5) L.prover
        (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512).2.filterMap fun
      | .owned _ _ at_ _ _ => some at_.path
      | _ => none

def runLinesSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  expect "lines_schnorr_plain" <|
    toyRow env.admittedSuite schnorrDecl
  expect "lines_schnorr_tagged" <|
    toyRow env.admittedSuite schnorrTaggedDecl
  expect "lines_schnorr_tagged_other_app" <|
    toyRow env.admittedSuite schnorrTaggedOtherAppDecl
  expect "lines_schnorr_app_ctx" <|
    toyRow env.admittedSuite schnorrAppCtxDecl
  expect "lines_tag_separates" <|
    refusedUnder env schnorrDecl schnorrTaggedDecl (fixedNonceSource 5) (fixedNonceSource 0) 7 13 &&
    refusedUnder env schnorrTaggedDecl schnorrDecl (fixedNonceSource 5) (fixedNonceSource 0) 7 13
  expect "lines_application_separates" <|
    refusedUnder env schnorrTaggedDecl schnorrTaggedOtherAppDecl (fixedNonceSource 5)
      (fixedNonceSource 0) 7 13 &&
    refusedUnder env schnorrTaggedOtherAppDecl schnorrTaggedDecl (fixedNonceSource 5)
      (fixedNonceSource 0) 7 13
  expect "lines_application_separates_untagged" <|
    refusedUnder env schnorrDecl schnorrAppCtxDecl (fixedNonceSource 5) (fixedNonceSource 0) 7 13 &&
    refusedUnder env schnorrAppCtxDecl schnorrDecl (fixedNonceSource 5) (fixedNonceSource 0) 7 13
  expect "lines_shapes_multiDraw" <|
    toyRow env.admittedSuite multiDrawDecl
  expect "lines_shapes_doubleApply" <|
    toyRow env.admittedSuite doubleApplyDecl
  expect "lines_shapes_loopSchnorr" <|
    toyRow env.admittedSuite loopSchnorrDecl
  expect "lines_shapes_branchingStreaming" <|
    toyRow env.admittedSuite branchingStreamingDecl

  -- The depth-8 diamond of applications in one row, with its exact proof bytes
  expect "lines_shapes_dagSchnorr" <|
    toyRow env.admittedDag dagSchnorrDecl
  match (Declaration.resolve deployEncoder env.admittedDag dagSchnorrDecl).toOption.join with
  | some dagLines =>
      expectEq "lines_shapes_dagSchnorr_proof"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) dagLines 7 13)
        (some [9, 2])
      expect "lines_shapes_dagSchnorr_all_8_changed_refused" <|
        (changedProofs 13 [9, 2]).all fun c =>
          linedRejects deployModel 512 schnorrInputs (fixedNonceSource 0) dagLines c.1 c.2
  | none =>
      expect "lines_shapes_dagSchnorr_resolves" false "dagSchnorrDecl failed to resolve"

  expect "lines_authored" <|
    toyRow env.admittedSuite authoredDecl
  expect "lines_carried_row" <|
    toyRow env.admittedSuite schnorrCarriedDecl
  expect "lines_carried_row_alt" <|
    toyRowAt env.admittedSuite schnorrCarriedDecl 2 4

  match env.linesOf schnorrCarriedDecl with
  | some carriedLines =>
      expectEq "lines_carried_proof_len"
        ((linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) carriedLines 7 13).map List.length)
        (some 3)
      expectEq "lines_carried_proof_bytes_alt"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) carriedLines 2 4)
        (some [9, 10, 3])
      expect "lines_coin_refused_carried" <|
        linedStop carriedLines 4 [9, 0, 3] ==
          some (.declared .reject ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩)
  | none =>
      expect "lines_carried_resolves" false "schnorrCarriedDecl failed to resolve"

  expect "lines_compact_row" <|
    toyRow env.admittedSuite schnorrCompactDecl
  expect "lines_compact_row_alt" <|
    toyRowAt env.admittedSuite schnorrCompactDecl 2 4

  match env.linesOf schnorrCompactDecl with
  | some compactLines =>
      expectEq "lines_compact_proof_length"
        ((linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) compactLines 7 13).map List.length)
        (some 2)
      expect "lines_coin_refused_compact_mismatch" <|
        linedStop compactLines 4 [0, 3] ==
          some (.declared .reject ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩)
      expect "lines_coin_refused_compact_trailing" <|
        linedStop compactLines 4 [10, 3, 0] ==
          some (.declared .reject ⟨[.line Lines.transports], ⟨0⟩⟩)
  | none =>
      expect "lines_compact_resolves" false "schnorrCompactDecl failed to resolve"

  match env.linesOf retryPlainDecl with
  | some retryLines =>
      expect "lines_retried" <|
        toyRow env.admittedSuite retryPlainDecl &&
        askedAt retryLines 7 13 == some [[.attempt ⟨409⟩ 0], [.attempt ⟨409⟩ 1]]
  | none =>
      expect "lines_retried_resolves" false "retryPlainDecl failed to resolve"

  expect "lines_two_laws_honest" <|
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder env.admittedTwoLaw twoLawDecl
      (fun _ _ => none) (fun _ _ => none) 4 4
  expect "lines_two_laws_swapped" <|
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder env.admittedTwoLaw twoLawSwappedDecl
      (fun _ _ => none) (fun _ _ => none) 4 4

  expect "lines_retried_compact_row" <|
    toyRow env.admittedSuite retryCompactDecl
  expect "lines_retried_compact_row_alt" <|
    toyRowAt env.admittedSuite retryCompactDecl 2 4

  expect "lines_none_or_refused" <|
    (Declaration.resolve deployEncoder env.admittedSuite interactiveDecl).toOption.map (·.isNone) ==
      some true &&
    (Declaration.resolve deployEncoder env.admittedSuite
      { schnorrDecl with entry := ⟨999⟩ }).toOption.isNone

end Zkc.Core.Tests.CoreExec
