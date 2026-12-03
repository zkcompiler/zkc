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
  -- The proof by the schedule written out: the challenge is the first byte drawn after the
  -- statement `13`, the commitment `9` at the site `12` and the label of the coin's site `13`,
  -- modulo `11`
  match env.linesOf schnorrDecl with
  | some L =>
      expectEq "lines_schnorr_by_the_schedule"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13,
          scheduledProof L ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ 5 7 13,
          (sessionOf L).map fun session => schnorrDraws session 13 9 1)
        (some [9, 8], some [9, 8], some [211])
  | none => expect "lines_schnorr_resolves" false "schnorrDecl failed to resolve"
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

  -- The depth-8 diamond of applications in one row, with its exact proof bytes: the challenge
  -- `c` is drawn at the sites `2612` and `2613`; each level applies the level below to its own
  -- result, so the eighth multiplies by `2^(2^8)`, which is `9` modulo `11`; and the response is
  -- `5 + (9 c mod 11) · 7`
  expect "lines_shapes_dagSchnorr" <|
    toyRow env.admittedDag dagSchnorrDecl
  match (Declaration.resolve deployEncoder env.admittedDag dagSchnorrDecl).toOption.join with
  | some dagLines =>
      expectEq "lines_shapes_dagSchnorr_proof"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) dagLines 7 13)
        (some [9, 3])
      expectEq "lines_shapes_dagSchnorr_by_the_schedule"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) dagLines 7 13,
          (scheduledChallenge dagLines ⟨[], ⟨2612⟩⟩ ⟨[], ⟨2613⟩⟩ 13 9).map fun c =>
            (c, [9, (5 + (powMod 2 (2 ^ 8) 11 * c % 11) * 7) % 11]))
        (some [9, 3], some (8, [9, 3]))
      expect "lines_shapes_dagSchnorr_all_8_changed_refused" <|
        (changedProofs 13 [9, 3]).all fun c =>
          linedRejects deployModel 512 schnorrInputs (fixedNonceSource 0) dagLines c.1 c.2
  | none =>
      expect "lines_shapes_dagSchnorr_resolves" false "dagSchnorrDecl failed to resolve"

  expect "lines_authored" <|
    toyRow env.admittedSuite authoredDecl

  -- Two blocks under an application: two rounds at the same sites under the blocks' frames,
  -- so the proof holds two commitments and two responses at one slot each. At the witness `4`
  -- and the statement `16`, the nonce is `10` in the first block and `6` in the second: the
  -- commitments `12` and `18`, the challenges `9` and `8`, the responses `2` and `5`, ten
  -- numbers with the nonces, the witness and the statement. A change of either unit of the
  -- second round is refused
  expect "lines_blocks_under_an_application" <|
    rowHolds deployModel 1024 schnorrInputs deployEncoder env.admittedSuite blocksAppliedDecl
      (noncesByBlock [10, 6]) (fixedNonceSource 0) 4 16
  match env.linesOf blocksAppliedDecl with
  | some blocksLines =>
      expectEq "lines_blocks_under_an_application_proof"
        (linedProve deployModel 1024 schnorrInputs (noncesByBlock [10, 6]) blocksLines 4 16)
        (some [12, 2, 18, 5])
      -- From the proof that the prover gives, whatever its units are: the second commitment
      -- and the second response each changed by one, and each replaced by the first round's
      expect "lines_blocks_second_round_changed_refused" <|
        match linedProve deployModel 1024 schnorrInputs (noncesByBlock [10, 6]) blocksLines 4 16 with
        | some [a, b, c, d] =>
            [[a, b, (c + 1) % 23, d], [a, b, c, (d + 1) % 11], [a, b, a, d], [a, b, c, b]].all
              fun changed =>
                linedRejects deployModel 1024 schnorrInputs (fixedNonceSource 0) blocksLines 16
                  changed
        | _ => false
  | none =>
      expect "lines_blocks_under_an_application_resolves" false "blocksAppliedDecl failed to resolve"

  -- A retry of four attempts whose abort reads the public coin, at the witness `10` and the
  -- statement `12`: the prover aborts where the challenge is `2`, which it is after the
  -- commitments of the nonces `6`, `5`, `8` and `9` (`18`, `9`, `3` and `6`); the nonce `4`
  -- (the commitment `16`, the challenge `7`, the response `8`) gives the proof `[16, 8]`, at
  -- whichever number it is asked. A source's nonce beyond its list is `0`, which gives another
  -- proof (`[1, 4]`). So the row `…_at_each_number` asks the proof `[16, 8]` against four
  -- sources, whose nonce `4` is at the number `0`, `1`, `2` and `3` after nonces that abort: a
  -- retry that tried a number out of this order, or skipped one, would ask a nonce beyond a
  -- list first and give the other proof at one of them. Against `6`, `5`, `8`, `9`, `4`,
  -- whose number `4` would give the proof, the prover stops `exhausted` at the retried
  -- attempt's occurrence: the retry has no fifth attempt, and the stop is the retry's and not
  -- a coin's draws run out. (The third nonce `8` is also the response's value; at this witness
  -- the nonces that abort are `5`, `6`, `8`, `9` and `10`, the witness.)
  expect "lines_abort_on_the_public_coin" <|
    rowHolds deployModel 512 schnorrInputs deployEncoder env.admittedSuite coinAbortDecl
      (noncesByAttempt [6, 5, 4]) (fixedNonceSource 0) 10 12
  match env.linesOf coinAbortDecl with
  | some coinAbortLines =>
      expectEq "lines_abort_on_the_public_coin_proof"
        (linedProve deployModel 512 schnorrInputs (noncesByAttempt [6, 5, 4]) coinAbortLines
          10 12)
        (some [16, 8])
      expectEq "lines_abort_on_the_public_coin_at_each_number"
        ([[4], [6, 4], [6, 5, 4], [6, 5, 8, 4]].map fun nonces =>
          (linedProve deployModel 512 schnorrInputs (noncesByAttempt nonces) coinAbortLines
              10 12,
            proverStop deployModel 512 schnorrInputs (noncesByAttempt nonces) coinAbortLines
              10 12))
        (List.replicate 4 (some [16, 8], none))
      expectEq "lines_abort_on_the_public_coin_exhausts"
        (linedProve deployModel 512 schnorrInputs (noncesByAttempt [6, 5, 8, 9, 4])
            coinAbortLines 10 12,
          proverStop deployModel 512 schnorrInputs (noncesByAttempt [6, 5, 8, 9, 4])
            coinAbortLines 10 12)
        (none, some (.declared .exhausted ⟨[], ⟨2809⟩⟩))
  | none =>
      expect "lines_abort_on_the_public_coin_resolves" false "coinAbortDecl failed to resolve"

  -- A control: a recovery that gives the statement's point, which is not this run's commitment
  -- (`2`, against the nonce `1`). The prover gives a proof (the challenge `10` and the
  -- response `5`), and the verifier, which recovers the point `13`, refuses it
  match env.linesOf otherRecoveryDecl with
  | some otherLines =>
      let proof := linedProve deployModel 512 schnorrInputs (fixedNonceSource 1) otherLines 7 13
      expectEq "lines_other_recovery_refuses_its_own_proof"
        (proof, proof.map fun units =>
          linedRejects deployModel 512 schnorrInputs (fixedNonceSource 0) otherLines 13 units)
        (some [10, 5], some true)
  | none =>
      expect "lines_other_recovery_resolves" false "otherRecoveryDecl failed to resolve"
  expect "lines_carried_row" <|
    toyRow env.admittedSuite schnorrCarriedDecl
  expect "lines_carried_row_alt" <|
    toyRowAt env.admittedSuite schnorrCarriedDecl 2 4

  match env.linesOf schnorrCarriedDecl with
  | some carriedLines =>
      expectEq "lines_carried_proof_len"
        ((linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) carriedLines 7 13).map List.length)
        (some 3)
      -- The commitment, the carried challenge and the response, each by the schedule written
      -- out: at the statement `4 = g^2` the challenge is `10` and the response `5 + 10 · 2`
      expectEq "lines_carried_proof_bytes_alt"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) carriedLines 2 4)
        (some [9, 10, 3])
      expectEq "lines_carried_by_the_schedule"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) carriedLines 2 4,
          (scheduledChallenge carriedLines ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ 4 9).map fun c =>
            [9, c, (5 + c * 2) % 11])
        (some [9, 10, 3], some [9, 10, 3])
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
      -- The proof holds the challenge and the response, and the commitment is recovered
      expectEq "lines_compact_by_the_schedule"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) compactLines 7 13,
          (scheduledChallenge compactLines ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ 13 9).map fun c =>
            [c, (5 + c * 7) % 11])
        (some [8, 6], some [8, 6])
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
      -- The attempt at `1` begins with the suite's state of the attempt's beginning: its
      -- challenge is drawn after the statement, the commitment at the site `412` and the label
      -- of the site `413`, as if the attempt at `0` had not run (the kernel's
      -- `retry_second_attempt_returns`)
      expectEq "lines_retried_by_the_schedule"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) retryLines 7 13,
          scheduledProof retryLines ⟨[], ⟨412⟩⟩ ⟨[], ⟨413⟩⟩ 5 7 13)
        (some [9, 4], some [9, 4])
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
