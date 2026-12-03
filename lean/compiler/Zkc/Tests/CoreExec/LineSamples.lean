import Zkc.Tests.CoreExec.LineHelpers

/-!
Native regression suite for derived samples under a scheme's lines: the exact proofs in a world
that gives no coin, the separation of statements and applications, and the recording sampler
verifying exact place encodings and operand sequences across loops, double applications, and
retried attempts.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-- The sampler with a record: answers a private coin as `Samples.onRole` does and records every
occurrence at which it was asked. -/
private def recordingSampler (sample : Samples deployModel) :
    Channel (RSig deployModel) (RSig deployModel) Stop (List Occurrence) where
  clause
    | .own (.coin law) [] at_ _ _ τ, seen =>
        match sample at_ law τ with
        | .ok v => .done (v, seen ++ [at_])
        | .error why => .halt why
    | op, seen => .call op fun reply => .done (reply, seen)

private def sampledAt (env : SuiteEnv) (declaration : Declaration) (witness statement : Nat) :
    Option (List Occurrence × Option (List Nat)) :=
  (env.linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins witness statement with
    | some d, some ins =>
        match (runProcess deployModel noCoins L.prover
            ((recordingSampler (d.sample deployModel L (hideAll deployModel L.prover ins))).run
              (L.provesUnder deployModel (hideAll deployModel L.prover ins)
                (L.proverLines deployModel .derived (hideAll deployModel L.prover ins))) [])
            512).1 with
        | .ended (.returned out) => some (out.2, unitsOf deployModel L out.1.2)
        | _ => none
    | _, _ => none

private def sampleOperands (at_ : Occurrence) : List Nat × Nat := (encodePlace at_, at_.attempt)

/-- **The sample of the nonce `⟨[], ⟨10⟩⟩` with the number of the draw that the declared sampler
is given at each call**: the record's draw for the coin, run over the sampler as its source as
`Lines.Derived.sample` runs it, with the numbers recorded; and the value. -/
private def sampleNumbers (env : SuiteEnv) (declaration : Declaration) (witness statement : Nat) :
    Option (List Nat × Nat) :=
  (env.linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins witness statement with
    | some d, some ins =>
        let at_ : Occurrence := ⟨[], ⟨10⟩⟩
        let mine := hideAll deployModel L.prover ins
        (d.sampled.find at_.slot dScalar).bind fun found =>
          let source := fun (state : Nat × List Nat) (count : Nat) =>
            (d.samplerAt deployModel L mine at_ state.1 count).map fun out =>
              (out.1, (out.2, state.2 ++ [state.1]))
          match Local.result (found.2.run deployModel (L.fnTable deployModel) source id
              (.declared .exhausted (at_.under (.line Lines.samples))) (0, [])) with
          | .ok out =>
              let sampled : Option Nat := (d.sample deployModel L mine at_ .scalar dScalar).toOption
              if sampled == some (out.1 : Nat) then some (out.2.2, (out.1 : Nat)) else none
          | .error _ => none
    | _, _ => none

/-- The first bytes that the fixtures' sampler gives the nonce `⟨[], ⟨10⟩⟩`, by the schedule
written out (`sampleByte`), draw after draw. -/
private def scheduledSampleBytes (env : SuiteEnv) (declaration : Declaration)
    (witness statement count : Nat) : Option (List Nat) :=
  (env.linesOf declaration).bind fun L =>
    (sessionOf L).map fun session =>
      (List.range count).map (sampleByte witness statement session (encodePlace ⟨[], ⟨10⟩⟩) 0)

def runLineSamplesSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  expect "lines_sampled_schnorr" <|
    sampledRow env schnorrSamplesDecl 7 13 [9, 8]
  -- By the schedule written out: the nonce is the sampler's first byte modulo `11`, and the
  -- challenge is drawn after the commitment that it gives
  expectEq "lines_sampled_schnorr_by_the_schedule"
    ((env.linesOf schnorrSamplesDecl).map fun L =>
      (linedProve deployModel 512 schnorrInputs noCoins L 7 13,
        (scheduledNonce L 7 13 ⟨[], ⟨10⟩⟩).bind fun nonce =>
          scheduledProof L ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ nonce 7 13))
    (some (some [9, 8], some [9, 8]))
  -- The other proofs with derived samples, by the schedule written out: under another
  -- application (another session); two applications, whose sites are under the application's
  -- key, the first response absorbed before the second round; two iterations, at the same sites,
  -- with the samples at two places; the retried attempt `1`, whose sample is given its number;
  -- and the scheme that recovers the commitment, whose proof is the challenge and the response
  let round := fun (through : List Key) (base : Nat) (place : Occurrence) =>
    ((⟨through, ⟨base + 2⟩⟩ : Site), (⟨through, ⟨base + 3⟩⟩ : Site),
      (⟨through, ⟨base + 6⟩⟩ : Site), place)
  let ranAndScheduled := fun (declaration : Declaration)
      (rounds : List (Site × Site × Site × Occurrence)) =>
    (env.linesOf declaration).map fun L =>
      (linedProve deployModel 512 schnorrInputs noCoins L 7 13, scheduledRounds L rounds 7 13)
  expectEq "lines_sampled_by_the_schedule"
    [ranAndScheduled schnorrSamplesAppDecl [round [] 10 ⟨[], ⟨10⟩⟩],
      ranAndScheduled doubleApplySamplesDecl [round [⟨740⟩] 710 ⟨[.application ⟨740⟩], ⟨710⟩⟩,
        round [⟨741⟩] 710 ⟨[.application ⟨741⟩], ⟨710⟩⟩],
      ranAndScheduled loopSchnorrSamplesDecl [round [] 810 ⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩,
        round [] 810 ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩],
      ranAndScheduled retrySchnorrDecl
        [(⟨[], ⟨412⟩⟩, ⟨[], ⟨413⟩⟩, ⟨[], ⟨420⟩⟩, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩)]]
    [some (some [13, 10], some [13, 10]), some (some [13, 7, 18, 3], some [13, 7, 18, 3]),
      some (some [13, 7, 6, 7], some [13, 7, 6, 7]), some (some [16, 5], some [16, 5])]
  expect "lines_sampled_schnorr_app" <|
    sampledRow env schnorrSamplesAppDecl 7 13 [13, 10]
  expect "lines_sampled_doubleApply" <|
    sampledRow env doubleApplySamplesDecl 7 13 [13, 7, 18, 3]
  expect "lines_sampled_loopSchnorr" <|
    sampledRow env loopSchnorrSamplesDecl 7 13 [13, 7, 6, 7]
  expect "lines_sampled_retrySchnorr" <|
    sampledRow env retrySchnorrDecl 7 13 [16, 5]
  expect "lines_sampled_fails" <|
    !sampledRow env schnorrSamplesDecl 7 13 [13, 10] &&
    !sampledRow env schnorrSamplesAppDecl 7 13 [9, 8]

  -- A sample whose first draw the decoder rejects: over the decoder that rejects a byte from
  -- `88` on, with the bound `4`, at the witness `5` and its statement `9` the sampler gives the
  -- byte `228` at the draw `0`, which is rejected, and `73` at the draw `1`, the nonce
  -- `73 mod 11 = 7`; the sampler is called with the numbers `0` and `1`. At the witness `0` it
  -- is called with `0` to `3`, and the byte `39` of the draw `3` is the nonce `6`.
  expectEq "lines_sample_first_draw_rejected"
    (scheduledSampleBytes env rejectingSamplesDecl 5 9 2,
      sampleNumbers env rejectingSamplesDecl 5 9)
    (some [228, 73], some ([0, 1], 7))
  expectEq "lines_sample_three_draws_rejected"
    (scheduledSampleBytes env rejectingSamplesDecl 0 1 4,
      sampleNumbers env rejectingSamplesDecl 0 1)
    (some [248, 93, 194, 39], some ([0, 1, 2, 3], 6))
  -- The proofs with those nonces: the commitments `g^7 = 13` and `g^6 = 18`, each accepted
  expectEq "lines_sampled_after_a_rejected_draw"
    ((env.linesOf rejectingSamplesDecl).map fun L =>
      ([(5, 9), (0, 1)].map fun input =>
        (linedProve deployModel 512 schnorrInputs noCoins L input.1 input.2).map fun proof =>
          (proof, linedVerify deployModel 512 schnorrInputs noCoins L input.2 proof)))
    (some [some ([13, 3], true), some ([18, 6], true)])
  -- The sample is bound to the statement and to the session: at one witness the commitment
  -- differs between two statements, and at one witness and statement between two applications
  expect "lines_sample_bound_to_statement_and_session" <|
    ((env.linesOf schnorrSamplesDecl).bind fun L =>
      (env.linesOf schnorrSamplesAppDecl).bind fun other =>
        match linedProve deployModel 512 schnorrInputs noCoins L 7 13,
            linedProve deployModel 512 schnorrInputs noCoins L 7 2,
            linedProve deployModel 512 schnorrInputs noCoins other 7 13 with
        | some proof, some atAnotherStatement, some underAnotherApplication =>
            some (proof.getD 0 0 != atAnotherStatement.getD 0 0 &&
              proof.getD 0 0 != underAnotherApplication.getD 0 0)
        | _, _, _ => none) == some true
  expect "lines_sampled_application_separates" <|
    refusedUnder env schnorrSamplesDecl schnorrSamplesAppDecl noCoins noCoins 7 13 &&
    refusedUnder env schnorrSamplesAppDecl schnorrSamplesDecl noCoins noCoins 7 13

  expect "lines_sampler_answers" <|
    (env.linesOf schnorrSamplesDecl).map
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) == some (some [9, 8]) &&
    (env.linesOf schnorrDecl).map
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) == some none

  expect "lines_sample_operands_loop" <|
    sampledAt env loopSchnorrSamplesDecl 7 13 ==
      some ([⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩], some [13, 7, 6, 7]) &&
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 1, 169, 6, 0, 170, 6], 0),
        (sampleDomainTag ++ [1, 1, 169, 6, 1, 170, 6], 0)] &&
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        (fun at_ => encodeSite at_.site) == [[0, 170, 6], [0, 170, 6]]

  expect "lines_sample_operands_doubleApply" <|
    sampledAt env doubleApplySamplesDecl 7 13 ==
      some ([⟨[.application ⟨740⟩], ⟨710⟩⟩, ⟨[.application ⟨741⟩], ⟨710⟩⟩],
        some [13, 7, 18, 3]) &&
    [(⟨[.application ⟨740⟩], ⟨710⟩⟩ : Occurrence), ⟨[.application ⟨741⟩], ⟨710⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 0, 228, 5, 198, 5], 0),
        (sampleDomainTag ++ [1, 0, 229, 5, 198, 5], 0)]

  expect "lines_sample_operands_retry" <|
    sampledAt env retrySchnorrDecl 7 13 ==
      some ([⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩], some [16, 5]) &&
    [(⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩ : Occurrence), ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 2, 153, 3, 0, 154, 3], 0),
        (sampleDomainTag ++ [1, 2, 153, 3, 1, 154, 3], 1)]

end Zkc.Core.Tests.CoreExec
