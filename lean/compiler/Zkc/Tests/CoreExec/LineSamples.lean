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

/-- **The sample of the nonce `⟨[], ⟨10⟩⟩` with the units that the declared sampler gives it**:
the sampler applied once, at the reach of the record's draw for the coin
(`Lines.Derived.samplerAt`), and the value that the sample reads from those units. -/
private def sampleUnits (env : SuiteEnv) (declaration : Declaration) (witness statement : Nat) :
    Option (List Nat × Nat) :=
  (env.linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins witness statement with
    | some d, some ins =>
        if unit : d.unitTy = .fin 256 then
          let at_ : Occurrence := ⟨[], ⟨10⟩⟩
          let mine := hideAll deployModel L.prover ins
          (d.sampled.find at_.slot dScalar).bind fun found =>
            match d.samplerAt deployModel L mine at_ (Draw.reach found.2),
              d.sample deployModel L mine at_ .scalar dScalar with
            | .ok units, .ok value =>
                some ((cast (by rw [unit]) units : List Nat), (value : Nat))
            | _, _ => none
        else none
    | _, _ => none

/-- The first bytes that the fixtures' sampler gives the nonce `⟨[], ⟨10⟩⟩`, by the schedule
written out (`sampleByte`), in their order. -/
private def scheduledSampleBytes (env : SuiteEnv) (declaration : Declaration)
    (witness statement count : Nat) : Option (List Nat) :=
  (env.linesOf declaration).bind fun L =>
    (sessionOf L).map fun session =>
      (List.range count).map (sampleByte witness statement session (encodePlace ⟨[], ⟨10⟩⟩) 0)

def runLineSamplesSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  expect "lines_sampled_schnorr" <|
    sampledRow env schnorrSamplesDecl 7 13 [13, 6]
  -- By the schedule written out: the nonce is the sampler's first byte modulo `11`, and the
  -- challenge is drawn after the commitment that it gives
  expectEq "lines_sampled_schnorr_by_the_schedule"
    ((env.linesOf schnorrSamplesDecl).map fun L =>
      (linedProve deployModel 512 schnorrInputs noCoins L 7 13,
        (scheduledNonce L 7 13 ⟨[], ⟨10⟩⟩).bind fun nonce =>
          scheduledProof L ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ nonce 7 13))
    (some (some [13, 6], some [13, 6]))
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
    [some (some [9, 9], some [9, 9]), some (some [4, 7, 6, 1], some [4, 7, 6, 1]),
      some (some [9, 9, 8, 1], some [9, 9, 8, 1]), some (some [6, 5], some [6, 5])]
  expect "lines_sampled_schnorr_app" <|
    sampledRow env schnorrSamplesAppDecl 7 13 [9, 9]
  expect "lines_sampled_doubleApply" <|
    sampledRow env doubleApplySamplesDecl 7 13 [4, 7, 6, 1]
  expect "lines_sampled_loopSchnorr" <|
    sampledRow env loopSchnorrSamplesDecl 7 13 [9, 9, 8, 1]
  expect "lines_sampled_retrySchnorr" <|
    sampledRow env retrySchnorrDecl 7 13 [6, 5]
  expect "lines_sampled_fails" <|
    !sampledRow env schnorrSamplesDecl 7 13 [9, 9] &&
    !sampledRow env schnorrSamplesAppDecl 7 13 [13, 6]

  -- A sample over the decoder that rejects a byte from `88` on, with the bound `4`: the sampler
  -- is applied once and gives the four bytes of the sample's reach, which are the bytes of the
  -- schedule written out, and the sample is the first of them below `88`, modulo `11`. At the
  -- witness `0` and its statement `1` the first byte is rejected and the second taken; at the
  -- witness `1` and its statement `2` three are rejected and the last that the bound allows is
  -- taken
  expectEq "lines_sample_units_are_the_schedule"
    ([(0, 1), (1, 2)].map fun input =>
      (sampleUnits env rejectingSamplesDecl input.1 input.2).map (·.1))
    ([(0, 1), (1, 2)].map fun input =>
      scheduledSampleBytes env rejectingSamplesDecl input.1 input.2 4)
  expectEq "lines_sample_first_unit_rejected"
    (sampleUnits env rejectingSamplesDecl 0 1)
    (some ([182, 27, 128, 229], 5))
  expectEq "lines_sample_three_units_rejected"
    (sampleUnits env rejectingSamplesDecl 1 2)
    (some ([249, 94, 195, 40], 7))
  -- The proofs with those nonces: the commitments `g^5 = 9` and `g^7 = 13`, each accepted
  expectEq "lines_sampled_after_a_rejected_unit"
    ((env.linesOf rejectingSamplesDecl).map fun L =>
      ([(0, 1), (1, 2)].map fun input =>
        (linedProve deployModel 512 schnorrInputs noCoins L input.1 input.2).map fun proof =>
          (proof, linedVerify deployModel 512 schnorrInputs noCoins L input.2 proof)))
    (some [some ([9, 5], true), some ([13, 9], true)])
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
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) == some (some [13, 6]) &&
    (env.linesOf schnorrDecl).map
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) == some none

  expect "lines_sample_operands_loop" <|
    sampledAt env loopSchnorrSamplesDecl 7 13 ==
      some ([⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩], some [9, 9, 8, 1]) &&
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 1, 169, 6, 0, 170, 6], 0),
        (sampleDomainTag ++ [1, 1, 169, 6, 1, 170, 6], 0)] &&
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        (fun at_ => encodeSite at_.site) == [[0, 170, 6], [0, 170, 6]]

  expect "lines_sample_operands_doubleApply" <|
    sampledAt env doubleApplySamplesDecl 7 13 ==
      some ([⟨[.application ⟨740⟩], ⟨710⟩⟩, ⟨[.application ⟨741⟩], ⟨710⟩⟩],
        some [4, 7, 6, 1]) &&
    [(⟨[.application ⟨740⟩], ⟨710⟩⟩ : Occurrence), ⟨[.application ⟨741⟩], ⟨710⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 0, 228, 5, 198, 5], 0),
        (sampleDomainTag ++ [1, 0, 229, 5, 198, 5], 0)]

  expect "lines_sample_operands_retry" <|
    sampledAt env retrySchnorrDecl 7 13 ==
      some ([⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩], some [6, 5]) &&
    [(⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩ : Occurrence), ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 2, 153, 3, 0, 154, 3], 0),
        (sampleDomainTag ++ [1, 2, 153, 3, 1, 154, 3], 1)]

end Zkc.Core.Tests.CoreExec
