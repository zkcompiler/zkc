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
    | .own (.coin _) [] at_ _ _ τ, seen =>
        match sample at_ τ with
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

def runLineSamplesSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  expect "lines_sampled_schnorr" <|
    sampledRow env schnorrSamplesDecl 7 13 [8, 10]
  expect "lines_sampled_schnorr_app" <|
    sampledRow env schnorrSamplesAppDecl 7 13 [18, 2]
  expect "lines_sampled_doubleApply" <|
    sampledRow env doubleApplySamplesDecl 7 13 [3, 0, 4, 7]
  expect "lines_sampled_loopSchnorr" <|
    sampledRow env loopSchnorrSamplesDecl 7 13 [6, 8, 12, 5]
  expect "lines_sampled_retrySchnorr" <|
    sampledRow env retrySchnorrDecl 7 13 [9, 3]
  expect "lines_sampled_fails" <|
    !sampledRow env schnorrSamplesDecl 7 13 [18, 2] &&
    !sampledRow env schnorrSamplesAppDecl 7 13 [8, 10]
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
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) == some (some [8, 10]) &&
    (env.linesOf schnorrDecl).map
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) == some none

  expect "lines_sample_operands_loop" <|
    sampledAt env loopSchnorrSamplesDecl 7 13 ==
      some ([⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩], some [6, 8, 12, 5]) &&
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 1, 169, 6, 0, 170, 6], 0),
        (sampleDomainTag ++ [1, 1, 169, 6, 1, 170, 6], 0)] &&
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        (fun at_ => encodeSite at_.site) == [[0, 170, 6], [0, 170, 6]]

  expect "lines_sample_operands_doubleApply" <|
    sampledAt env doubleApplySamplesDecl 7 13 ==
      some ([⟨[.application ⟨740⟩], ⟨710⟩⟩, ⟨[.application ⟨741⟩], ⟨710⟩⟩],
        some [3, 0, 4, 7]) &&
    [(⟨[.application ⟨740⟩], ⟨710⟩⟩ : Occurrence), ⟨[.application ⟨741⟩], ⟨710⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 0, 228, 5, 198, 5], 0),
        (sampleDomainTag ++ [1, 0, 229, 5, 198, 5], 0)]

  expect "lines_sample_operands_retry" <|
    sampledAt env retrySchnorrDecl 7 13 ==
      some ([⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩], some [9, 3]) &&
    [(⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩ : Occurrence), ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩].map
        sampleOperands ==
      [(sampleDomainTag ++ [1, 2, 153, 3, 0, 154, 3], 0),
        (sampleDomainTag ++ [1, 2, 153, 3, 1, 154, 3], 1)]

end Zkc.Core.Tests.CoreExec
