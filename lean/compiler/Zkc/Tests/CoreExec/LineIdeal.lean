import Zkc.Tests.CoreExec.LineHelpers

/-!
Native regression suite for schemes running in the asking world (`.asked idealServiceKey`),
verifying world-specific acceptance, unique responses, compact-recovery non-binding contrast,
explicit refusal stops, world queries across loops/multi-draw/retries, and authored immunity.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

private def acceptedInItsWorldOnly (env : SuiteEnv) (declaration : Declaration)
    (witness statement : Nat) : Bool :=
  match env.linesOf declaration with
  | some L =>
      (List.range 11).all fun c =>
        match linedProve deployModel 512 schnorrInputs (challenged c) L witness statement
            (.asked idealServiceKey) with
        | some proof =>
            (List.range 11).all fun other =>
              linedVerify deployModel 512 schnorrInputs (challenged other) L statement proof
                (.asked idealServiceKey) == decide (other = c)
        | none => false
  | none => false

private def idealProof (env : SuiteEnv) (declaration : Declaration) (world : Source deployModel)
    (witness statement : Nat) : Option (List Nat) :=
  (env.linesOf declaration).bind fun L =>
    linedProve deployModel 512 schnorrInputs world L witness statement (.asked idealServiceKey)

private def idealEnd (env : SuiteEnv) (declaration : Declaration) (world : Source deployModel)
    (statement : Nat) (proof : List Nat) : Option (Option Stop) :=
  (env.linesOf declaration).bind fun L =>
    linedEnd deployModel 512 schnorrInputs world L statement proof (.asked idealServiceKey)

private def proverAsked (env : SuiteEnv) (declaration : Declaration) (world : Source deployModel)
    (witness statement : Nat) : Option (List (Option Key × Occurrence) × Option (List Nat)) :=
  (env.linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins witness statement).map fun ins =>
      let run := runProcess deployModel world L.prover
        (L.proves deployModel (.asked idealServiceKey) (hideAll deployModel L.prover ins)) 512
      (askedOfWorld run.2,
        match run.1 with
        | .ended (.returned out) => unitsOf deployModel L out.2
        | _ => none)

private def verifierAsked (env : SuiteEnv) (declaration : Declaration) (world : Source deployModel)
    (statement : Nat) (proof : List Nat) : Option (List (Option Key × Occurrence)) :=
  (env.linesOf declaration).bind fun L =>
    match schnorrInputs L.entry.ins 0 statement, asUnits deployModel L proof with
    | some ins, some units =>
        some (askedOfWorld (runProcess deployModel world L.verifier
          ((L.verifies deployModel (.asked idealServiceKey) (hideAll deployModel L.verifier ins)
            units).map fun out => (out, ())) 512).2)
    | _, _ => none

private def loopChallenged (first second : Nat) : Source deployModel :=
  worldAt fun at_ =>
    if at_.key = ⟨813⟩ then (if at_.path = [.iteration ⟨809⟩ 0] then first else second) else 5

def runLineIdealSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  expect "ideal_accepted_schnorr" <|
    acceptedInItsWorldOnly env schnorrDecl 7 13
  expect "ideal_accepted_schnorr_carried" <|
    acceptedInItsWorldOnly env schnorrCarriedDecl 7 13

  expect "ideal_proof_and_unique_response" <|
    idealProof env schnorrDecl (challenged 3) 7 13 == some [9, 4] &&
    idealProof env schnorrCarriedDecl (challenged 3) 7 13 == some [9, 3, 4] &&
    (List.range 11).filter (fun s =>
      idealEnd env schnorrDecl (challenged 3) 13 [9, s] == some none) == [4] &&
    (List.range 11).filter (fun s =>
      idealEnd env schnorrCarriedDecl (challenged 3) 13 [9, 3, s] == some none) == [4]

  expect "ideal_recovering_unbound" <|
    acceptedInItsWorldOnly env schnorrCompactDecl 7 13 &&
    idealProof env schnorrCompactDecl (challenged 3) 7 13 == some [3, 4] &&
    (List.range 11).filter (fun s =>
      idealEnd env schnorrCompactDecl (challenged 3) 13 [3, s] == some none) == List.range 11 &&
    (List.range 11).filter (fun s =>
      (env.linesOf schnorrCompactDecl).bind (fun L =>
        linedEnd deployModel 512 schnorrInputs noCoins L 13 [3, s]) == some none) == [2]

  expect "ideal_refusals" <|
    idealEnd env schnorrDecl (challenged 4) 13 [9, 4] ==
      some (some (.declared .reject ⟨[], ⟨21⟩⟩)) &&
    idealEnd env schnorrCarriedDecl (challenged 3) 13 [9, 4, 4] ==
      some (some (.declared .reject
        ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩)) &&
    idealEnd env schnorrCarriedDecl (challenged 4) 13 [9, 3, 4] ==
      some (some (.declared .reject
        ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩)) &&
    idealEnd env schnorrCompactDecl (challenged 4) 13 [3, 4] ==
      some (some (.declared .reject
        ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩))

  expect "ideal_asks_the_service" <|
    verifierAsked env schnorrDecl (challenged 3) 13 [9, 4] ==
      some [(some idealServiceKey, ⟨[], ⟨13⟩⟩)] &&
    proverAsked env schnorrDecl (challenged 3) 7 13 ==
      some ([(none, ⟨[], ⟨10⟩⟩), (some idealServiceKey, ⟨[], ⟨13⟩⟩)], some [9, 4]) &&
    (env.linesOf schnorrDecl).bind (fun L =>
      (schnorrInputs L.entry.ins 0 13).bind fun ins =>
        (asUnits deployModel L [9, 4]).map fun units =>
          askedOfWorld (runProcess deployModel (challenged 3) L.verifier
            ((L.verifies deployModel .derived (hideAll deployModel L.verifier ins) units).map
              fun out => (out, ())) 512).2) == some []

  expect "ideal_in_a_loop" <|
    proverAsked env loopSchnorrDecl (loopChallenged 3 4) 7 13 ==
      some ([(none, ⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩),
          (some idealServiceKey, ⟨[.iteration ⟨809⟩ 0], ⟨813⟩⟩),
          (none, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩),
          (some idealServiceKey, ⟨[.iteration ⟨809⟩ 1], ⟨813⟩⟩)], some [9, 4, 9, 0]) &&
    idealEnd env loopSchnorrDecl (loopChallenged 3 4) 13 [9, 4, 9, 0] == some none &&
    idealEnd env loopSchnorrDecl (loopChallenged 3 5) 13 [9, 4, 9, 0] ==
      some (some (.declared .reject ⟨[.iteration ⟨809⟩ 1], ⟨821⟩⟩)) &&
    idealEnd env loopSchnorrDecl (loopChallenged 2 4) 13 [9, 4, 9, 0] ==
      some (some (.declared .reject ⟨[.iteration ⟨809⟩ 0], ⟨821⟩⟩)) &&
    proverAsked env multiDrawDecl
        (worldAt fun at_ => if at_.key = ⟨313⟩ then 3 else if at_.key = ⟨314⟩ then 4 else 5)
        7 13 ==
      some ([(none, ⟨[], ⟨310⟩⟩), (some idealServiceKey, ⟨[], ⟨313⟩⟩),
        (some idealServiceKey, ⟨[], ⟨314⟩⟩)], some [9, 10])

  expect "ideal_retried" <|
    proverAsked env retryPlainDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 7 13 ==
      some ([(none, ⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩), (some idealServiceKey, ⟨[], ⟨413⟩⟩),
          (none, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩), (some idealServiceKey, ⟨[], ⟨413⟩⟩)],
        some [9, 4]) &&
    proverAsked env retrySchnorrDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 7 13 ==
      some ([(some idealServiceKey, ⟨[], ⟨413⟩⟩), (some idealServiceKey, ⟨[], ⟨413⟩⟩)],
        some [9, 4]) &&
    idealEnd env retrySchnorrDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 13
      [9, 4] == some none

  expect "ideal_not_applied" <|
    (env.linesOf authoredDecl).map (fun L =>
      (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13,
        linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13
          (.asked idealServiceKey))) == some (some [9, 9], some [9, 9]) &&
    (env.linesOf schnorrIdealOnlyDecl).isNone &&
    (deployIdeal deployEncoder idealServiceKey env.admittedSuite schnorrIdealOnlyDecl).toOption.isSome

end Zkc.Core.Tests.CoreExec
