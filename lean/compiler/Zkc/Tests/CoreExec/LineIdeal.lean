import Zkc.Tests.CoreExec.LineHelpers
import Zkc.Core.Scheme.LinesReplay

/-!
Native regression suite for schemes running in the asking world (`.asked idealServiceKey`),
verifying world-specific acceptance, unique responses, compact-recovery non-binding contrast,
explicit refusal stops, world queries across loops/multi-draw/retries, authored immunity, and
that the verifier's question at a draw is the transcript of everything that it has got: at
two rounds in a loop, at two applications and in a loop under an application, where the second
question has the first round's response; and at a commitment that a draw follows through a
choice, a guard, the end of an attempt and an application with its roles exchanged.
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
          (L.verifies deployModel (.asked idealServiceKey) (hideAll deployModel L.verifier ins)
            units) 512).2)
    | _, _ => none

private def loopChallenged (first second : Nat) : Source deployModel :=
  worldAt fun at_ =>
    if at_.key = ⟨813⟩ then
      (if at_.path.getLast? = some (.iteration ⟨809⟩ 0) then first else second)
    else 5

/-- The occurrence of the line's request for a coin at an occurrence: what the verifier asks the
service at, once a coin, and the prover hears at. -/
private def askedOf (at_ : Occurrence) : Occurrence :=
  Telling.askedAt Lines.tells at_

/-! ## Served: a service that answers from what a request carries -/

/-- What a request of the asked world carries, as numbers: the bytes of the session and the
transcript, each entry its units with the reach of the coin asked after them, where one was. -/
private abbrev Carried : Type := List Nat × List (List Nat × List Nat)

/-- The payload of a request, as numbers, where it is the session and a transcript of bytes. -/
private def readPayload :
    (ins : List (Ty DeployType)) → HList deployModel.Val ins → Option Carried
  | [.seq (.fin 256) none,
      .seq (.tuple (.cons (.seq (.fin 256) none) (.cons (.seq .nat none) .nil))) none],
    .cons session (.cons transcript .nil) =>
      some (session, transcript.map fun entry => (entry.1, entry.2.1))
  | _, _ => none

/-- **The verifier's run in which each request is answered by a service of what it carries**, to
a limit of steps: how it ended (none at the limit, or at an effect that it does not answer, a
request of another service among them), and each request with its occurrence, what it carried
and the answer. -/
private def runServed {B : Type} (service : Occurrence → Carried → Option (List Nat)) :
    Process (RSig deployModel) Stop B → Nat →
      Option (Except Stop B) × List (Occurrence × Carried × List Nat)
  | .done out, _ => (some (.ok out), [])
  | .halt why, _ => (some (.error why), [])
  | .call _ _, 0 => (none, [])
  | .call (.own (.request asked) _ at_ ins payload τ) k, n + 1 =>
      match (if asked = idealServiceKey then readPayload ins payload else none) with
      | none => (none, [])
      | some carried =>
          match service at_ carried, τ, k with
          | some units, .seq (.fin 256) (some _), k =>
              let rest := runServed service (k units) n
              (rest.1, (at_, carried, units) :: rest.2)
          | _, _, _ => (none, [])
  | .call (.give ..) k, n + 1 => runServed service (k ()) n
  | .call (.begin _) k, n + 1 => runServed service (k 0) n
  | .call (.settle _) k, n + 1 => runServed service (k ()) n
  | .call _ _, _ + 1 => (none, [])

/-- **The service that replays a transcript on the suite's members**: the core's
`Lines.Derived.replayed` at what a request carried, as numbers. The suite's `start` on the
bytes of the session, its `absorb` on each entry's units, its `squeeze` at the reach that the
entry records; the answer is the units of the last `squeeze`. -/
private def replayOnMembers (L : Lines deployVocab) (d : L.DerivedPart)
    (unit : d.unitTy = .fin 256) (carried : Carried) : Option (List Nat) :=
  let toUnits := fun (xs : List Nat) => (cast (by rw [unit]) xs : List (deployModel.Val d.unitTy))
  let ofUnits := fun (xs : List (deployModel.Val d.unitTy)) => (cast (by rw [unit]) xs : List Nat)
  (d.replayed deployModel L (carried.1 : List Nat)
    (carried.2.map fun entry => (toUnits entry.1, (entry.2, ())))).toOption.map fun out =>
    ofUnits out.2

/-- The verifier of a scheme in the asked world on a proof, served by `replayOnMembers`. -/
private def servedVerifier (env : SuiteEnv) (declaration : Declaration) (statement : Nat)
    (proof : List Nat) :
    Option (Option (Except Stop Unit) × List (Occurrence × Carried × List Nat)) :=
  (env.linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins 0 statement, asUnits deployModel L proof with
    | some d, some ins, some units =>
        if unit : d.unitTy = .fin 256 then
          let run := runServed (fun _ => replayOnMembers L d unit)
            ((L.verifies deployModel (.asked idealServiceKey) (hideAll deployModel L.verifier ins)
              units).map fun _ => ()) 512
          some run
        else none
    | _, _, _ => none

/-- How a served verifier ended: `none` where it returned, its stop where it stopped. -/
private def servedEnd {α : Type} : Option (Except Stop Unit) × α → Option (Option Stop)
  | (some (.ok ()), _) => some none
  | (some (.error why), _) => some (some why)
  | (none, _) => none

/-- The verifier of a scheme in the asked world on a proof, served by a world's answer to the
occurrence of each request, with what each request carried. -/
private def recordedVerifier (env : SuiteEnv) (declaration : Declaration)
    (answer : Occurrence → Option (List Nat)) (statement : Nat) (proof : List Nat) :
    Option (Option (Except Stop Unit) × List (Occurrence × Carried × List Nat)) :=
  (env.linesOf declaration).bind fun L =>
    match schnorrInputs L.entry.ins 0 statement, asUnits deployModel L proof with
    | some ins, some units =>
        some (runServed (fun at_ _ => answer at_)
          ((L.verifies deployModel (.asked idealServiceKey) (hideAll deployModel L.verifier ins)
            units).map fun _ => ()) 512)
    | _, _ => none

/-- The transcript of a statement and a view (`Lines.Derived.transcriptOf`), as numbers, where
the suite's unit is a byte. -/
private def transcriptNumbers (L : Lines deployVocab) (d : L.DerivedPart)
    (unit : d.unitTy = .fin 256) (statement : List ((τ : deployVocab.Ty) × deployModel.Val τ))
    (view : List (Lines.Seen deployModel)) : Option (List (List Nat × List Nat)) :=
  (d.transcriptOf deployModel L statement view).map fun transcript =>
    (transcript : List (List (deployModel.Val d.unitTy) × (List Nat × Unit))).map fun entry =>
      ((cast (by rw [unit]) entry.1 : List Nat), entry.2.1)

/-- **Whether the verifier's questions on a proof are the given ones, a request each, in
order**, where the verifier returns: each request of the run is of the fixtures' service
(`runServed`), at the occurrence of the line's request for the given coin, and carries the record's
session bytes and `Lines.Derived.transcriptOf` of the statement and of the given view, which is
what the verifier is to have got by then. The run is of the scheme's own verifier under its
lines; the coins' occurrences and the views are written by hand. -/
private def questionsAre (env : SuiteEnv) (declaration : Declaration)
    (answer : Occurrence → Option (List Nat)) (statement : Nat) (proof : List Nat)
    (expected : List (Occurrence × List (Lines.Seen deployModel))) : Bool :=
  match env.linesOf declaration with
  | some L =>
      match L.derived, schnorrInputs L.entry.ins 0 statement,
        recordedVerifier env declaration answer statement proof with
      | some d, some ins, some run =>
          if unit : d.unitTy = .fin 256 then
            let stated := statementValues deployModel L.verifier L.prover L.verifier
              (hideAll deployModel L.verifier ins)
            servedEnd run == some none &&
              (run.2.map fun asked => (asked.1, asked.2.1.1, some asked.2.1.2)) ==
                expected.map fun coin =>
                  (askedOf coin.1, d.session, transcriptNumbers L d unit stated coin.2)
          else false
      | _, _, _ => false
  | none => false

/-- The questions of the verifier of two Schnorr rounds on the proof `[9, 4, 18, 1]` (two
commitments, so that a line that took the first twice is told from one that took both), by
the occurrences of the two challenges and the sites of the first round's commitment, challenge
and response and of the second's commitment and challenge: the second view has the first
response. And the same with the second view without it. -/
private def twoRounds (first second : Occurrence) (commitment challenge response commitment'
    challenge' : Site) :
    List (Occurrence × List (Lines.Seen deployModel)) ×
      List (Occurrence × List (Lines.Seen deployModel)) :=
  let one : List (Lines.Seen deployModel) :=
    [.message commitment dPoint (9 : Nat), .coin challenge [1]]
  let two : List (Lines.Seen deployModel) :=
    [.message commitment' dPoint (18 : Nat), .coin challenge' [1]]
  ([(first, one), (second, one ++ [.message response dScalar (4 : Nat)] ++ two)],
    [(first, one), (second, one ++ two)])

/-- The one question of a verifier that gets the commitment `9` before its one draw, by the
coin's occurrence and the two sites: the commitment is in it. And the same without it. -/
private def oneRound (coin : Occurrence) (commitment challenge : Site) :
    List (Occurrence × List (Lines.Seen deployModel)) ×
      List (Occurrence × List (Lines.Seen deployModel)) :=
  ([(coin, [.message commitment dPoint (9 : Nat), .coin challenge [1]])],
    [(coin, [.coin challenge [1]])])

/-- A world that answers the prover's hearing of a request at an occurrence by the answer that
the service gave the verifier there, and the prover's nonce by `5`. -/
private def answered (record : List (Occurrence × Carried × List Nat)) : Source deployModel :=
  fun at_ τ =>
    match τ with
    | .nominal .scalar => some (5 : Nat)
    | .seq (.fin 256) (some _) => (record.find? (·.1 == at_)).map (·.2.2)
    | _ => none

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
        linedEnd deployModel 512 schnorrInputs noCoins L 13 [3, s]) == some none) == [6] &&
    -- In the derived world the proof `[3, s]` is accepted where the challenge that the schedule
    -- written out draws after the recovered commitment `g^s · 13^(-3)` is `3`
    (List.range 11).filter (fun s =>
      (env.linesOf schnorrCompactDecl).bind (fun L =>
        scheduledChallenge L ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ 13
          (powMod 2 s 23 * powMod 13 8 23 % 23)) == some 3) == [6]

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

  -- The verifier asks the service for the units of each coin, once, at the coin's occurrence
  -- under the telling line's key, and the prover hears it there
  expect "ideal_asks_the_service" <|
    verifierAsked env schnorrDecl (challenged 3) 13 [9, 4] ==
      some [(some idealServiceKey, askedOf ⟨[], ⟨13⟩⟩)] &&
    proverAsked env schnorrDecl (challenged 3) 7 13 ==
      some ([(none, ⟨[], ⟨10⟩⟩), (some idealServiceKey, askedOf ⟨[], ⟨13⟩⟩)], some [9, 4]) &&
    (env.linesOf schnorrDecl).bind (fun L =>
      (schnorrInputs L.entry.ins 0 13).bind fun ins =>
        (asUnits deployModel L [9, 4]).map fun units =>
          askedOfWorld (runProcess deployModel (challenged 3) L.verifier
            (L.verifies deployModel .derived (hideAll deployModel L.verifier ins) units)
            512).2) == some []

  -- what the verifier asks with is everything that it has got: the second question of two
  -- rounds has the first round's response, which is the last message of a loop's body before
  -- the next iteration's draw, and the last message inside an application before the draw of
  -- the next; the view without that response is not what is asked
  let byIteration := fun (at_ : Occurrence) =>
    some [if at_.path.getLast? = some (.iteration ⟨809⟩ 0) then 3 else 4]
  let loopRounds := twoRounds ⟨[.iteration ⟨809⟩ 0], ⟨813⟩⟩ ⟨[.iteration ⟨809⟩ 1], ⟨813⟩⟩
    ⟨[], ⟨812⟩⟩ ⟨[], ⟨813⟩⟩ ⟨[], ⟨816⟩⟩ ⟨[], ⟨812⟩⟩ ⟨[], ⟨813⟩⟩
  expect "ideal_question_has_the_last_message_of_a_loops_body" <|
    questionsAre env loopSchnorrDecl byIteration 13 [9, 4, 18, 1] loopRounds.1 &&
    !questionsAre env loopSchnorrDecl byIteration 13 [9, 4, 18, 1] loopRounds.2
  let appliedRounds := twoRounds ⟨[.application ⟨740⟩], ⟨713⟩⟩ ⟨[.application ⟨741⟩], ⟨713⟩⟩
    ⟨[⟨740⟩], ⟨712⟩⟩ ⟨[⟨740⟩], ⟨713⟩⟩ ⟨[⟨740⟩], ⟨716⟩⟩ ⟨[⟨741⟩], ⟨712⟩⟩ ⟨[⟨741⟩], ⟨713⟩⟩
  let byApplication := fun (at_ : Occurrence) =>
    some [if at_.path.getLast? = some (.application ⟨740⟩) then 3 else 4]
  expect "ideal_question_has_the_last_message_inside_an_application" <|
    questionsAre env doubleApplyDecl byApplication 13 [9, 4, 18, 1] appliedRounds.1 &&
    !questionsAre env doubleApplyDecl byApplication 13 [9, 4, 18, 1] appliedRounds.2
  -- the same loop under an application: the sites are through it
  let loopAppliedRounds := twoRounds
    ⟨[.application ⟨660⟩, .iteration ⟨809⟩ 0], ⟨813⟩⟩
    ⟨[.application ⟨660⟩, .iteration ⟨809⟩ 1], ⟨813⟩⟩
    ⟨[⟨660⟩], ⟨812⟩⟩ ⟨[⟨660⟩], ⟨813⟩⟩ ⟨[⟨660⟩], ⟨816⟩⟩ ⟨[⟨660⟩], ⟨812⟩⟩ ⟨[⟨660⟩], ⟨813⟩⟩
  expect "ideal_question_in_a_loop_under_an_application" <|
    questionsAre env loopAppliedDecl byIteration 13 [9, 4, 18, 1] loopAppliedRounds.1 &&
    !questionsAre env loopAppliedDecl byIteration 13 [9, 4, 18, 1] loopAppliedRounds.2
  -- a commitment that a draw follows through another construct of the shape is in that
  -- draw's question: a choice whose arm draws, a guard, the end of an attempt, and an
  -- application under which the drawing role is the verifier by the renaming alone
  let three := fun (_ : Occurrence) => some [3]
  let afterChoice := oneRound ⟨[], ⟨613⟩⟩ ⟨[], ⟨612⟩⟩ ⟨[], ⟨613⟩⟩
  expect "ideal_question_has_a_message_before_a_choice_that_draws" <|
    questionsAre env choiceAfterMessageDecl three 13 [9, 4] afterChoice.1 &&
    !questionsAre env choiceAfterMessageDecl three 13 [9, 4] afterChoice.2
  let afterGuard := oneRound ⟨[], ⟨633⟩⟩ ⟨[], ⟨632⟩⟩ ⟨[], ⟨633⟩⟩
  expect "ideal_question_has_a_message_before_a_guard" <|
    questionsAre env guardBetweenDecl three 13 [9, 4] afterGuard.1 &&
    !questionsAre env guardBetweenDecl three 13 [9, 4] afterGuard.2
  let afterAttempt := oneRound ⟨[], ⟨654⟩⟩ ⟨[], ⟨653⟩⟩ ⟨[], ⟨654⟩⟩
  expect "ideal_question_has_a_message_inside_an_attempt" <|
    questionsAre env attemptThenDrawDecl three 13 [9, 3] afterAttempt.1 &&
    !questionsAre env attemptThenDrawDecl three 13 [9, 3] afterAttempt.2
  let underSwap := oneRound ⟨[.application ⟨682⟩], ⟨673⟩⟩ ⟨[], ⟨672⟩⟩ ⟨[⟨682⟩], ⟨673⟩⟩
  expect "ideal_question_has_a_message_before_a_swapped_application" <|
    questionsAre env swapAfterMessageDecl three 13 [9, 4] underSwap.1 &&
    !questionsAre env swapAfterMessageDecl three 13 [9, 4] underSwap.2

  expect "ideal_in_a_loop" <|
    proverAsked env loopSchnorrDecl (loopChallenged 3 4) 7 13 ==
      some ([(none, ⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩),
          (some idealServiceKey, askedOf ⟨[.iteration ⟨809⟩ 0], ⟨813⟩⟩),
          (none, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩),
          (some idealServiceKey, askedOf ⟨[.iteration ⟨809⟩ 1], ⟨813⟩⟩)], some [9, 4, 9, 0]) &&
    idealEnd env loopSchnorrDecl (loopChallenged 3 4) 13 [9, 4, 9, 0] == some none &&
    idealEnd env loopSchnorrDecl (loopChallenged 3 5) 13 [9, 4, 9, 0] ==
      some (some (.declared .reject ⟨[.iteration ⟨809⟩ 1], ⟨821⟩⟩)) &&
    idealEnd env loopSchnorrDecl (loopChallenged 2 4) 13 [9, 4, 9, 0] ==
      some (some (.declared .reject ⟨[.iteration ⟨809⟩ 0], ⟨821⟩⟩)) &&
    proverAsked env multiDrawDecl
        (worldAt fun at_ => if at_.key = ⟨313⟩ then 3 else if at_.key = ⟨314⟩ then 4 else 5)
        7 13 ==
      some ([(none, ⟨[], ⟨310⟩⟩), (some idealServiceKey, askedOf ⟨[], ⟨313⟩⟩),
        (some idealServiceKey, askedOf ⟨[], ⟨314⟩⟩)], some [9, 10])

  expect "ideal_retried" <|
    proverAsked env retryPlainDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 7 13 ==
      some ([(none, ⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩), (some idealServiceKey, askedOf ⟨[], ⟨413⟩⟩),
          (none, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩), (some idealServiceKey, askedOf ⟨[], ⟨413⟩⟩)],
        some [9, 4]) &&
    -- With derived samples the nonce of the attempt `1` is `9` (the commitment `g^9 = 6` of
    -- `lines_sampled_retrySchnorr`), and the response under the challenge `3` is `9 + 3 · 7`
    proverAsked env retrySchnorrDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 7 13 ==
      some ([(some idealServiceKey, askedOf ⟨[], ⟨413⟩⟩),
        (some idealServiceKey, askedOf ⟨[], ⟨413⟩⟩)], some [6, 8]) &&
    idealEnd env retrySchnorrDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 13
      [6, 8] == some none

  expect "ideal_not_applied" <|
    (env.linesOf authoredDecl).map (fun L =>
      (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13,
        linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13
          (.asked idealServiceKey))) == some (some [9, 4], some [9, 4]) &&
    (env.linesOf schnorrIdealOnlyDecl).isNone &&
    -- The authored scheme computes its challenge itself: the suite's `start` on the statement's
    -- byte, its `absorb` of the commitment's byte, and the row `squeezeScalar`, which mixes
    -- `255` and the commitment in and takes the result modulo `11`: the challenge `3`
    (mixBytes (mixBytes (mixBytes 1 [13]) [9]) [255, 9] % 11, (5 + 3 * 7) % 11) == (3, 4)

  -- Two coins over the decoder that rejects a byte from `88` on, with the bound `4`: each coin
  -- asks the service once, for the four bytes of its reach. The world answers `200, 3, 0, 0` at
  -- the first coin, whose first byte the decoder rejects and whose second is the challenge `3`,
  -- and `4, 0, 0, 0` at the second, whose first byte is the challenge `4`
  let unitsOfCoins : Occurrence → Option (List Nat) := fun at_ =>
    if at_ = askedOf ⟨[], ⟨313⟩⟩ then some [200, 3, 0, 0]
    else if at_ = askedOf ⟨[], ⟨314⟩⟩ then some [4, 0, 0, 0]
    else none
  let twoCoins : Source deployModel := worldOfUnits fun at_ => (unitsOfCoins at_).getD [5]
  -- The prover hears the two answers at the two occurrences, and gives the proof of the
  -- challenges `3` and `4`: the response `5 + (3 + 4) · 7 = 10`
  expectEq "ideal_two_coins_asked"
    (proverAsked env rejectingMultiDrawDecl twoCoins 7 13)
    (some ([(none, ⟨[], ⟨310⟩⟩), (some idealServiceKey, askedOf ⟨[], ⟨313⟩⟩),
      (some idealServiceKey, askedOf ⟨[], ⟨314⟩⟩)], some [9, 10]))
  -- What each of the verifier's requests carries: the bytes of the session and the transcript,
  -- whose entries are the statement under its label, the commitment under the label of its
  -- site, and the label of each coin, each coin's with the reach that was asked of it
  match env.linesOf rejectingMultiDrawDecl with
  | some L =>
      let statement := (labelBytes (stmtLabel 0) ++ [13], ([] : List Nat))
      let commitment := (labelBytes (msgLabel ⟨[], ⟨312⟩⟩) ++ [9], ([] : List Nat))
      let firstLabel := labelBytes (drawLabel ⟨[], ⟨313⟩⟩)
      let secondLabel := labelBytes (drawLabel ⟨[], ⟨314⟩⟩)
      let session := (sessionOf L).getD []
      let recorded := recordedVerifier env rejectingMultiDrawDecl unitsOfCoins 13 [9, 10]
      expectEq "ideal_two_coins_questions"
        (recorded.map (·.2) : Option (List (Occurrence × Carried × List Nat))) (some [
          (askedOf ⟨[], ⟨313⟩⟩, (session, [statement, commitment, (firstLabel, [4])]),
            [200, 3, 0, 0]),
          (askedOf ⟨[], ⟨314⟩⟩,
            (session, [statement, commitment, (firstLabel, [4]), (secondLabel, [4])]),
            [4, 0, 0, 0])])
      expectEq "ideal_two_coins_accepted_in_its_world"
        (recorded.bind servedEnd) (some none)
      -- The two questions of that run are not the same
      expectEq "ideal_two_coins_questions_differ"
        (recorded.map fun run =>
          let questions := run.2.map (·.2.1)
          (questions.length, questions.eraseDups.length))
        (some (2, 2))
  | none => expect "rejecting_multi_draw_resolves" false "rejectingMultiDrawDecl failed to resolve"
  -- Refused in a world whose first byte at the first coin is `5`, which the decoder takes
  expectEq "ideal_two_coins_refused_in_another_world"
    (idealEnd env rejectingMultiDrawDecl
      (worldOfUnits fun at_ =>
        if at_ = askedOf ⟨[], ⟨313⟩⟩ then [5, 3, 0, 0] else (unitsOfCoins at_).getD [5])
      13 [9, 10])
    (some (some (.declared .reject ⟨[], ⟨323⟩⟩)))
  -- A world that answers fewer bytes than the coin's reach has no answer to the request
  expectEq "ideal_two_coins_short_answer"
    (idealEnd env rejectingMultiDrawDecl
      (worldOfUnits fun at_ =>
        if at_ = askedOf ⟨[], ⟨313⟩⟩ then [200, 3] else (unitsOfCoins at_).getD [5])
      13 [9, 10])
    none

  -- The service that replays each transcript on the suite's members gives the units that the
  -- derived world squeezes, the four bytes of each coin's reach at once: the bytes that the
  -- schedule written out draws, four after the first coin's label and four after the second's
  -- (the state after a coin is the state after its whole reach, whatever the decoder took);
  -- the verifier served by the replay accepts the derived world's proof, and the prover that
  -- hears the replay's answers gives it
  match env.linesOf rejectingMultiDrawDecl with
  | some L =>
      let derived := linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 6 18
      let served := derived.bind fun proof => servedVerifier env rejectingMultiDrawDecl 18 proof
      let scheduled := (sessionOf L).map fun session =>
        let first := scheduleDraws (· % 256)
          (scheduleCoin labelBytes
            (scheduleMessage labelBytes (scheduleStart labelBytes session [[18]]) ⟨[], ⟨312⟩⟩
              [9]) ⟨[], ⟨313⟩⟩) 4
        (first.1, (scheduleDraws (· % 256) (scheduleCoin labelBytes first.2 ⟨[], ⟨314⟩⟩) 4).1)
      expectEq "ideal_replay_draws"
        (served.map fun run => run.2.map fun request => (request.1, request.2.2))
        (scheduled.map fun units =>
          [(askedOf ⟨[], ⟨313⟩⟩, units.1), (askedOf ⟨[], ⟨314⟩⟩, units.2)])
      expectEq "ideal_replay_accepts_the_derived_proof"
        (served.bind servedEnd) (some none)
      -- The two questions of that run, of two coins with no message between, are not the same:
      -- the second has the first coin's label and reach before its own
      expectEq "ideal_replay_questions_differ"
        (served.map fun run =>
          let questions := run.2.map (·.2.1)
          (questions.length, questions.eraseDups.length))
        (some (2, 2))
      expectEq "ideal_replay_gives_the_derived_proof"
        (served.bind fun run =>
          linedProve deployModel 512 schnorrInputs (answered run.2) L 6 18
            (.asked idealServiceKey))
        derived
      expect "ideal_replay_derived_proof_exists" derived.isSome
  | none => expect "rejecting_multi_draw_resolves" false "rejectingMultiDrawDecl failed to resolve"

end Zkc.Core.Tests.CoreExec
