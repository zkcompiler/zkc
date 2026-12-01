import Zkc.Tests.Core.Deployment.LineSamples

/-!
A scheme in the world that asks a service for its public coins.

The world of these tests answers a coin and a request of the fixtures' scalar type by a
function of the occurrence. There the verifier's public coin is a request to a
service, so the proof is made for the challenge that the world gives: for each of the eleven
challenges the prover's proof is accepted in that world and in no other, at a witness that is
not `0`, so that the refusal is the verifier's equation; where the layout carries the coin the
refusal is the comparison of the carried coin with the answer, at its named stop. Where the
layout recovers the commitment the comparison is all that refuses: the world answers at the
occurrence whatever was recovered, so every response is accepted with the world's challenge
(`ideal_recovering_unbound`). The layers'
ideal deployment (`deployIdeal`) asks the service with the transcript's path as an operand,
which the telling line's request does not carry yet, so no row compares the two.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- A world that answers a coin or a request of the scalar type by a function of its
occurrence. -/
def worldAt (answer : Occurrence → Nat) : Source deployModel := fun at_ τ =>
  match τ with
  | .nominal .scalar => some ((answer at_ % 11 : Nat))
  | _ => none

/-- The world of the Schnorr fixtures in which the service answers `c` at the verifier's coin
(the key `13`) and the prover's nonce is `5`. -/
def challenged (c : Nat) : Source deployModel :=
  worldAt fun at_ => if at_.key = ⟨13⟩ then c else 5

/-- For each of the eleven challenges, the prover in the asking world returns a proof in the
world that gives it, and the verifier in the asking world accepts that proof in that world and
in no other. -/
def acceptedInItsWorldOnly (declaration : Declaration) (witness statement : Nat) : Bool :=
  match linesOf declaration with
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

/-- The proof in the asking world in a world, and how the verifier in the asking world ends
on a proof in a world. -/
def idealProof (declaration : Declaration) (world : Source deployModel)
    (witness statement : Nat) : Option (List Nat) :=
  (linesOf declaration).bind fun L =>
    linedProve deployModel 512 schnorrInputs world L witness statement (.asked idealServiceKey)

def idealEnd (declaration : Declaration) (world : Source deployModel) (statement : Nat)
    (proof : List Nat) : Option (Option Stop) :=
  (linesOf declaration).bind fun L =>
    linedEnd deployModel 512 schnorrInputs world L statement proof (.asked idealServiceKey)

/-- **The proof is for the challenge that the world gives**: the Schnorr scheme read as it
comes and with its challenge carried, at the witness `7`. At the challenge `3` the response is
`5 + 7 · 3 = 4`, and in the world of that challenge no other response is accepted: the
commitment is in the proof, and the verifier's equation holds for one response. -/
theorem ideal_accepted_in_its_world :
    acceptedInItsWorldOnly schnorrDecl 7 13 = true ∧
    acceptedInItsWorldOnly schnorrCarriedDecl 7 13 = true ∧
    idealProof schnorrDecl (challenged 3) 7 13 = some [9, 4] ∧
    idealProof schnorrCarriedDecl (challenged 3) 7 13 = some [9, 3, 4] ∧
    (List.range 11).filter (fun s =>
      idealEnd schnorrDecl (challenged 3) 13 [9, s] == some none) = [4] ∧
    (List.range 11).filter (fun s =>
      idealEnd schnorrCarriedDecl (challenged 3) 13 [9, 3, s] == some none) = [4] := by
  decide +kernel

/-- **What the line does not bind, where the layout recovers a message.** The verifier
recovers the commitment from the statement, the carried challenge and the response, so its
equation holds for every response; what binds the response under the scheme's own transcript
is that the challenge is derived from the recovered commitment, and there one response is
accepted for a carried challenge (`2` for the challenge `3`, in a world that gives no
challenge). In the asking world the service is asked at the occurrence alone, whatever was
recovered: the proof made in a world is accepted in that world and in no other by the
comparison of the carried challenge, and with that challenge every one of the eleven responses
is accepted. So the verifier in the asking world is no sound verifier of such a scheme until the
request carries what was sent. -/
theorem ideal_recovering_unbound :
    acceptedInItsWorldOnly schnorrCompactDecl 7 13 = true ∧
    idealProof schnorrCompactDecl (challenged 3) 7 13 = some [3, 4] ∧
    (List.range 11).filter (fun s =>
      idealEnd schnorrCompactDecl (challenged 3) 13 [3, s] == some none) = List.range 11 ∧
    (List.range 11).filter (fun s =>
      (linesOf schnorrCompactDecl).bind (fun L =>
        linedEnd deployModel 512 schnorrInputs noCoins L 13 [3, s]) == some none) = [2] := by
  decide +kernel

/-- **What refuses.** In a world that gives another challenge the verifier of the scheme read
as it comes stops at its own equation (the guard `21` of the protocol). Where the challenge is
carried, the answer of the world is told to the transport and compared with the carried one:
a carried challenge that is not the world's is refused at the told occurrence under the
transport's key, in the world of the proof with the carried unit changed (the layout read as
it comes) and in another world with the proof as it is (both layouts). -/
theorem ideal_refusals :
    idealEnd schnorrDecl (challenged 4) 13 [9, 4] =
      some (some (.declared .reject ⟨[], ⟨21⟩⟩)) ∧
    idealEnd schnorrCarriedDecl (challenged 3) 13 [9, 4, 4] =
      some (some (.declared .reject
        ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩)) ∧
    idealEnd schnorrCarriedDecl (challenged 4) 13 [9, 3, 4] =
      some (some (.declared .reject
        ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩)) ∧
    idealEnd schnorrCompactDecl (challenged 4) 13 [3, 4] =
      some (some (.declared .reject
        ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩)) := by
  decide +kernel

/-- What a role in the asking world asked of the world along a run: for each coin or request
that it owned or heard, the service where it is a request, and its occurrence. -/
def askedOfWorld (record : List (Happened deployModel)) : List (Option Key × Occurrence) :=
  record.filterMap fun
    | .owned _ (.request service) at_ _ _ => some (some service, at_)
    | .owned _ (.coin _) at_ _ _ => some (none, at_)
    | .heard _ (.request service) _ at_ _ _ => some (some service, at_)
    | .heard _ (.coin _) _ at_ _ _ => some (none, at_)
    | _ => none

/-- What the prover in the asking world asked of the world, with its proof. -/
def proverAsked (declaration : Declaration) (world : Source deployModel)
    (witness statement : Nat) : Option (List (Option Key × Occurrence) × Option (List Nat)) :=
  (linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins witness statement).map fun ins =>
      let run := runProcess deployModel world L.prover
        (L.proves deployModel (.asked idealServiceKey) (hideAll deployModel L.prover ins)) 512
      (askedOfWorld run.2,
        match run.1 with
        | .ended (.returned out) => unitsOf deployModel L out.2
        | _ => none)

/-- What the verifier in the asking world asked of the world on a proof. -/
def verifierAsked (declaration : Declaration) (world : Source deployModel) (statement : Nat)
    (proof : List Nat) : Option (List (Option Key × Occurrence)) :=
  (linesOf declaration).bind fun L =>
    match schnorrInputs L.entry.ins 0 statement, asUnits deployModel L proof with
    | some ins, some units =>
        some (askedOfWorld (runProcess deployModel world L.verifier
          ((L.verifies deployModel (.asked idealServiceKey) (hideAll deployModel L.verifier ins)
            units).map fun out => (out, ())) 512).2)
    | _, _ => none

/-- **The roles ask the service.** The verifier asks nothing but its request, at the coin's
occurrence; the prover asks its nonce as a coin and hears the request at the same occurrence.
Without the line the verifier asks the world nothing. -/
theorem ideal_asks_the_service :
    verifierAsked schnorrDecl (challenged 3) 13 [9, 4] =
      some [(some idealServiceKey, ⟨[], ⟨13⟩⟩)] ∧
    proverAsked schnorrDecl (challenged 3) 7 13 =
      some ([(none, ⟨[], ⟨10⟩⟩), (some idealServiceKey, ⟨[], ⟨13⟩⟩)], some [9, 4]) ∧
    (linesOf schnorrDecl).bind (fun L =>
      (schnorrInputs L.entry.ins 0 13).bind fun ins =>
        (asUnits deployModel L [9, 4]).map fun units =>
          askedOfWorld (runProcess deployModel (challenged 3) L.verifier
            ((L.verifies deployModel .derived (hideAll deployModel L.verifier ins) units).map
              fun out => (out, ())) 512).2) = some [] := by
  decide +kernel

/-- The world of the looped scheme in which the service answers `first` at the coin of the
iteration `0` and `second` at that of the iteration `1`. -/
def loopChallenged (first second : Nat) : Source deployModel :=
  worldAt fun at_ =>
    if at_.key = ⟨813⟩ then (if at_.path = [.iteration ⟨809⟩ 0] then first else second) else 5

/-- **In a loop the request is at the coin's occurrence, which holds the iteration**: the
prover hears two requests, one an iteration; its proof is accepted in its world; and in a world
that differs at one iteration the verifier stops at the equation of that iteration. With two
coins in a row the prover hears two requests at their two occurrences. -/
theorem ideal_in_a_loop :
    proverAsked loopSchnorrDecl (loopChallenged 3 4) 7 13 =
      some ([(none, ⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩),
          (some idealServiceKey, ⟨[.iteration ⟨809⟩ 0], ⟨813⟩⟩),
          (none, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩),
          (some idealServiceKey, ⟨[.iteration ⟨809⟩ 1], ⟨813⟩⟩)], some [9, 4, 9, 0]) ∧
    idealEnd loopSchnorrDecl (loopChallenged 3 4) 13 [9, 4, 9, 0] = some none ∧
    idealEnd loopSchnorrDecl (loopChallenged 3 5) 13 [9, 4, 9, 0] =
      some (some (.declared .reject ⟨[.iteration ⟨809⟩ 1], ⟨821⟩⟩)) ∧
    idealEnd loopSchnorrDecl (loopChallenged 2 4) 13 [9, 4, 9, 0] =
      some (some (.declared .reject ⟨[.iteration ⟨809⟩ 0], ⟨821⟩⟩)) ∧
    proverAsked multiDrawDecl
        (worldAt fun at_ => if at_.key = ⟨313⟩ then 3 else if at_.key = ⟨314⟩ then 4 else 5)
        7 13 =
      some ([(none, ⟨[], ⟨310⟩⟩), (some idealServiceKey, ⟨[], ⟨313⟩⟩),
        (some idealServiceKey, ⟨[], ⟨314⟩⟩)], some [9, 10]) := by
  decide +kernel

/-- **A retried attempt asks the service at one occurrence in every attempt.** The nonce of
each attempt is asked under the attempt's frame, the request is not: the request carries no
operand, so the world gives one challenge at the site whatever the attempt sent. With the
samples derived the prover asks the world for nothing but the request. -/
theorem ideal_retried :
    proverAsked retryPlainDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 7 13 =
      some ([(none, ⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩), (some idealServiceKey, ⟨[], ⟨413⟩⟩),
          (none, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩), (some idealServiceKey, ⟨[], ⟨413⟩⟩)],
        some [9, 4]) ∧
    proverAsked retrySchnorrDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 7 13 =
      some ([(some idealServiceKey, ⟨[], ⟨413⟩⟩), (some idealServiceKey, ⟨[], ⟨413⟩⟩)],
        some [9, 4]) ∧
    idealEnd retrySchnorrDecl (worldAt fun at_ => if at_.key = ⟨413⟩ then 3 else 5) 13
      [9, 4] = some none := by
  decide +kernel

/-- **Where the world does not matter.** An authored scheme has no telling line in either world
(the resolution refuses an authored scheme with a coin that a role hears, so there is none to
tell): its prover gives one proof in both. The conjunct shows no more than that the proof is
one: it would hold with the asking line put above an authored scheme too, which has no coin
for the line to take. A declaration whose suite has no start and no
absorption, which the layers' ideal deployment takes, is refused by the resolution and has no
lines. -/
theorem ideal_not_applied :
    (linesOf authoredDecl).map (fun L =>
      (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13,
        linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13
          (.asked idealServiceKey))) = some (some [9, 9], some [9, 9]) ∧
    (linesOf schnorrIdealOnlyDecl).isNone = true ∧
    (deployIdeal deployEncoder idealServiceKey admittedSuite schnorrIdealOnlyDecl).toOption.isSome
      = true := by
  decide +kernel

/-- The lines of the Schnorr scheme. -/
def schnorrLines : Lines deployVocab := (linesOf schnorrDecl).get (by decide +kernel)

/-- The statements at the lines of the Schnorr scheme, in the world that asks a service: each
role under its side of the scheme's lines, made from its part of the input, is a projection of
the protocol under the lines. -/
example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_prover_projects deployModel (.asked idealServiceKey) values

example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_verifier_projects deployModel (.asked idealServiceKey) values

/-- And in the world that derives. -/
example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_prover_projects deployModel .derived values

example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_verifier_projects deployModel .derived values

end Zkc.Core.Tests.Deployment
