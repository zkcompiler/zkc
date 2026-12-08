import Zkc.Tests.CoreExec.Fixtures
import Zkc.Core.Scheme.LinesServed

/-!
Computable helpers for the rows of a scheme as its lines: the prover's proof and the verifier's
verdict, eight changes of a proof (`changedProofs`), the rows with derived samples, the worlds
that answer a service, and the verifier's stop.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

section
variable {V : Vocabulary} (M : Model V) (limit : Nat)
  (inputs : (ins : List (LTy V)) → Nat → Nat → Option (HList (LVal M) ins))

/-- Numbers as the units of a proof. -/
def asUnits (L : Lines V) (proof : List Nat) : Option (List (M.Val L.unitTy)) :=
  if byte : L.unitTy = .fin 256 then some (cast (by rw [byte]) proof) else none

/-- The proof that the prover under its lines gives, in a world: where none is named, the one
in which the scheme derives its coins. -/
def linedProve (source : Source M) (L : Lines V) (witness statement : Nat)
    (world : Challenge := .derived) : Option (List Nat) :=
  (inputs L.entry.ins witness statement).bind fun ins =>
    match (runProcess M source L.prover (L.provesServed M world (hideAll M L.prover ins)) limit).1 with
    | .ended (.returned out) => unitsOf M L out.2
    | _ => none

/-- The stop of the prover under its lines, where it stops: the reason and the occurrence. A
stop `exhausted` at the occurrence of a retried attempt is the retry's, every attempt having
aborted; one at a coin under a line's frame is a coin's draws run out. -/
def proverStop (source : Source M) (L : Lines V) (witness statement : Nat) : Option Stop :=
  (inputs L.entry.ins witness statement).bind fun ins =>
    match (runProcess M source L.prover (L.provesServed M .derived (hideAll M L.prover ins)) limit).1 with
    | .ended (.stopped why) => some why
    | _ => none

/-- How the verifier under its lines ends on a proof: `none` where it returns, its stop where
it stops. -/
def linedEnd (source : Source M) (L : Lines V) (statement : Nat) (proof : List Nat)
    (world : Challenge := .derived) : Option (Option Stop) :=
  match inputs L.entry.ins 0 statement, asUnits M L proof with
  | some ins, some units =>
      match (runProcess M source L.verifier
          (L.verifiesServed M world (hideAll M L.verifier ins) units) limit).1 with
      | .ended (.returned _) => some none
      | .ended (.stopped why) => some (some why)
      | _ => none
  | _, _ => none

/-- Whether the verifier under its lines returns. -/
def linedVerify (source : Source M) (L : Lines V) (statement : Nat) (proof : List Nat)
    (world : Challenge := .derived) : Bool :=
  linedEnd M limit inputs source L statement proof world == some none

/-- **Whether the verifier under its lines refuses**: it stops with the reason `reject`. A
verifier that stops `undefined`, that does not end within the limit, or whose inputs or units
are not formed, has not refused. -/
def linedRejects (source : Source M) (L : Lines V) (statement : Nat) (proof : List Nat)
    (world : Challenge := .derived) : Bool :=
  match linedEnd M limit inputs source L statement proof world with
  | some (some (.declared .reject _)) => true
  | _ => false

/-- Eight changes of a proof at its statement: a unit appended, cut to its first unit, its
second unit changed, its first changed, its second out of range, and the proof at the three
statements after its own. -/
def changedProofs (statement : Nat) (proof : List Nat) : List (Nat × List Nat) :=
  let first := proof.getD 0 0
  let second := proof.getD 1 0
  [(statement, proof ++ [0]), (statement, proof.take 1),
    (statement, first :: (second + 1) % 11 :: proof.drop 2),
    (statement, (first + 1) % 23 :: proof.drop 1), (statement, first :: 11 :: proof.drop 2),
    ((statement + 1) % 23, proof), ((statement + 2) % 23, proof),
    ((statement + 3) % 23, proof)]

/-- **One row.** The lines exist; the verifier under its lines accepts the proof that the
prover under its lines gives; and of eight changes of that proof and of its statement
(`changedProofs`) the verifier refuses at least five. Over the fixtures' field of eleven
elements a changed proof is accepted now and then, so the row does not ask that each is
refused; a branch that must refuse has a row of its own. -/
def rowHolds (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (proving checking : Source M) (witness statement : Nat) : Bool :=
  match Declaration.resolve enc a declaration with
  | .ok (some L) =>
      match linedProve M limit inputs proving L witness statement with
      | some proof =>
          linedVerify M limit inputs checking L statement proof &&
          decide (5 ≤ (changedProofs statement proof).countP fun c =>
            linedRejects M limit inputs checking L c.1 c.2)
      | none => false
  | _ => false

end

/-- A row of the fixtures' first vocabulary, at a witness and its statement. -/
abbrev toyRowAt (a : Admitted deployVocab) (declaration : Declaration)
    (witness statement : Nat) : Bool :=
  rowHolds deployModel 512 schnorrInputs deployEncoder a declaration (fixedNonceSource 5)
    (fixedNonceSource 0) witness statement

/-- A row at the witness `7` and its statement `13`. -/
abbrev toyRow (a : Admitted deployVocab) (declaration : Declaration) : Bool :=
  toyRowAt a declaration 7 13

/-- A world that gives no coin. -/
def noCoins : Source deployModel := fun _ _ => none

/-- The inputs of the second vocabulary's protocol. -/
def twoLawInputs (ins : List (LTy twoLawVocab)) (witness statement : Nat) :
    Option (HList (LVal twoLawModel) ins) :=
  match ins with
  | [⟨.fin 11, [0]⟩, ⟨.fin 11, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) .nil))
  | _ => none

/-- A world that answers by a function of the occurrence: a coin of the scalar type by the
number modulo `11`, and a request for the units of a draw of one byte by the number modulo
`256`. -/
def worldAt (answer : Occurrence → Nat) : Source deployModel := fun at_ τ =>
  match τ with
  | .nominal .scalar => some ((answer at_ % 11 : Nat))
  | .seq (.fin 256) (some 1) => some [answer at_ % 256]
  | _ => none

/-- A world that answers by units, a function of the occurrence: a request for bytes by the
units where they are as many as it asks for, each modulo `256`, and a coin of the scalar type by
the first of them modulo `11`. -/
def worldOfUnits (answer : Occurrence → List Nat) : Source deployModel := fun at_ τ =>
  match τ with
  | .nominal .scalar => (answer at_).head?.map fun first => (first % 11 : Nat)
  | .seq (.fin 256) (some count) =>
      if (answer at_).length = count then some ((answer at_).map (· % 256)) else none
  | _ => none

/-- The world of the Schnorr fixtures in which the service answers the byte `c` at each draw
of the verifier's coin (the key `13`), which the suite's decoder makes the scalar `c` where
`c < 11`, and the prover's nonce is `5`. -/
def challenged (c : Nat) : Source deployModel :=
  worldAt fun at_ => if at_.key = ⟨13⟩ then c else 5

/-- What a role in the asking world asked of the world along a run: for each coin or request
that it owned or heard, the service where it is a request, and its occurrence. -/
def askedOfWorld (record : List (Happened deployModel)) : List (Option Key × Occurrence) :=
  record.filterMap fun
    | .owned _ (.request service) at_ _ _ => some (some service, at_)
    | .owned _ (.coin _) at_ _ _ => some (none, at_)
    | .heard _ (.request service) _ at_ _ _ => some (some service, at_)
    | .heard _ (.coin _) _ at_ _ _ => some (none, at_)
    | _ => none

/-- **The run of the prover under its lines, as the world sees it**: the occurrences of the
coins and requests that it asks of the world, in order, the proof where it returns, and the
stop where it stops. A retry that tries a number twice, skips one, tries them in another order
or frames a coin at another site asks other occurrences. -/
def proverRecord (source : Source deployModel) (L : Lines deployVocab) (witness statement : Nat) :
    Option (List (Option Key × Occurrence) × Option (List Nat) × Option Stop) :=
  (schnorrInputs L.entry.ins witness statement).map fun ins =>
    let run := runProcess deployModel source L.prover
      (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512
    (askedOfWorld run.2,
      match run.1 with
      | .ended (.returned out) => (unitsOf deployModel L out.2, none)
      | .ended (.stopped why) => (none, some why)
      | _ => (none, none))

/-- **One row where the samples are derived**, in a world that gives no coin: the prover under
its lines gives `proof`, the verifier under its lines accepts it, and refuses every one of its
eight changes (`changedProofs`). -/
def sampledRow (env : SuiteEnv) (declaration : Declaration) (witness statement : Nat)
    (proof : List Nat) : Bool :=
  match env.linesOf declaration with
  | some L =>
      linedProve deployModel 512 schnorrInputs noCoins L witness statement == some proof &&
      linedVerify deployModel 512 schnorrInputs noCoins L statement proof &&
      (changedProofs statement proof).all fun c =>
        linedRejects deployModel 512 schnorrInputs noCoins L c.1 c.2
  | none => false

/-- **A proof of one scheme is refused by another**: the proof that the prover under the lines
of `mine` gives is accepted by the verifier of `mine` and refused by the verifier under the
lines of `other`, at the same statement. -/
def refusedUnder (env : SuiteEnv) (mine other : Declaration) (proving checking : Source deployModel)
    (witness statement : Nat) : Bool :=
  match env.linesOf mine, env.linesOf other with
  | some L, some L' =>
      match linedProve deployModel 512 schnorrInputs proving L witness statement with
      | some proof =>
          linedVerify deployModel 512 schnorrInputs checking L statement proof &&
          linedRejects deployModel 512 schnorrInputs checking L' statement proof
      | none => false
  | _, _ => false

/-- **The challenge depends on the statement**, on the Schnorr fixtures, in a world, at a
witness `w` and its statement `y = g^w`. The honest proof `[A, z]` verifies at `y`. The
challenge `c` is read off it, and for every other response `z'` the proof `[A, z']`, with the
same commitment, is given at the statement `(g^z' · A⁻¹)^(1/c)`, at which it verifies under the
challenge `c`. So the verifier accepts it only where its own challenge at that statement and
the commitment `A` is `c` again. Under a transcript that does not absorb the statement all ten
are accepted; a transcript that absorbs it may give `c` again at some of them by chance, so
the check is that at most one is accepted, which holds at the row's two witnesses. The
commitment is kept: a forgery that changes it is refused by a transcript that binds the
commitment alone (`commitmentBound`).

That the honest proof verifies is asked first: without it a verifier that accepts nothing
passes, and so does a prover whose transcript leaves the statement out against a verifier
whose transcript has it. It needs a challenge that is not zero. At the witness `7` the
fixtures' suite gives the same challenge with the statement and without it, so the row asks
this at a second witness too. -/
def statementBound (L : Lines deployVocab) (witness statement : Nat)
    (world : Challenge := .derived) (proving : Source deployModel := fixedNonceSource 5)
    (checking : Source deployModel := fixedNonceSource 0) : Bool :=
  match linedProve deployModel 512 schnorrInputs proving L witness statement world with
  | some proof =>
      let commitment := proof.getD 0 0
      let response := proof.getD 1 0
      linedVerify deployModel 512 schnorrInputs checking L statement proof world &&
      match (List.range 11).find? fun c =>
          powMod 2 response 23 == (commitment * powMod statement c 23) % 23 with
      | some c =>
          match (List.range 11).find? fun inverse => (c * inverse) % 11 == 1 with
          | some inverse =>
              (((List.range 11).filter (· != response)).filter fun other =>
                linedVerify deployModel 512 schnorrInputs checking L
                  (powMod ((powMod 2 other 23 * powMod commitment 10 23) % 23) inverse 23)
                  [commitment, other] world).length ≤ 1
          | none => false
      | none => false
  | none => false

/-- **The challenge depends on the commitment**, on the Schnorr fixtures: the challenge `c` is
read off the honest proof `[A, z]` at the statement `13`, and for every other response `z'`
the proof `[g^z' · 13^(-c), z']` is given at the same statement. Each verifies under the
challenge `c`, so the verifier accepts it only where its own challenge at that commitment is
`c` again. Under a transcript that does not absorb the commitment all ten are accepted; a
transcript that absorbs it may give `c` again at some of them by chance, so the check is that
not all are accepted. -/
def commitmentBound (L : Lines deployVocab) : Bool :=
  match linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13 with
  | some proof =>
      let commitment := proof.getD 0 0
      let response := proof.getD 1 0
      match (List.range 11).find? fun c =>
          powMod 2 response 23 == (commitment * powMod 13 c 23) % 23 with
      | some c =>
          !((List.range 11).filter (· != response)).all fun other =>
            linedVerify deployModel 512 schnorrInputs (fixedNonceSource 0) L 13
              [(powMod 2 other 23 * powMod 13 ((11 - c) % 11) 23) % 23, other]
      | none => false
  | none => false

/-- The stop of the verifier under its lines, where it stops. -/
def linedStop (L : Lines deployVocab) (statement : Nat) (proof : List Nat) : Option Stop :=
  (linedEnd deployModel 512 schnorrInputs (fixedNonceSource 0) L statement proof).join

/-! ## Proofs by the schedule written out -/

/-- **The challenge of a Schnorr scheme of the fixtures by the schedule written out**
(`schnorrDrawsAt`), from the session of its lines: the first byte drawn after the statement, the
commitment at the site of the message and the label of the coin's site, modulo `11`, which is
what the decoder of the fixtures' suite gives. -/
def scheduledChallenge (L : Lines deployVocab) (message coin : Site)
    (statement commitment : Nat) : Option Nat :=
  (sessionOf L).bind fun session =>
    (schnorrDrawsAt message coin session statement commitment 1).head?.map (· % 11)

/-- The Schnorr proof `[A, z]` by the schedule written out, at a nonce, a witness and its
statement. -/
def scheduledProof (L : Lines deployVocab) (message coin : Site)
    (nonce witness statement : Nat) : Option (List Nat) :=
  (scheduledChallenge L message coin statement (powMod 2 nonce 23)).map
    (schnorrProof nonce witness)

/-- **Schnorr rounds whose nonces the fixtures' sampler gives, by the schedule written out**,
from the state before them: each round's nonce is the sampler's first byte at its place modulo
`11`, its commitment is absorbed at its site, its challenge is drawn after the label of its
coin's site, and its response is absorbed at its site before the next round. The commitments
and the responses, in order. -/
def scheduledRoundsFrom (session : List Nat) (witness statement : Nat) :
    Nat → List (Site × Site × Site × Occurrence) → List Nat
  | _, [] => []
  | state, (message, coin, response, place) :: rest =>
      let nonce := sampleByte witness statement session (encodePlace place) place.attempt 0 % 11
      let commitment := powMod 2 nonce 23
      let drawn := scheduleDraws (· % 256)
        (scheduleCoin labelBytes (scheduleMessage labelBytes state message [commitment]) coin) 1
      let z := (nonce + (drawn.1.headD 0 % 11) * witness) % 11
      commitment :: z ::
        scheduledRoundsFrom session witness statement
          (scheduleMessage labelBytes drawn.2 response [z]) rest

/-- The same from the start, the statement absorbed, with the session of the lines. -/
def scheduledRounds (L : Lines deployVocab) (rounds : List (Site × Site × Site × Occurrence))
    (witness statement : Nat) : Option (List Nat) :=
  (sessionOf L).map fun session =>
    scheduledRoundsFrom session witness statement
      (scheduleStart labelBytes session [[statement]]) rounds

/-- The nonce that the fixtures' sampler gives a coin at a place, by the schedule written out
(`sampleByte`), from the session of the lines: its first byte modulo `11`. -/
def scheduledNonce (L : Lines deployVocab) (witness statement : Nat) (at_ : Occurrence) :
    Option Nat :=
  (sessionOf L).map fun session =>
    sampleByte witness statement session (encodePlace at_) at_.attempt 0 % 11

end Zkc.Core.Tests.CoreExec
