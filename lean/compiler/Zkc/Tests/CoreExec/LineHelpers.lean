import Zkc.Tests.CoreExec.Fixtures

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
    match (runProcess M source L.prover (L.proves M world (hideAll M L.prover ins)) limit).1 with
    | .ended (.returned out) => unitsOf M L out.2
    | _ => none

/-- How the verifier under its lines ends on a proof: `none` where it returns, its stop where
it stops. -/
def linedEnd (source : Source M) (L : Lines V) (statement : Nat) (proof : List Nat)
    (world : Challenge := .derived) : Option (Option Stop) :=
  match inputs L.entry.ins 0 statement, asUnits M L proof with
  | some ins, some units =>
      match (runProcess M source L.verifier
          (L.verifies M world (hideAll M L.verifier ins) units) limit).1 with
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

/-- What a role in the asking world asked of the world along a run: for each coin or request
that it owned or heard, the service where it is a request, and its occurrence. -/
def askedOfWorld (record : List (Happened deployModel)) : List (Option Key × Occurrence) :=
  record.filterMap fun
    | .owned _ (.request service) at_ _ _ => some (some service, at_)
    | .owned _ (.coin _) at_ _ _ => some (none, at_)
    | .heard _ (.request service) _ at_ _ _ => some (some service, at_)
    | .heard _ (.coin _) _ at_ _ _ => some (none, at_)
    | _ => none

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

/-- **A forgery at another statement is refused**, on the Schnorr fixtures: the challenge `c`
is read off the honest proof `[A, z]` at the statement `13`, and the proof `[g^z · 8^(-c), z]`
is given at the statement `8 = g^3` without its witness. It verifies under the challenge `c`,
so the verifier refuses it only where its own challenge at the statement `8` is another: where
the transcript binds the statement. That the transcript binds the commitment is
`commitmentBound`. -/
def forgeryRefused (L : Lines deployVocab) : Bool :=
  match linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13 with
  | some proof =>
      let commitment := proof.getD 0 0
      let response := proof.getD 1 0
      match (List.range 11).find? fun c =>
          powMod 2 response 23 == (commitment * powMod 13 c 23) % 23 with
      | some c =>
          linedRejects deployModel 512 schnorrInputs (fixedNonceSource 0) L 8
            [(powMod 2 response 23 * powMod 8 ((11 - c) % 11) 23) % 23, response]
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

end Zkc.Core.Tests.CoreExec
