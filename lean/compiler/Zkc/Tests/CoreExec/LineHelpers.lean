import Zkc.Tests.CoreExec.Fixtures

/-!
Computable execution and comparison helpers for schemes as their lines versus deployed layer
stacks: proving, verifying, eight-way proof mutation (`changedProofs`), sampled rows, asking-world
sources, and stop inspection.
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
          ((L.verifies M world (hideAll M L.verifier ins) units).map fun out => (out, ()))
          limit).1 with
      | .ended (.returned _) => some none
      | .ended (.stopped why) => some (some why)
      | _ => none
  | _, _ => none

/-- Whether the verifier under its lines returns. -/
def linedVerify (source : Source M) (L : Lines V) (statement : Nat) (proof : List Nat)
    (world : Challenge := .derived) : Bool :=
  linedEnd M limit inputs source L statement proof world == some none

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

/-- What a stack of layers gives, as the bytes of a proof. -/
def givenBytes : {types : List V.Ty} → HList M.Val types → Option (List Nat)
  | [.seq (.fin 256) none], .cons proof .nil => some proof
  | _, _ => none

/-- The bytes of a proof as what a stack of layers takes. -/
def takenBytes (proof : List Nat) : (types : List V.Ty) → Option (HList M.Val types)
  | [.seq (.fin 256) none] => some (.cons proof .nil)
  | _ => none

/-- The proof that the deployed prover gives. -/
def layeredProve (source : Source M) (d : Deployed V) (witness statement : Nat) :
    Option (List Nat) :=
  if empty : Stack.Takes (d.stack 0) = [] then
    (inputs d.entry.ins witness statement).bind fun ins =>
      (prove execute d M 0 (hideAll M 0 ins) empty source limit).bind (givenBytes M)
  else none

/-- Whether the deployed verifier returns. -/
def layeredVerify (source : Source M) (d : Deployed V) (statement : Nat) (proof : List Nat) :
    Bool :=
  match inputs d.entry.ins 0 statement, takenBytes M proof (Stack.Takes (d.stack 1)) with
  | some ins, some taken =>
      (verify execute d M 1 (hideAll M 1 ins) taken source limit).isSome
  | _, _ => false

/-- **One row.** The lines exist; the two proofs are the same bytes; both verifiers accept the
proof; and on eight changes (`changedProofs`) the two verifiers give one verdict, refusing at
least five of the eight. -/
def rowHolds (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (d : Deployed V) (proving checking : Source M) (witness statement : Nat) : Bool :=
  match Declaration.resolve enc a declaration with
  | .ok (some L) =>
      match linedProve M limit inputs proving L witness statement,
          layeredProve M limit inputs proving d witness statement with
      | some mine, some theirs =>
          let verdicts := (changedProofs statement mine).map fun c =>
            (linedVerify M limit inputs checking L c.1 c.2,
              layeredVerify M limit inputs checking d c.1 c.2)
          decide (mine = theirs) &&
          linedVerify M limit inputs checking L statement mine &&
          layeredVerify M limit inputs checking d statement mine &&
          verdicts.all (fun v => v.1 == v.2) &&
          decide (5 ≤ verdicts.countP fun v => !v.1)
      | _, _ => false
  | _ => false

end

/-- A row of the fixtures' first vocabulary, at a witness and its statement. -/
abbrev toyRowAt (a : Admitted deployVocab) (declaration : Declaration) (d : Deployed deployVocab)
    (witness statement : Nat) : Bool :=
  rowHolds deployModel 512 schnorrInputs deployEncoder a declaration d (fixedNonceSource 5)
    (fixedNonceSource 0) witness statement

/-- A row at the witness `7` and its statement `13`. -/
abbrev toyRow (a : Admitted deployVocab) (declaration : Declaration) (d : Deployed deployVocab) :
    Bool :=
  toyRowAt a declaration d 7 13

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
its lines gives `mine` and the deployed prover `theirs`; each of the two verifiers accepts
both; and both refuse every one of the eight changes of each (`changedProofs`). -/
def sampledRow (env : SuiteEnv) (declaration : Declaration) (d : Deployed deployVocab)
    (witness statement : Nat) (mine theirs : List Nat) : Bool :=
  match env.linesOf declaration with
  | some L =>
      linedProve deployModel 512 schnorrInputs noCoins L witness statement == some mine &&
      layeredProve deployModel 512 schnorrInputs noCoins d witness statement == some theirs &&
      [mine, theirs].all fun proof =>
        linedVerify deployModel 512 schnorrInputs noCoins L statement proof &&
        layeredVerify deployModel 512 schnorrInputs noCoins d statement proof &&
        (changedProofs statement proof).all fun c =>
          !linedVerify deployModel 512 schnorrInputs noCoins L c.1 c.2 &&
          !layeredVerify deployModel 512 schnorrInputs noCoins d c.1 c.2
  | none => false

/-- The stop of the verifier under its lines, where it stops. -/
def linedStop (L : Lines deployVocab) (statement : Nat) (proof : List Nat) : Option Stop :=
  (linedEnd deployModel 512 schnorrInputs (fixedNonceSource 0) L statement proof).join

end Zkc.Core.Tests.CoreExec
