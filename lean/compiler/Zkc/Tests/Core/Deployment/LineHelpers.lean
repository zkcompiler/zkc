import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Core.Scheme.Lines

/-!
What the tests of a scheme as its lines share: a role under its lines and a deployed role run
on the fixtures' inputs, a proof as numbers, the eight changes of a proof, the row that compares
the two, and the declarations beside the fixtures' that more than one of those tests uses.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

section
variable {V : Vocabulary} (M : Model V) (limit : Nat)
  (inputs : (ins : List (LTy V)) → Nat → Nat → Option (HList (LVal M) ins))

/-- The units of a proof as numbers, where the layout's unit is a byte. -/
def unitsOf (L : Lines V) (proof : List (M.Val L.unitTy)) : Option (List Nat) :=
  if byte : L.unitTy = .fin 256 then some (cast (by rw [byte]) proof) else none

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
proof; and on eight changes (`changedProofs`) the two verifiers give one verdict. Over the fixtures' field of eleven
elements a changed proof is accepted now and then, by both verifiers, so the row asks that at
least five of the eight are refused and not that each is; a branch that must refuse has a
control of its own (`lines_coin_refused`). -/
def rowHolds (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (d : Deployed V) (proving checking : Source M) (witness statement : Nat) : Bool :=
  match Declaration.resolve enc a declaration with
  | .ok (some L) =>
      match linedProve M limit inputs proving L witness statement,
          layeredProve M limit inputs proving d witness statement with
      | some mine, some theirs =>
          let changed := changedProofs statement mine
          decide (mine = theirs) &&
          linedVerify M limit inputs checking L statement mine &&
          layeredVerify M limit inputs checking d statement mine &&
          changed.all (fun c =>
            linedVerify M limit inputs checking L c.1 c.2 ==
              layeredVerify M limit inputs checking d c.1 c.2) &&
          decide (5 ≤ changed.countP fun c => !linedVerify M limit inputs checking L c.1 c.2)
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

/-- The lines of a declaration over the fixtures' program, where it has lines. -/
def linesOf (declaration : Declaration) : Option (Lines deployVocab) :=
  (Declaration.resolve deployEncoder admittedSuite declaration).toOption.join

/-- The Schnorr scheme with its challenge carried in the proof, read as it comes: the prover
writes the coin that its transcript tells, and the verifier compares the one it reads with the
one that its own transcript tells. -/
def schnorrCarriedDecl : Declaration :=
  { schnorrDecl with key := ⟨30⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], []⟩ }

def schnorrCarriedDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite schnorrCarriedDecl).toOption.get (by decide +kernel)

/-- The retried Schnorr scheme without derived samples: its body aborts at the attempt `0` and
passes at the attempt `1`. -/
def retryPlainDecl : Declaration :=
  { retrySchnorrDecl with key := ⟨31⟩, samples := none }

def retryPlainDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite retryPlainDecl).toOption.get (by decide +kernel)

/-- The stop of the verifier under its lines, where it stops. -/
def linedStop (L : Lines deployVocab) (statement : Nat) (proof : List Nat) : Option Stop :=
  (linedEnd deployModel 512 schnorrInputs (fixedNonceSource 0) L statement proof).join

/-- The retried Schnorr scheme with its commitment recovered: the retry around a layout that is
read whole. -/
def retryCompactDecl : Declaration :=
  { retryPlainDecl with
    key := ⟨32⟩
    layout := some ⟨toyLayoutModule, [⟨[], ⟨413⟩⟩], [(⟨[], ⟨412⟩⟩, ⟨108⟩)]⟩ }

def retryCompactDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite retryCompactDecl).toOption.get (by decide +kernel)

end Zkc.Core.Tests.Deployment
