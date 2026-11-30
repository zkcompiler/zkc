import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Core.Scheme.Lines

/-!
The lines of a scheme against the deployment's layers: on every fixture that has lines, the
prover under its lines gives the proof that the deployed prover gives, byte for byte, and the
two verifiers give one verdict on that proof and on each of eight changed proofs and statements.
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

/-- The proof that the prover under its lines gives; with a service, under the ideal
transcript's line. -/
def linedProve (source : Source M) (L : Lines V) (witness statement : Nat)
    (ideal : Option Key := none) : Option (List Nat) :=
  (inputs L.entry.ins witness statement).bind fun ins =>
    match (runProcess M source L.prover (L.proves M (hideAll M L.prover ins) ideal) limit).1 with
    | .ended (.returned out) => unitsOf M L out.2
    | _ => none

/-- How the verifier under its lines ends on a proof: `none` where it returns, its stop where
it stops. -/
def linedEnd (source : Source M) (L : Lines V) (statement : Nat) (proof : List Nat)
    (ideal : Option Key := none) : Option (Option Stop) :=
  match inputs L.entry.ins 0 statement, asUnits M L proof with
  | some ins, some units =>
      match (runProcess M source L.verifier
          ((L.verifies M (hideAll M L.verifier ins) units ideal).map fun out => (out, ()))
          limit).1 with
      | .ended (.returned _) => some none
      | .ended (.stopped why) => some (some why)
      | _ => none
  | _, _ => none

/-- Whether the verifier under its lines returns. -/
def linedVerify (source : Source M) (L : Lines V) (statement : Nat) (proof : List Nat)
    (ideal : Option Key := none) : Bool :=
  linedEnd M limit inputs source L statement proof ideal == some none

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
  match Declaration.lines enc a declaration with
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

/-- The derived Schnorr scheme, its session tagged, with application bytes, and the two
together: the transcript's start on each session. -/
theorem lines_schnorr :
    toyRow admittedSuite schnorrDecl schnorrDeployed = true ∧
    toyRow admittedSuite schnorrTaggedDecl schnorrTaggedDeployed = true ∧
    toyRow admittedSuite schnorrTaggedOtherAppDecl schnorrTaggedOtherAppDeployed = true ∧
    toyRow admittedSuite schnorrAppCtxDecl schnorrAppCtxDeployed = true := by
  decide +kernel

/-- The row is a comparison that can fail: the lines of one declaration against the deployment
of another, whose session differs, are no row. -/
theorem lines_row_fails :
    toyRow admittedSuite schnorrDecl schnorrTaggedDeployed = false ∧
    toyRow admittedSuite schnorrTaggedDecl schnorrDeployed = false := by
  decide +kernel

/-- Several public coins; an application twice; a loop; a choice; a chain of applications eight
deep. -/
theorem lines_shapes :
    toyRow admittedSuite multiDrawDecl multiDrawDeployed = true ∧
    toyRow admittedSuite doubleApplyDecl doubleApplyDeployed = true ∧
    toyRow admittedSuite loopSchnorrDecl loopSchnorrDeployed = true ∧
    toyRow admittedSuite branchingStreamingDecl branchingStreamingDeployed = true ∧
    toyRow admittedDag dagSchnorrDecl dagSchnorrDeployed = true := by
  decide +kernel

/-- An authored scheme: the transport alone. -/
theorem lines_authored : toyRow admittedSuite authoredDecl authoredDeployed = true := by
  decide +kernel

/-- The Schnorr scheme with its challenge carried in the proof, read as it comes: the prover
writes the coin that its transcript tells, and the verifier compares the one it reads with the
one that its own transcript tells. -/
def schnorrCarriedDecl : Declaration :=
  { schnorrDecl with key := ⟨30⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], []⟩ }

def schnorrCarriedDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite schnorrCarriedDecl).toOption.get (by decide +kernel)

theorem lines_carried :
    toyRow admittedSuite schnorrCarriedDecl schnorrCarriedDeployed = true ∧
    toyRowAt admittedSuite schnorrCarriedDecl schnorrCarriedDeployed 2 4 = true ∧
    (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.lines deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
          (by decide +kernel)) 7 13).map List.length = some 3 ∧
    linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.lines deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
          (by decide +kernel)) 2 4 = some [9, 10, 3] := by
  decide +kernel

/-- A layout that recovers a message: the proof is the carried challenge and the response, the
verifier reads it whole and recovers the commitment from the statement and the two. At the
witness `2` the challenge is `10`. -/
theorem lines_compact :
    toyRow admittedSuite schnorrCompactDecl schnorrCompactDeployed = true ∧
    toyRowAt admittedSuite schnorrCompactDecl schnorrCompactDeployed 2 4 = true ∧
    (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5)
        ((Declaration.lines deployEncoder admittedSuite schnorrCompactDecl).toOption.join.get
          (by decide +kernel)) 7 13).map List.length = some 2 := by
  decide +kernel

/-- The retried Schnorr scheme without derived samples: its body aborts at the attempt `0` and
passes at the attempt `1`. -/
def retryPlainDecl : Declaration :=
  { retrySchnorrDecl with key := ⟨31⟩, samples := none }

def retryPlainDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite retryPlainDecl).toOption.get (by decide +kernel)

/-- The occurrences at which the prover under its lines asked a private coin. -/
def askedAt (L : Lines deployVocab) (witness statement : Nat) : Option (List (List Frame)) :=
  (schnorrInputs L.entry.ins witness statement).map fun ins =>
    (runProcess deployModel (fixedNonceSource 5) L.prover
        (L.proves deployModel (hideAll deployModel L.prover ins)) 512).2.filterMap fun
      | .owned _ _ at_ _ _ => some at_.path
      | _ => none

/-- **The retry around the transcript and the transport.** The proof is the deployed prover's,
so what the failed attempt absorbed and wrote is not in it; and the prover asked its private
coin twice, under the frames of the attempts `0` and `1`. -/
theorem lines_retried :
    toyRow admittedSuite retryPlainDecl retryPlainDeployed = true ∧
    askedAt ((Declaration.lines deployEncoder admittedSuite retryPlainDecl).toOption.join.get
        (by decide +kernel)) 7 13 = some [[.attempt ⟨409⟩ 0], [.attempt ⟨409⟩ 1]] := by
  decide +kernel

/-- The inputs of the second vocabulary's protocol. -/
def twoLawInputs (ins : List (LTy twoLawVocab)) (witness statement : Nat) :
    Option (HList (LVal twoLawModel) ins) :=
  match ins with
  | [⟨.fin 11, [0]⟩, ⟨.fin 11, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) .nil))
  | _ => none

/-- Two laws of one type, each derived by the suite's member for the law; and a suite that gives
both laws one member, whose row a lookup that ignored the law would also pass (the members
exchanged are in `lines_two_laws_exchanged`). -/
theorem lines_two_laws :
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder admittedTwoLaw twoLawDecl twoLawDeployed
      (fun _ _ => none) (fun _ _ => none) 4 4 = true ∧
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder admittedTwoLaw twoLawSwappedDecl
      twoLawSwappedDeployed (fun _ _ => none) (fun _ _ => none) 4 4 = true := by
  decide +kernel

/-- The stop of the verifier under its lines, where it stops. -/
def linedStop (L : Lines deployVocab) (statement : Nat) (proof : List Nat) : Option Stop :=
  (linedEnd deployModel 512 schnorrInputs (fixedNonceSource 0) L statement proof).join

/-- **A carried coin that differs from the derived one is refused by the comparison**, whatever
the verifier's equation would say: at the witness `2` the proofs are `[9, 10, 3]` and
`[10, 3]`, and with the carried challenge `10` changed to `0` the verifier under its lines
rejects at the told occurrence under the transport's key, the coin's key `13` under the
verifier's key of the transcript and then the transport's. A unit after a proof that is read
whole is refused when the proof is opened, at the transport's key. -/
theorem lines_coin_refused :
    linedStop ((Declaration.lines deployEncoder admittedSuite schnorrCarriedDecl).toOption.join.get
        (by decide +kernel)) 4 [9, 0, 3] =
      some (.declared .reject ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩) ∧
    linedStop ((Declaration.lines deployEncoder admittedSuite schnorrCompactDecl).toOption.join.get
        (by decide +kernel)) 4 [0, 3] =
      some (.declared .reject ⟨[.line Lines.transports, .line Lines.tellsVerifier], ⟨13⟩⟩) ∧
    linedStop ((Declaration.lines deployEncoder admittedSuite schnorrCompactDecl).toOption.join.get
        (by decide +kernel)) 4 [10, 3, 0] =
      some (.declared .reject ⟨[.line Lines.transports], ⟨0⟩⟩) := by
  decide +kernel

/-- The retried Schnorr scheme with its commitment recovered: the retry around a layout that is
read whole. -/
def retryCompactDecl : Declaration :=
  { retryPlainDecl with
    key := ⟨32⟩
    layout := some ⟨toyLayoutModule, [⟨[], ⟨413⟩⟩], [(⟨[], ⟨412⟩⟩, ⟨108⟩)]⟩ }

def retryCompactDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite retryCompactDecl).toOption.get (by decide +kernel)

theorem lines_retried_compact :
    toyRow admittedSuite retryCompactDecl retryCompactDeployed = true ∧
    toyRowAt admittedSuite retryCompactDecl retryCompactDeployed 2 4 = true := by
  decide +kernel

/-- An interactive scheme has no lines, and a declaration that does not deploy has none. -/
theorem lines_none_or_refused :
    (Declaration.lines deployEncoder admittedSuite interactiveDecl).toOption.map (·.isNone) =
      some true ∧
    (Declaration.lines deployEncoder admittedSuite
      { schnorrDecl with entry := ⟨999⟩ }).toOption.isNone = true := by
  decide +kernel

end Zkc.Core.Tests.Deployment
