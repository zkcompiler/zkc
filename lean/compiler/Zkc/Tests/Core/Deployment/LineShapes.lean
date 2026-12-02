import Zkc.Tests.Core.Deployment.LineHelpers
import Zkc.Kernel.Normal

/-!
Rows for what the fixtures' own declarations do not hold.

Each row here is a declaration that differs from the fixtures' in one respect, chosen because a
change of one clause of the lines passed every other test: the order and the labels under which
the statement is absorbed (every fixture's statement has one input), the condition under which
a message is absorbed (every fixture's suite has an encoder for every message), the kind of an
absorbed message (every fixture's flows are of the kind `message`), and the bound of the retry
(every retried fixture passes at its second attempt of four). Each was seen to fail with that
clause changed, before it was written here.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- The Schnorr exchange on the first of two points of the statement. -/
def twoStatementProto : Definition deployVocab :=
  .protocol ⟨320⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1, 2] [
      .op ⟨3010⟩ [3] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨3011⟩ [4] (.compute [0] (.row .base)) [3],
      .op ⟨3012⟩ [5] (.event (.flow .message 0 [1]) dPoint) [4],
      .op ⟨3013⟩ [6] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨3014⟩ [7] (.compute [0] (.row .mul)) [6, 0],
      .op ⟨3015⟩ [8] (.compute [0] (.row .add)) [3, 7],
      .op ⟨3016⟩ [9] (.event (.flow .message 0 [1]) dScalar) [8],
      .op ⟨3017⟩ [10] (.compute [1] (.row .base)) [9],
      .op ⟨3018⟩ [11] (.compute [1] (.row .scale)) [6, 1],
      .op ⟨3019⟩ [12] (.compute [1] (.row .plus)) [5, 11],
      .op ⟨3020⟩ [13] (.compute [1] (.row .same)) [10, 12],
      .guard ⟨3021⟩ [1] 13 .reject] [])

/-- The Schnorr exchange with its commitment given as an opening and its response as rows. -/
def openingProto : Definition deployVocab :=
  .protocol ⟨303⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨1300⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨1301⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨1302⟩ [4] (.event (.flow .opening 0 [1]) dPoint) [3],
      .op ⟨1303⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨1304⟩ [6] (.compute [0] (.row .mul)) [5, 0],
      .op ⟨1305⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨1306⟩ [8] (.event (.flow .rows 0 [1]) dScalar) [7],
      .op ⟨1307⟩ [9] (.compute [1] (.row .base)) [8],
      .op ⟨1308⟩ [10] (.compute [1] (.row .scale)) [5, 1],
      .op ⟨1309⟩ [11] (.compute [1] (.row .plus)) [4, 10],
      .op ⟨1310⟩ [12] (.compute [1] (.row .same)) [9, 11],
      .guard ⟨1311⟩ [1] 12 .reject] [])

/-- The suite's and the layout's definitions with the two protocols above. -/
def shapesProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [twoStatementProto, openingProto]

noncomputable section

kernel_ok admittedShapes : Admitted deployVocab := admit shapesProgram noAssociation
attribute [irreducible] admittedShapes

/-- The inputs of the protocol with two points in its statement, the second given. -/
def twoStatementInputs (second : Nat) (ins : List (LTy deployVocab)) (witness statement : Nat) :
    Option (HList (LVal deployModel) ins) :=
  match ins with
  | [⟨.nominal .scalar, [0]⟩, ⟨.nominal .point, [0, 1]⟩, ⟨.nominal .point, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) (.cons (second : Nat) .nil)))
  | _ => none

def twoStatementDecl : Declaration := { schnorrDecl with key := ⟨70⟩, entry := ⟨320⟩ }

def twoStatementDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedShapes twoStatementDecl).toOption.get (by decide +kernel)

/-- **A statement of two inputs.** The lines absorb the statement's inputs in order, each under
the label of its number, as the layers do: at the second input `2` the proof is the layers',
and it is another proof at the second input `5`, so the second input is absorbed. With the
inputs absorbed in the other order, or all under one label, the proof at `2` is `[9, 2]`. -/
theorem lines_two_statement_inputs :
    rowHolds deployModel 512 (twoStatementInputs 2) deployEncoder admittedShapes twoStatementDecl
      twoStatementDeployed (fixedNonceSource 5) (fixedNonceSource 0) 7 13 = true ∧
    ((Declaration.resolve deployEncoder admittedShapes twoStatementDecl).toOption.join.map fun L =>
      (linedProve deployModel 512 (twoStatementInputs 2) (fixedNonceSource 5) L 7 13,
        linedProve deployModel 512 (twoStatementInputs 5) (fixedNonceSource 5) L 7 13)) =
      some (some [9, 4], some [9, 9]) := by
  decide +kernel

def openingDecl : Declaration := { schnorrDecl with key := ⟨71⟩, entry := ⟨303⟩ }

def openingDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedShapes openingDecl).toOption.get (by decide +kernel)

/-- **A message of another kind than `message` is absorbed by its kind.** The commitment is an
opening, and the challenge is derived after it: the proofs are the layers' at two witnesses.
With the absorbed messages recorded under the kind `message`, the opening is not absorbed and
the proof at the witness `7` is `[9, 4]`. -/
theorem lines_opening :
    rowHolds deployModel 512 schnorrInputs deployEncoder admittedShapes openingDecl
      openingDeployed (fixedNonceSource 5) (fixedNonceSource 0) 7 13 = true ∧
    rowHolds deployModel 512 schnorrInputs deployEncoder admittedShapes openingDecl
      openingDeployed (fixedNonceSource 5) (fixedNonceSource 0) 2 4 = true ∧
    (Declaration.resolve deployEncoder admittedShapes openingDecl).toOption.join.map (fun L =>
      linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13) =
      some (some [9, 5]) := by
  decide +kernel

/-- The fixtures' suite without its encoder of a scalar: the start, the absorption, the encoder
of a point and the derivation. -/
def pointOnlySuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.absorb, ⟨101⟩), (SuiteSlot.encode, ⟨103⟩),
    (SuiteSlot.derive, ⟨104⟩)]

def pointOnlyDecl : Declaration :=
  { schnorrDecl with key := ⟨73⟩, construction := .derived pointOnlySuite none }

def pointOnlyDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite pointOnlyDecl).toOption.get (by decide +kernel)

/-- **A message that no coin follows is not absorbed.** The response is a scalar, and this
suite has no encoder of a scalar; the declaration resolves, and deploys, since an encoder is
looked up only for a message that a coin follows, and the prover under its lines returns the
layers' proof. Were every message absorbed, the prover would stop `undefined` at the response. -/
theorem lines_absorb_only_before_a_coin :
    toyRow admittedSuite pointOnlyDecl pointOnlyDeployed = true := by
  decide +kernel

/-- The retried Schnorr scheme with one attempt allowed. -/
def retryOnceDecl : Declaration :=
  { retryPlainDecl with key := ⟨72⟩, retry := some (1, ⟨[], ⟨409⟩⟩) }

/-- **The retry's bound is the declaration's.** The body aborts at the attempt `0`; with one
attempt allowed the prover under its lines runs that attempt, asking the world for its nonce
under the attempt's frame and for nothing else, then stops, its attempts exhausted, at the
attempt; and the deployed prover gives no proof. With one more attempt it would return a
proof. -/
theorem lines_retry_bound :
    (linesOf retryOnceDecl).bind (fun L =>
      (schnorrInputs L.entry.ins 7 13).map fun ins =>
        let run := runProcess deployModel (fixedNonceSource 5) L.prover
          (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512
        (askedOfWorld run.2,
          match run.1 with
          | .ended (.stopped why) => some why
          | _ => none)) =
      some ([(none, ⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩)],
        some (.declared .exhausted ⟨[], ⟨409⟩⟩)) ∧
    ((deploy deployEncoder admittedSuite retryOnceDecl).toOption.map fun d =>
      layeredProve deployModel 512 schnorrInputs (fixedNonceSource 5) d 7 13) = some none := by
  decide +kernel

/-- The second vocabulary's suite with the members of its two laws exchanged. -/
def twoLawSuiteExchanged : ModuleRef where
  members := twoLawSuite.members
  lawMembers := [
    (SuiteSlot.derive, twoLawEncoder.lawKey .uniform, ⟨105⟩),
    (SuiteSlot.derive, twoLawEncoder.lawKey .nonzero, ⟨104⟩)]

def twoLawExchangedDecl : Declaration :=
  { twoLawDecl with construction := .derived twoLawSuiteExchanged none }

def twoLawExchangedDeployed : Deployed twoLawVocab :=
  (deploy twoLawEncoder admittedTwoLaw twoLawExchangedDecl).toOption.get (by decide +kernel)

/-- **The member of a law is found by the law.** With the two laws' members exchanged the proof
is the layers', and it is neither the proof of the suite as given (`[4, 10]`) nor that of the
suite that gives both laws one member (`[4, 6]`), which a lookup that ignored the law would
give for both. -/
theorem lines_two_laws_exchanged :
    rowHolds twoLawModel 128 twoLawInputs twoLawEncoder admittedTwoLaw twoLawExchangedDecl
      twoLawExchangedDeployed (fun _ _ => none) (fun _ _ => none) 4 4 = true ∧
    [twoLawDecl, twoLawSwappedDecl, twoLawExchangedDecl].map (fun declaration =>
      (Declaration.resolve twoLawEncoder admittedTwoLaw declaration).toOption.join.bind fun L =>
        linedProve twoLawModel 128 twoLawInputs (fun _ _ => none) L 4 4) =
      [some [4, 10], some [4, 6], some [4, 0]] := by
  decide +kernel

/-- The Schnorr scheme with its commitment recovered and its samples derived. -/
def schnorrCompactSamplesDecl : Declaration :=
  { schnorrCompactDecl with key := ⟨84⟩, samples := some ⟨109⟩ }

def schnorrCompactSamplesDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite schnorrCompactSamplesDecl).toOption.get (by decide +kernel)

/-- **Derived samples under a layout that recovers a message.** The two provers derive the
sample from different bytes; over the fixtures' field of eleven elements both give the proof
`[3, 10]` here. Each verifier accepts it and both refuse every one of its eight changes. -/
theorem lines_sampled_recovering :
    sampledRow schnorrCompactSamplesDecl schnorrCompactSamplesDeployed 7 13 [3, 10] [3, 10]
      = true := by
  decide +kernel

/-- The three keys of the lines differ: a coin told by the prover, one told by the verifier
and a stop of the transport are at three occurrences. -/
theorem lines_keys_differ :
    Lines.tellsProver ≠ Lines.tellsVerifier ∧ Lines.tellsVerifier ≠ Lines.transports ∧
      Lines.tellsProver ≠ Lines.transports := by
  decide

/-- The bytes of a place hold its frames in the order of the path, after the tag of a sample:
an application around an iteration and the iteration around the application are two places.
No fixture samples a coin under two frames, so no run holds this. -/
theorem place_frames_in_order :
    encodePlace ⟨[.application ⟨740⟩, .iteration ⟨809⟩ 1], ⟨710⟩⟩ =
      sampleDomainTag ++ [2, 0, 228, 5, 1, 169, 6, 1, 198, 5] ∧
    encodePlace ⟨[.iteration ⟨809⟩ 1, .application ⟨740⟩], ⟨710⟩⟩ =
      sampleDomainTag ++ [2, 1, 169, 6, 1, 0, 228, 5, 198, 5] := by
  decide +kernel

end

end Zkc.Core.Tests.Deployment
