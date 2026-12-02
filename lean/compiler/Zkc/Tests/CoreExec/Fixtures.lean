import Zkc.Tests.Core.Deployment.Fixtures

/-!
Computable execution-only fixtures, declarations, helpers, and shared native `SuiteEnv` for
`zkc-core-tests` (`ZkcCoreExecTests`).

Intentionally imports only computable `Zkc.Tests.Core.Deployment.Fixtures` (never
`WitnessFixtures` or `Zkc.Kernel`), so every definition compiles to native code and executes in
milliseconds without kernel-reduction overhead.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-! ## Lightweight native check accumulator -/

structure CheckState where
  passed : Nat := 0
  failures : Array String := #[]

abbrev CheckM := StateM CheckState

def expect (name : String) (cond : Bool) (detail : String := "") : CheckM Unit :=
  modify fun st =>
    if cond then
      { st with passed := st.passed + 1 }
    else
      let msg := if detail.isEmpty then name else s!"{name}: {detail}"
      { st with failures := st.failures.push msg }

def expectEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : CheckM Unit :=
  if actual == expected then
    modify fun st => { st with passed := st.passed + 1 }
  else
    modify fun st =>
      { st with
        failures := st.failures.push
          s!"{name}: expected {repr expected}, got {repr actual}" }

def runChecks (m : CheckM Unit) : Nat × Array String :=
  let (_, st) := m.run {}
  (st.passed, st.failures)

/-! ## Execution-only suites and protocols -/

/-- Minimal suite containing only `SuiteSlot.encode` (no `start`, `absorb`, or `derive`):
demonstrates that `deployIdeal` has zero dependence on concrete hash/sponge functions. -/
def toyIdealOnlySuite : ModuleRef where
  members := [
    (SuiteSlot.encode, ⟨102⟩),
    (SuiteSlot.encode, ⟨103⟩)
  ]

/-- Multi-draw Schnorr (`key = 201`): two consecutive verifier draws `c1`, `c2` with no
intervening prover message; verifies transcript state advances on squeeze. -/
def multiDrawProto : Definition deployVocab :=
  .protocol ⟨201⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨310⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨311⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨312⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨313⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨314⟩ [6] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨315⟩ [7] (.compute [0, 1] (.row .add)) [5, 6],
      .op ⟨316⟩ [8] (.compute [0] (.row .mul)) [7, 0],
      .op ⟨317⟩ [9] (.compute [0] (.row .add)) [2, 8],
      .op ⟨318⟩ [10] (.event (.flow .message 0 [1]) dScalar) [9],
      .op ⟨319⟩ [11] (.compute [1] (.row .base)) [10],
      .op ⟨320⟩ [12] (.compute [1] (.row .scale)) [7, 1],
      .op ⟨321⟩ [13] (.compute [1] (.row .plus)) [4, 12],
      .op ⟨322⟩ [14] (.compute [1] (.row .same)) [11, 13],
      .guard ⟨323⟩ [1] 14 .reject,
      .op ⟨324⟩ [15] (.compute [1] (.row .sameScalar)) [5, 6],
      .op ⟨325⟩ [16] (.compute [1] (.owned .boolNot [] [])) [15],
      .guard ⟨326⟩ [1] 16 .reject] [])

/-- Branching Schnorr (`key = 203`): non-straight-line `.choose` on `same(Y, Y)`; accepted by
streaming deployment and refused by compact `recover` deployment. -/
def branchingProto : Definition deployVocab :=
  .protocol ⟨203⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨508⟩ [20] (.compute [0, 1] (.row .same)) [1, 1],
      .choose ⟨509⟩ [0, 1] 20 []
        (.mk [] [
          .op ⟨510⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
          .op ⟨511⟩ [3] (.compute [0] (.row .base)) [2],
          .op ⟨512⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
          .op ⟨513⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
          .op ⟨514⟩ [6] (.compute [0] (.row .mul)) [5, 0],
          .op ⟨515⟩ [7] (.compute [0] (.row .add)) [2, 6],
          .op ⟨516⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
          .op ⟨517⟩ [9] (.compute [1] (.row .base)) [8],
          .op ⟨518⟩ [10] (.compute [1] (.row .scale)) [5, 1],
          .op ⟨519⟩ [11] (.compute [1] (.row .plus)) [4, 10],
          .op ⟨520⟩ [12] (.compute [1] (.row .same)) [9, 11],
          .guard ⟨521⟩ [1] 12 .reject] [])
        (.mk [] [] [])] [])

/-- Authored non-interactive Schnorr (`key = 204`): derives the challenge directly in both roles
without verifier draws, exercising `.authored` layout-only deployment. -/
def authoredSchnorrProto : Definition deployVocab :=
  .protocol ⟨204⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨610⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨611⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨612⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨613⟩ [5] (.compute [0, 1] (.call ⟨103⟩)) [1],
      .op ⟨614⟩ [6] (.compute [0, 1] (.call ⟨103⟩)) [4],
      .op ⟨615⟩ [7] (.compute [0, 1] (.call ⟨100⟩)) [5],
      .op ⟨616⟩ [8] (.compute [0, 1] (.call ⟨101⟩)) [7, 5, 6],
      .op ⟨617⟩ [9, 10] (.compute [0, 1] (.call ⟨104⟩)) [8, 6],
      .op ⟨618⟩ [11] (.compute [0] (.row .mul)) [9, 0],
      .op ⟨619⟩ [12] (.compute [0] (.row .add)) [2, 11],
      .op ⟨620⟩ [13] (.event (.flow .message 0 [1]) dScalar) [12],
      .op ⟨621⟩ [14] (.compute [1] (.row .base)) [13],
      .op ⟨622⟩ [15] (.compute [1] (.row .scale)) [9, 1],
      .op ⟨623⟩ [16] (.compute [1] (.row .plus)) [4, 15],
      .op ⟨624⟩ [17] (.compute [1] (.row .same)) [14, 16],
      .guard ⟨625⟩ [1] 17 .reject] [])

/-- Single Schnorr sub-round (`key = 205`) invoked twice by `doubleApplyProto`. -/
def subRoundProto : Definition deployVocab :=
  .protocol ⟨205⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨710⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨711⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨712⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨713⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨714⟩ [6] (.compute [0] (.row .mul)) [5, 0],
      .op ⟨715⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨716⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
      .op ⟨717⟩ [9] (.compute [1] (.row .base)) [8],
      .op ⟨718⟩ [10] (.compute [1] (.row .scale)) [5, 1],
      .op ⟨719⟩ [11] (.compute [1] (.row .plus)) [4, 10],
      .op ⟨720⟩ [12] (.compute [1] (.row .same)) [9, 11],
      .guard ⟨721⟩ [1] 12 .reject] [])

/-- Protocol applying `subRoundProto` twice (`key = 206`) at distinct call sites `⟨740⟩`, `⟨741⟩`. -/
def doubleApplyProto : Definition deployVocab :=
  .protocol ⟨206⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨740⟩ [] (.apply ⟨205⟩ [0, 1]) [0, 1],
      .op ⟨741⟩ [] (.apply ⟨205⟩ [0, 1]) [0, 1]] [])

/-- Looped two-round Schnorr (`key = 207`) exercising `.loop` deployment, specialization, and
per-iteration `callSeq` separation in `samples`. -/
def loopSchnorrProto : Definition deployVocab :=
  .protocol ⟨207⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .loop ⟨809⟩ [0, 1] (.fixed 2) [] [] (.mk [80] [
        .op ⟨810⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
        .op ⟨811⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨812⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨813⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
        .op ⟨814⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨815⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨816⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨817⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨818⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨819⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨820⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨821⟩ [1] 12 .reject] [])] [])

/-- Negative-control protocol (`key = 208`) whose attempt is owned by the verifier (`[1]`). -/
def verifierAttemptProto : Definition deployVocab :=
  .protocol ⟨208⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨909⟩ [1] [] (.mk [90] [
        .op ⟨910⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
        .op ⟨911⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨912⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨913⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
        .op ⟨914⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨915⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨916⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨917⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨918⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨919⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨920⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨921⟩ [1] 12 .reject] [])] [])

/-- Negative-control protocol (`key = 209`) with an `abort` guard in sibling attempt `⟨941⟩` outside
retry target `⟨940⟩`. -/
def abortOutsideTargetProto : Definition deployVocab :=
  .protocol ⟨209⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨940⟩ [0] [] (.mk [91] [
        .op ⟨942⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
        .op ⟨943⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨944⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨945⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
        .op ⟨946⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨947⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨948⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨949⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨950⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨951⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨952⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨953⟩ [1] 12 .reject] []),
      .attempt ⟨941⟩ [0] [] (.mk [92] [
        .op ⟨954⟩ [20] (.compute [0] (.literal .bool [1])) [],
        .guard ⟨955⟩ [0] 20 .abort] [])] [])

def deployTestProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [
    schnorrProto, multiDrawProto, retrySchnorrProto, branchingProto,
    authoredSchnorrProto, subRoundProto, doubleApplyProto, loopSchnorrProto,
    verifierAttemptProto, abortOutsideTargetProto
  ]

/-- The Schnorr exchange at keys from `k` and names from `v`. -/
def schnorrRound (k v : Nat) : List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [v] (.event (.given (.coin ()) 0 []) dScalar) [],
  .op ⟨k + 1⟩ [v + 1] (.compute [0] (.row .base)) [v],
  .op ⟨k + 2⟩ [v + 2] (.event (.flow .message 0 [1]) dPoint) [v + 1],
  .op ⟨k + 3⟩ [v + 3] (.event (.given (.coin ()) 1 [0]) dScalar) [],
  .op ⟨k + 4⟩ [v + 4] (.compute [0] (.row .mul)) [v + 3, 0],
  .op ⟨k + 5⟩ [v + 5] (.compute [0] (.row .add)) [v, v + 4],
  .op ⟨k + 6⟩ [v + 6] (.event (.flow .message 0 [1]) dScalar) [v + 5],
  .op ⟨k + 7⟩ [v + 7] (.compute [1] (.row .base)) [v + 6],
  .op ⟨k + 8⟩ [v + 8] (.compute [1] (.row .scale)) [v + 3, 1],
  .op ⟨k + 9⟩ [v + 9] (.compute [1] (.row .plus)) [v + 2, v + 8],
  .op ⟨k + 10⟩ [v + 10] (.compute [1] (.row .same)) [v + 7, v + 9],
  .guard ⟨k + 11⟩ [1] (v + 10) .reject]

/-- Two roles and no input: the second holds a guard of the reason `abort` on a literal. -/
def literalAbortProto : Definition deployVocab :=
  .protocol ⟨326⟩ 2 [] []
    (.mk [] [.op ⟨3501⟩ [0] (.compute [1] (.literal .bool [1])) [],
      .guard ⟨3502⟩ [1] 0 .abort] [])

/-! ## Execution-only declarations -/

def schnorrTaggedDecl : Declaration :=
  { schnorrDecl with construction := .derived toySuite (some [115, 99, 104, 110, 111, 114, 114, 49]) }

def schnorrTaggedOtherAppDecl : Declaration :=
  { schnorrTaggedDecl with application := [99, 17] }

def schnorrSamplesAppDecl : Declaration :=
  { schnorrSamplesDecl with application := [42, 7] }

def multiDrawDecl : Declaration where
  key := ⟨3⟩
  entry := ⟨201⟩
  kinds := [.online, .online]
  construction := .derived toySuite none
  prover := none
  layout := some ⟨toyLayoutModule, [], []⟩
  retry := none
  samples := none
  context := []
  grinds := []
  commits := []
  pins := []

def interactiveDecl : Declaration where
  key := ⟨11⟩
  entry := ⟨200⟩
  kinds := [.online, .online]
  construction := .interactive
  prover := none
  layout := none
  retry := none
  samples := none
  context := []
  grinds := []
  commits := []
  pins := []

def authoredDecl : Declaration where
  key := ⟨12⟩
  entry := ⟨204⟩
  kinds := [.online, .online]
  construction := .authored
  prover := none
  layout := some ⟨toyLayoutModule, [], []⟩
  retry := none
  samples := none
  context := []
  grinds := []
  commits := []
  pins := []

def doubleApplyDecl : Declaration :=
  { schnorrDecl with key := ⟨13⟩, entry := ⟨206⟩ }

def doubleApplySamplesDecl : Declaration :=
  { doubleApplyDecl with key := ⟨14⟩, samples := some ⟨109⟩ }

def loopSchnorrDecl : Declaration :=
  { schnorrDecl with key := ⟨15⟩, entry := ⟨207⟩ }

def loopSchnorrSamplesDecl : Declaration :=
  { loopSchnorrDecl with key := ⟨16⟩, samples := some ⟨109⟩ }

def schnorrIdealOnlyDecl : Declaration :=
  { schnorrDecl with key := ⟨5⟩, construction := .derived toyIdealOnlySuite none }

def branchingStreamingDecl : Declaration :=
  { schnorrDecl with key := ⟨6⟩, entry := ⟨203⟩ }

/-- The Schnorr scheme with its challenge carried in the proof, read as it comes. -/
def schnorrCarriedDecl : Declaration :=
  { schnorrDecl with key := ⟨30⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], []⟩ }

/-- The retried Schnorr scheme with its commitment recovered. -/
def retryCompactDecl : Declaration :=
  { retryPlainDecl with
    key := ⟨32⟩
    layout := some ⟨toyLayoutModule, [⟨[], ⟨413⟩⟩], [(⟨[], ⟨412⟩⟩, ⟨108⟩)]⟩ }

/-! ## Execution helpers -/

/-- Extract the single proof byte list from `Stack.Gives (d.stack 0)`. -/
def extractProofBytes : {ts : List (Ty DeployType)} → HList deployModel.Val ts → Option (List Nat)
  | [.seq (.fin 256) none], .cons bs .nil => some bs
  | _, _ => none

/-- Pack a proof byte list into `Stack.Takes (d.stack 1)`. -/
def packProofBytes (bs : List Nat) : (ts : List (Ty DeployType)) → Option (HList deployModel.Val ts)
  | [.seq (.fin 256) none] => some (.cons bs .nil)
  | _ => none

/-- Run prover on `(d, witness, statement, nonce)` using official `Core.execute`. -/
def runProve (d : Deployed deployVocab) (witness statement nonce : Nat) : Option (List Nat) :=
  if hEmpty : Stack.Takes (d.stack 0) = [] then
    (schnorrInputs d.entry.ins witness statement).bind fun ins =>
      (prove execute d deployModel 0 (hideAll deployModel 0 ins) hEmpty
        (fixedNonceSource nonce) 512).bind extractProofBytes
  else none

/-- Run verifier on `(d, statement, proof)` using official `Core.execute`. -/
def runVerify (d : Deployed deployVocab) (statement : Nat) (proof : List Nat) : Bool :=
  match schnorrInputs d.entry.ins 0 statement, packProofBytes proof (Stack.Takes (d.stack 1)) with
  | some ins, some taken =>
      (verify execute d deployModel 1 (hideAll deployModel 1 ins) taken
        (fixedNonceSource 0) 512).isSome
  | _, _ => false

/-- Run prover via `Core.specialize` and compare its exact proof bytes against `d.run`. -/
def runProveSpecialized (d : Deployed deployVocab) (witness statement nonce : Nat) :
    Option (List Nat) :=
  if hEmpty : Stack.Takes (d.stack 0) = [] then
    (schnorrInputs d.entry.ins witness statement).bind fun ins =>
      let cr := specialize d 0
      let p := cr.denote deployModel (Defs.fnTable deployModel d.admitted.program.defs)
        (hideAll deployModel 0 ins) (cast (congrArg (HList deployModel.Val) hEmpty.symm) .nil)
      match (runProcess deployModel (fixedNonceSource nonce) 0 p 512).1 with
      | .ended (.returned (_, gives)) => extractProofBytes gives
      | _ => none
  else none

/-- Run verifier via `Core.specialize`. -/
def runVerifySpecialized (d : Deployed deployVocab) (statement : Nat) (proof : List Nat) : Bool :=
  match schnorrInputs d.entry.ins 0 statement, packProofBytes proof (Stack.Takes (d.stack 1)) with
  | some ins, some taken =>
      let cr := specialize d 1
      let p := cr.denote deployModel (Defs.fnTable deployModel d.admitted.program.defs)
        (hideAll deployModel 1 ins) taken
      match (runProcess deployModel (fixedNonceSource 0) 1 p 512).1 with
      | .ended (.returned _) => true
      | _ => false
  | _, _ => false

/-- Run an ideal random-oracle verifier process by answering every `.own (.request idealServiceKey)`
query over `idealQueryTy dByte` (`((metaLog, dataLog), drawLbl)`) and recording every queried path. -/
def runIdealOracle {A : Type} :
    Process (RSig deployModel) Stop A → Nat →
      Option A × List (List (List Nat) × List (List Nat) × List Nat)
  | .done a, _ => (some a, [])
  | .halt _, _ => (none, [])
  | .call (.own (.request k) [] _
        [.tuple (.cons (.tuple (.cons (.seq (.seq (.fin 256) none) none)
                                (.cons (.seq (.seq (.fin 256) none) none) .nil)))
                       (.cons (.seq (.fin 256) none) .nil))]
        (.cons ((metaLog, dataLog, ()), lbl, ()) .nil) (.nominal .scalar)) next, n + 1 =>
      if k = idealServiceKey then
        match evalIdealPathConcrete metaLog dataLog with
        | some st =>
            let c := (mixBytes st (0xFF :: lbl)) % 11
            let (res, qs) := runIdealOracle (next c) n
            (res, (metaLog, dataLog, lbl) :: qs)
        | none => (none, [])
      else (none, [])
  | .call _ _, _ => (none, [])

def constructionClauseSites (d : Deployed deployVocab) (r : Role) : List Site :=
  match (d.stack r).find? (fun l => l.line == .construction) with
  | some l => l.clauses.map (·.site.site)
  | none => []

/-! ## Distribution-aware two-law vocabulary (`uniform` vs `nonzero` on `.fin 11`) -/

inductive TwoLaw where
  | uniform
  | nonzero
deriving DecidableEq

inductive TwoLawRow where
  | mix
  | squeezeUniform
  | squeezeNonZero
  | fin11ToByte
  | byteToFin11
  | fin11Add
deriving DecidableEq

abbrev tlElem : Ty Empty := .fin 11
abbrev tlByte : Ty Empty := .fin 256
abbrev tlBytes : Ty Empty := .seq tlByte none

/-- Vocabulary with TWO distinct sampling laws (`uniform` ∈ `[0, 11)` and `nonzero` ∈ `[1, 11)`)
sharing the exact same Core value type `.fin 11`. -/
def twoLawVocab : Vocabulary where
  TypeKey := Empty
  RowKey := TwoLawRow
  LawKey := TwoLaw
  row r := some <| match r with
    | .mix => ⟨[.nat, tlBytes], [.nat], .pure⟩
    | .squeezeUniform => ⟨[.nat, tlBytes], [tlElem, .nat], .pure⟩
    | .squeezeNonZero => ⟨[.nat, tlBytes], [tlElem, .nat], .pure⟩
    | .fin11ToByte => ⟨[tlElem], [tlByte], .pure⟩
    | .byteToFin11 => ⟨[tlByte], [tlElem], .pure⟩
    | .fin11Add => ⟨[tlElem, tlElem], [tlElem], .pure⟩
  law _ := some ⟨[], tlElem⟩
  literal _ _ := true
  decided key _ _ found kind := by cases key <;> cases found <;> cases kind

def twoLawModel : Model twoLawVocab where
  Carrier k := nomatch k
  valid k := nomatch k
  literal k := nomatch k
  apply key _ known args :=
    match key, known, args with
    | .mix, rfl, .cons st (.cons bs .nil) => some (.cons (mixBytes st bs) .nil)
    | .squeezeUniform, rfl, .cons st (.cons lbl .nil) =>
        let st' := mixBytes st (0xFE :: lbl)
        some (.cons (st' % 11) (.cons st' .nil))
    | .squeezeNonZero, rfl, .cons st (.cons lbl .nil) =>
        let st' := mixBytes st (0xFD :: lbl)
        some (.cons (1 + st' % 10) (.cons st' .nil))
    | .fin11ToByte, rfl, .cons x .nil => some (.cons (x % 256) .nil)
    | .byteToFin11, rfl, .cons b .nil => some (.cons (b % 11) .nil)
    | .fin11Add, rfl, .cons a (.cons b .nil) => some (.cons ((a + b) % 11) .nil)
  inDomain _ _ _ _ := true
  defined key _ known args := by
    cases key <;> cases known
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
  total _ _ _ _ _ := rfl
  decides key _ known _ kind _ := by cases key <;> cases known <;> cases kind
  keeps key _ known args outs _ h := by
    cases key <;> cases known
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial, trivial⟩
    · cases args with | cons st r => cases r with | cons lbl r2 => cases r2; injection h with e; subst e; exact ⟨Nat.add_lt_add_left (Nat.mod_lt (mixBytes st (0xFD :: lbl)) (show 0 < 10 by decide)) 1, trivial, trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
  literals k := nomatch k
  support law _ known _ v :=
    match law, known with
    | .uniform, rfl => v < 11
    | .nonzero, rfl => 0 < v ∧ v < 11
  supported law _ known _ _ _ h := by
    cases law <;> cases known
    · exact h
    · exact h.2

def twoLawEncoder : VocabEncoder twoLawVocab where
  typeKey k := nomatch k
  rowKey
    | .mix => [0]
    | .squeezeUniform => [1]
    | .squeezeNonZero => [2]
    | .fin11ToByte => [3]
    | .byteToFin11 => [4]
    | .fin11Add => [5]
  lawKey
    | .uniform => [0]
    | .nonzero => [1]

def tlFnStart : Definition twoLawVocab :=
  .fn ⟨100⟩ [tlBytes] [.nat] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [1]) [],
    .op ⟨2⟩ [2] (.row .mix) [1, 0]] [2])

def tlFnAbsorb : Definition twoLawVocab :=
  .fn ⟨101⟩ [.nat, tlBytes, tlBytes] [.nat] false Summary.empty (.mk [0, 1, 2] [
    .op ⟨1⟩ [3] (.row .mix) [0, 1],
    .op ⟨2⟩ [4] (.row .mix) [3, 2]] [4])

def tlFnEncode : Definition twoLawVocab :=
  .fn ⟨102⟩ [tlElem] [tlBytes] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.row .fin11ToByte) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq tlByte (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq tlByte (some 1)] []) [2]] [3])

def tlFnDeriveUniform : Definition twoLawVocab :=
  .fn ⟨104⟩ [.nat, tlBytes] [tlElem, .nat] false Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2, 3] (.row .squeezeUniform) [0, 1]] [2, 3])

def tlFnDeriveNonZero : Definition twoLawVocab :=
  .fn ⟨105⟩ [.nat, tlBytes] [tlElem, .nat] false Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2, 3] (.row .squeezeNonZero) [0, 1]] [2, 3])

def tlFnRead : Definition twoLawVocab :=
  .fn ⟨106⟩ [tlBytes, .nat] [tlElem, .nat] true Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2] (.owned .seqLength [tlBytes] []) [0],
    .op ⟨2⟩ [3] (.owned .natLess [] []) [1, 2],
    .guard ⟨3⟩ () 3 .reject,
    .op ⟨4⟩ [4] (.owned .seqAt [tlBytes] []) [0, 1],
    .op ⟨5⟩ [5] (.owned .finToNat [tlByte] []) [4],
    .op ⟨6⟩ [6] (.literal .nat [11]) [],
    .op ⟨7⟩ [7] (.owned .natLess [] []) [5, 6],
    .guard ⟨8⟩ () 7 .reject,
    .op ⟨9⟩ [8] (.row .byteToFin11) [4],
    .op ⟨10⟩ [9] (.literal .nat [1]) [],
    .op ⟨11⟩ [10] (.owned .natAdd [] []) [1, 9]] [8, 10])

/-- Protocol drawing BOTH a `.uniform` and a `.nonzero` challenge of the SAME type `.fin 11`,
verifying `0 < c_nonzero` and checking `resp = c_uniform + c_nonzero + w`. -/
def twoLawProto : Definition twoLawVocab :=
  .protocol ⟨200⟩ 2 [⟨tlElem, [0]⟩, ⟨tlElem, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨10⟩ [2] (.event (.flow .message 0 [1]) tlElem) [1],
      .op ⟨11⟩ [3] (.event (.given (.coin .uniform) 1 [0]) tlElem) [],
      .op ⟨12⟩ [4] (.event (.given (.coin .nonzero) 1 [0]) tlElem) [],
      .op ⟨13⟩ [5] (.compute [0, 1] (.row .fin11Add)) [3, 4],
      .op ⟨14⟩ [6] (.compute [0] (.row .fin11Add)) [5, 0],
      .op ⟨15⟩ [7] (.event (.flow .message 0 [1]) tlElem) [6],
      .op ⟨16⟩ [8] (.compute [1] (.owned .finToNat [tlElem] [])) [4],
      .op ⟨17⟩ [9] (.compute [1] (.literal .nat [0])) [],
      .op ⟨18⟩ [10] (.compute [1] (.owned .natLess [] [])) [9, 8],
      .guard ⟨19⟩ [1] 10 .reject,
      .op ⟨20⟩ [11] (.compute [1] (.row .fin11Add)) [5, 2],
      .op ⟨21⟩ [12] (.compute [1] (.owned .finToNat [tlElem] [])) [7],
      .op ⟨22⟩ [13] (.compute [1] (.owned .finToNat [tlElem] [])) [11],
      .op ⟨23⟩ [14] (.compute [1] (.owned .natEqual [] [])) [12, 13],
      .guard ⟨24⟩ [1] 14 .reject] [])

def twoLawSuite : ModuleRef where
  members := [
    (SuiteSlot.start, ⟨100⟩),
    (SuiteSlot.absorb, ⟨101⟩),
    (SuiteSlot.encode, ⟨102⟩)
  ]
  lawMembers := [
    (SuiteSlot.derive, twoLawEncoder.lawKey .uniform, ⟨104⟩),
    (SuiteSlot.derive, twoLawEncoder.lawKey .nonzero, ⟨105⟩)
  ]

def twoLawSuiteSwapped : ModuleRef where
  members := twoLawSuite.members
  lawMembers := [
    (SuiteSlot.derive, twoLawEncoder.lawKey .uniform, ⟨105⟩),
    (SuiteSlot.derive, twoLawEncoder.lawKey .nonzero, ⟨105⟩)
  ]

def twoLawSuiteIncomplete : ModuleRef where
  members := twoLawSuite.members
  lawMembers := [
    (SuiteSlot.derive, twoLawEncoder.lawKey .uniform, ⟨104⟩)
  ]

def twoLawLayout : ModuleRef where
  members := [
    (LayoutSlot.write, ⟨102⟩),
    (LayoutSlot.read, ⟨106⟩)
  ]

def twoLawProgram : NamedProgram twoLawVocab where
  definitions := [tlFnStart, tlFnAbsorb, tlFnEncode, tlFnDeriveUniform, tlFnDeriveNonZero, tlFnRead, twoLawProto]

def twoLawDecl : Declaration where
  key := ⟨1⟩
  entry := ⟨200⟩
  kinds := [.online, .online]
  construction := .derived twoLawSuite none
  prover := none
  layout := some ⟨twoLawLayout, [], []⟩
  retry := none
  samples := none
  context := []
  grinds := []
  commits := []
  pins := []

def twoLawSwappedDecl : Declaration :=
  { twoLawDecl with construction := .derived twoLawSuiteSwapped none }

/-! ## Shared native runtime environment (admitted and deployed once per run) -/

structure SuiteEnv where
  admittedSuite : Admitted deployVocab
  admittedDag : Admitted deployVocab
  admittedTwoLaw : Admitted twoLawVocab
  schnorrDeployed : Deployed deployVocab
  schnorrTaggedDeployed : Deployed deployVocab
  schnorrTaggedOtherAppDeployed : Deployed deployVocab
  schnorrAppCtxDeployed : Deployed deployVocab
  schnorrSamplesDeployed : Deployed deployVocab
  schnorrSamplesAppDeployed : Deployed deployVocab
  schnorrCompactDeployed : Deployed deployVocab
  multiDrawDeployed : Deployed deployVocab
  retrySchnorrDeployed : Deployed deployVocab
  interactiveDeployed : Deployed deployVocab
  authoredDeployed : Deployed deployVocab
  doubleApplyDeployed : Deployed deployVocab
  doubleApplySamplesDeployed : Deployed deployVocab
  loopSchnorrDeployed : Deployed deployVocab
  loopSchnorrSamplesDeployed : Deployed deployVocab
  dagSchnorrDeployed : Deployed deployVocab
  schnorrIdealDeployed : Deployed deployVocab
  schnorrIdealOnlyDeployed : Deployed deployVocab
  multiDrawIdealDeployed : Deployed deployVocab
  doubleApplyIdealDeployed : Deployed deployVocab
  loopSchnorrIdealDeployed : Deployed deployVocab
  branchingStreamingDeployed : Deployed deployVocab
  schnorrCarriedDeployed : Deployed deployVocab
  retryPlainDeployed : Deployed deployVocab
  retryCompactDeployed : Deployed deployVocab
  twoLawDeployed : Deployed twoLawVocab
  twoLawSwappedDeployed : Deployed twoLawVocab

def mustOk {ε α : Type} (label : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw <| IO.userError s!"CoreExec fixture setup failed: {label}"

def SuiteEnv.build : IO SuiteEnv := do
  let admittedSuite ← mustOk "admit deployTestProgram" (admit deployTestProgram noAssociation)
  let admittedDag ← mustOk "admit dagTestProgram" (admit dagTestProgram noAssociation)
  let admittedTwoLaw ← mustOk "admit twoLawProgram" (admit twoLawProgram noAssociation)
  let dep (label : String) (decl : Declaration) :=
    mustOk s!"deploy {label}" (deploy deployEncoder admittedSuite decl)
  let depIdeal (label : String) (decl : Declaration) :=
    mustOk s!"deployIdeal {label}" (deployIdeal deployEncoder idealServiceKey admittedSuite decl)
  pure {
    admittedSuite
    admittedDag
    admittedTwoLaw
    schnorrDeployed := ← dep "schnorrDecl" schnorrDecl
    schnorrTaggedDeployed := ← dep "schnorrTaggedDecl" schnorrTaggedDecl
    schnorrTaggedOtherAppDeployed := ← dep "schnorrTaggedOtherAppDecl" schnorrTaggedOtherAppDecl
    schnorrAppCtxDeployed := ← dep "schnorrAppCtxDecl" schnorrAppCtxDecl
    schnorrSamplesDeployed := ← dep "schnorrSamplesDecl" schnorrSamplesDecl
    schnorrSamplesAppDeployed := ← dep "schnorrSamplesAppDecl" schnorrSamplesAppDecl
    schnorrCompactDeployed := ← dep "schnorrCompactDecl" schnorrCompactDecl
    multiDrawDeployed := ← dep "multiDrawDecl" multiDrawDecl
    retrySchnorrDeployed := ← dep "retrySchnorrDecl" retrySchnorrDecl
    interactiveDeployed := ← dep "interactiveDecl" interactiveDecl
    authoredDeployed := ← dep "authoredDecl" authoredDecl
    doubleApplyDeployed := ← dep "doubleApplyDecl" doubleApplyDecl
    doubleApplySamplesDeployed := ← dep "doubleApplySamplesDecl" doubleApplySamplesDecl
    loopSchnorrDeployed := ← dep "loopSchnorrDecl" loopSchnorrDecl
    loopSchnorrSamplesDeployed := ← dep "loopSchnorrSamplesDecl" loopSchnorrSamplesDecl
    dagSchnorrDeployed := ← mustOk "deploy dagSchnorrDecl"
      (deploy deployEncoder admittedDag dagSchnorrDecl)
    schnorrIdealDeployed := ← depIdeal "schnorrDecl" schnorrDecl
    schnorrIdealOnlyDeployed := ← depIdeal "schnorrIdealOnlyDecl" schnorrIdealOnlyDecl
    multiDrawIdealDeployed := ← depIdeal "multiDrawDecl" multiDrawDecl
    doubleApplyIdealDeployed := ← depIdeal "doubleApplyDecl" doubleApplyDecl
    loopSchnorrIdealDeployed := ← depIdeal "loopSchnorrDecl" loopSchnorrDecl
    branchingStreamingDeployed := ← dep "branchingStreamingDecl" branchingStreamingDecl
    schnorrCarriedDeployed := ← dep "schnorrCarriedDecl" schnorrCarriedDecl
    retryPlainDeployed := ← dep "retryPlainDecl" retryPlainDecl
    retryCompactDeployed := ← dep "retryCompactDecl" retryCompactDecl
    twoLawDeployed := ← mustOk "deploy twoLawDecl"
      (deploy twoLawEncoder admittedTwoLaw twoLawDecl)
    twoLawSwappedDeployed := ← mustOk "deploy twoLawSwappedDecl"
      (deploy twoLawEncoder admittedTwoLaw twoLawSwappedDecl)
  }

/-- Resolve a declaration's lines against the shared native suite program. -/
def SuiteEnv.linesOf (env : SuiteEnv) (declaration : Declaration) : Option (Lines deployVocab) :=
  (Declaration.resolve deployEncoder env.admittedSuite declaration).toOption.join

end Zkc.Core.Tests.CoreExec
