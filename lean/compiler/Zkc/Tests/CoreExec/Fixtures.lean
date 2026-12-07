import Zkc.Tests.Core.Deployment.Fixtures

/-!
Computable fixtures, declarations and the shared `SuiteEnv` of `zkc-core-tests`
(`ZkcCoreExecTests`).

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

/-- A suite with only the leaves of its unit layout (no `start`, `absorb`, `squeeze` or
decoder): a derived scheme over it has no lines in either world. -/
def toyIdealOnlySuite : ModuleRef where
  members := toyUnitLeaves

/-- Multi-draw Schnorr (`key = 201`): two consecutive verifier draws `c1`, `c2` with no
intervening prover message; verifies transcript state advances on squeeze. -/
def multiDrawProto : Definition deployVocab :=
  .protocol ⟨201⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨310⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨311⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨312⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨313⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨314⟩ [6] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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
          .op ⟨510⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
          .op ⟨511⟩ [3] (.compute [0] (.row .base)) [2],
          .op ⟨512⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
          .op ⟨513⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
          .op ⟨514⟩ [6] (.compute [0] (.row .mul)) [5, 0],
          .op ⟨515⟩ [7] (.compute [0] (.row .add)) [2, 6],
          .op ⟨516⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
          .op ⟨517⟩ [9] (.compute [1] (.row .base)) [8],
          .op ⟨518⟩ [10] (.compute [1] (.row .scale)) [5, 1],
          .op ⟨519⟩ [11] (.compute [1] (.row .plus)) [4, 10],
          .op ⟨520⟩ [12] (.compute [1] (.row .same)) [9, 11],
          .guard ⟨521⟩ [1] 12 .reject] [])
        (.mk [] [] [])] [])

/-- Single Schnorr sub-round (`key = 205`) invoked twice by `doubleApplyProto`. -/
def subRoundProto : Definition deployVocab :=
  .protocol ⟨205⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨710⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨711⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨712⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨713⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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

/-- Looped two-round Schnorr (`key = 207`): a scheme over a loop, with the samples of two
iterations apart. -/
def loopSchnorrProto : Definition deployVocab :=
  .protocol ⟨207⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .loop ⟨809⟩ [0, 1] (.fixed 2) [] [] (.mk [80] [
        .op ⟨810⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨811⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨812⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨813⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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
        .op ⟨910⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨911⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨912⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨913⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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
        .op ⟨942⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨943⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨944⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨945⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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

/-! ## Leaves of other layouts -/

/-- The naturals below `2^64`, the leaf at which a `nat` is read. -/
abbrev dWord : Ty DeployType := .fin Format.naturalBound

/-- A sequence of naturals, the units of a layout whose unit is a natural. -/
abbrev dNaturals : Ty DeployType := .seq .nat none

/-- `LayoutSlot.write` for `fin (2^64) : [fin (2^64)] → [[nat]]`, of a layout whose unit is a
natural: the number as one unit. -/
def fnWriteWord : Definition deployVocab :=
  .fn ⟨112⟩ [dWord] [dNaturals] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.owned .finToNat [dWord] []) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq .nat (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq .nat (some 1)] []) [2]] [3])

/-- What the reader of `fin (2^64)` gives. -/
abbrev wordOption : Ty DeployType := .variant optionKey (readAlternatives (V := deployVocab) dWord)

/-- `LayoutSlot.read` for `fin (2^64) : [[nat]] → [Option<(fin (2^64), nat)>]`: a first unit
below `2^64` is the number, with the count `1`; otherwise nothing. -/
def fnReadWord : Definition deployVocab :=
  .fn ⟨113⟩ [dNaturals] [wordOption] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [0]) [],
    .op ⟨2⟩ [2] (.owned .seqLength [dNaturals] []) [0],
    .op ⟨3⟩ [3] (.owned .natLess [] []) [1, 2],
    .choose ⟨4⟩ () 3 [4]
      (.mk [] [
        .op ⟨5⟩ [10] (.literal .nat [0]) [],
        .op ⟨6⟩ [11] (.owned .seqAt [dNaturals] []) [0, 10],
        .op ⟨7⟩ [12] (.literal .nat [Format.naturalBound]) [],
        .op ⟨8⟩ [13] (.owned .natLess [] []) [11, 12],
        .choose ⟨9⟩ () 13 [14]
          (.mk [] [
            .op ⟨10⟩ [20] (.owned .natBelow [dWord] []) [11],
            .op ⟨11⟩ [21] (.literal .nat [1]) [],
            .op ⟨12⟩ [22] (.owned .make [readPair dWord] []) [20, 21],
            .op ⟨13⟩ [23] (.owned .variant [wordOption] [0]) [22]] [23])
          (.mk [] [
            .op ⟨14⟩ [30] (.owned .make [.tuple .nil] []) [],
            .op ⟨15⟩ [31] (.owned .variant [wordOption] [1]) [30]] [31])] [14])
      (.mk [] [
        .op ⟨16⟩ [40] (.owned .make [.tuple .nil] []) [],
        .op ⟨17⟩ [41] (.owned .variant [wordOption] [1]) [40]] [41])] [4])

/-- A reader of a scalar that is not the writer's inverse: it reads the scalar and says that it
took no unit. -/
def fnMiscountScalar : Definition deployVocab :=
  byteReader ⟨114⟩ dScalar 11 .byteToScalar (count := 0)

/-- A layout whose unit is a natural, with the one leaf `fin (2^64)`. -/
def wordLayoutModule : ModuleRef where
  members := [(LayoutSlot.write, ⟨112⟩), (LayoutSlot.read, ⟨113⟩)]

/-- The fixtures' layout with the reader of a scalar that miscounts. -/
def miscountLayoutModule : ModuleRef where
  members := toyLayoutModule.members.map fun member =>
    if member = (LayoutSlot.read, ⟨105⟩) then (LayoutSlot.read, ⟨114⟩) else member

/-! ## A suite whose unit is a natural -/

/-- `SuiteSlot.absorb` over naturals: the state mixed with the units. -/
def fnAbsorbNaturals : Definition deployVocab :=
  .fn ⟨123⟩ [.nat, dNaturals] [.nat] false Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2] (.row .mixNaturals) [0, 1]] [2])

/-- A writer over naturals of a value that the row `toByte` makes a byte: the byte as one
natural. -/
def naturalWriter (key : Key) (τ : Ty DeployType) (toByte : Option DeployRow) :
    Definition deployVocab :=
  .fn key [τ] [dNaturals] false Summary.empty (.mk [0] (
    (match toByte with
      | some row => [.op ⟨1⟩ [1] (.row row) [0], .op ⟨2⟩ [2] (.owned .finToNat [dByte] []) [1]]
      | none => [.op ⟨2⟩ [2] (.owned .finToNat [dByte] []) [0]]) ++ [
    .op ⟨3⟩ [3] (.owned .seqFill [.seq .nat (some 1)] []) [2],
    .op ⟨4⟩ [4] (.owned .seqUnsized [.seq .nat (some 1)] []) [3]]) [4])

/-- A reader over naturals: a first natural below `bound` is the value that `convert` gives of
it, with the count `1`; otherwise nothing. -/
def naturalReader (key : Key) (τ : Ty DeployType) (bound : Nat)
    (convert : LocalRaw deployVocab) : Definition deployVocab :=
  .fn key [dNaturals] [readOption τ] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [0]) [],
    .op ⟨2⟩ [2] (.owned .seqLength [dNaturals] []) [0],
    .op ⟨3⟩ [3] (.owned .natLess [] []) [1, 2],
    .choose ⟨4⟩ () 3 [4]
      (.mk [] [
        .op ⟨5⟩ [11] (.owned .seqAt [dNaturals] []) [0, 1],
        .op ⟨6⟩ [12] (.literal .nat [bound]) [],
        .op ⟨7⟩ [13] (.owned .natLess [] []) [11, 12],
        .choose ⟨8⟩ () 13 [14]
          (.mk [] [
            .op ⟨9⟩ [20] convert [11],
            .op ⟨10⟩ [21] (.literal .nat [1]) [],
            .op ⟨11⟩ [22] (.owned .make [readPair τ] []) [20, 21],
            .op ⟨12⟩ [23] (.owned .variant [readOption τ] [0]) [22]] [23])
          (.mk [] (readNothing τ 13 30) [31])] [14])
      (.mk [] (readNothing τ 15 40) [41])] [4])

/-- `SuiteSlot.unitWrite` and `SuiteSlot.unitRead` of a byte over naturals. -/
def fnWriteByteNatural : Definition deployVocab := naturalWriter ⟨124⟩ dByte none
def fnReadByteNatural : Definition deployVocab :=
  naturalReader ⟨125⟩ dByte 256 (.owned .natBelow [dByte] [])

/-- `SuiteSlot.unitWrite` and `SuiteSlot.unitRead` of a point over naturals. -/
def fnWritePointNatural : Definition deployVocab := naturalWriter ⟨126⟩ dPoint (some .pointToByte)
def fnReadPointNatural : Definition deployVocab :=
  naturalReader ⟨127⟩ dPoint 23 (.row .natToPoint)

/-- `SuiteSlot.squeeze` over naturals at the count `1`: the state mixed with the natural `255`,
which is also the unit of the draw. -/
def fnSqueezeNatural : Definition deployVocab :=
  .fn ⟨128⟩ [.nat] [.tuple (.cons .nat (.cons (.seq .nat (some 1)) .nil))] false Summary.empty
    (.mk [0] [
      .op ⟨1⟩ [1] (.literal .nat [255]) [],
      .op ⟨2⟩ [2] (.owned .seqFill [.seq .nat (some 1)] []) [1],
      .op ⟨3⟩ [3] (.owned .seqUnsized [.seq .nat (some 1)] []) [2],
      .op ⟨4⟩ [4] (.row .mixNaturals) [0, 3],
      .op ⟨5⟩ [5] (.owned .seqFill [.seq .nat (some 1)] []) [4],
      .op ⟨6⟩ [6] (.owned .make [.tuple (.cons .nat (.cons (.seq .nat (some 1)) .nil))] [])
        [4, 5]] [6])

/-- `SuiteSlot.decode` of a scalar over naturals: the natural modulo `11`. -/
def fnDecodeScalarNatural : Definition deployVocab :=
  .fn ⟨129⟩ [.seq .nat (some 1)] [decodeOptionOf (V := deployVocab) dScalar] false
    Summary.empty (.mk [0] [
      .op ⟨1⟩ [1] (.owned .take [.seq .nat (some 1)] []) [0],
      .op ⟨2⟩ [2] (.row .natToScalar) [1],
      .op ⟨3⟩ [3] (.owned .variant [decodeOptionOf (V := deployVocab) dScalar] [0]) [2]] [3])

/-- A suite whose unit is a natural: the start of the fixtures' suite (a start reads the bytes
of the session whatever the unit), an absorption of naturals, the leaves of a unit layout of
naturals (`fin (2^64)`, a byte and a point, each as one natural), a `squeeze` and a decoder of
a scalar. The proof is still written in bytes, by the fixtures' layout. -/
def naturalSuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.absorb, ⟨123⟩),
    (SuiteSlot.unitWrite, ⟨112⟩), (SuiteSlot.unitRead, ⟨113⟩),
    (SuiteSlot.unitWrite, ⟨124⟩), (SuiteSlot.unitRead, ⟨125⟩),
    (SuiteSlot.unitWrite, ⟨126⟩), (SuiteSlot.unitRead, ⟨127⟩),
    (SuiteSlot.squeeze, ⟨128⟩), (SuiteSlot.decode, ⟨129⟩)]

/-! ## A scheme with coins of a composite type and of units -/

/-- Schnorr identification over two challenges of other laws (`key = 214`): the pair `c` of a
scalar and a Boolean, and two bytes `u` as they are drawn. The exponent is
`e = c.0 + u[0] + u[1]` (each byte modulo `11`); the prover sends the pair of the response
`z = r + e·w` and the Boolean `c.1`, and the verifier checks `g^z = A · Y^e` and the Boolean. -/
def compositeProto : Definition deployVocab :=
  .protocol ⟨214⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨10⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨11⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨12⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨13⟩ [5] (.event (.given (.coin .pair) 1 [0]) dPair) [],
      .op ⟨14⟩ [6] (.event (.given (.coin .units) 1 [0]) dTwoBytes) [],
      .op ⟨15⟩ [7] (.compute [0, 1] (.owned .get [dPair] [0])) [5],
      .op ⟨16⟩ [8] (.compute [0, 1] (.owned .get [dPair] [1])) [5],
      .op ⟨17⟩ [9, 10] (.compute [0, 1] (.owned .take [dTwoBytes] [])) [6],
      .op ⟨18⟩ [11] (.compute [0, 1] (.row .byteToScalar)) [9],
      .op ⟨19⟩ [12] (.compute [0, 1] (.row .byteToScalar)) [10],
      .op ⟨20⟩ [13] (.compute [0, 1] (.row .add)) [7, 11],
      .op ⟨21⟩ [14] (.compute [0, 1] (.row .add)) [13, 12],
      .op ⟨22⟩ [15] (.compute [0] (.row .mul)) [14, 0],
      .op ⟨23⟩ [16] (.compute [0] (.row .add)) [2, 15],
      .op ⟨24⟩ [17] (.compute [0] (.owned .make [dPair] [])) [16, 8],
      .op ⟨25⟩ [18] (.event (.flow .message 0 [1]) dPair) [17],
      .op ⟨26⟩ [19] (.compute [1] (.owned .get [dPair] [0])) [18],
      .op ⟨27⟩ [20] (.compute [1] (.owned .get [dPair] [1])) [18],
      .op ⟨28⟩ [21] (.compute [1] (.row .base)) [19],
      .op ⟨29⟩ [22] (.compute [1] (.row .scale)) [14, 1],
      .op ⟨30⟩ [23] (.compute [1] (.row .plus)) [4, 22],
      .op ⟨31⟩ [24] (.compute [1] (.row .same)) [21, 23],
      .guard ⟨32⟩ [1] 24 .reject,
      .op ⟨33⟩ [25] (.compute [1] (.owned .boolEqual [] [])) [20, 8],
      .guard ⟨34⟩ [1] 25 .reject] [])

/-- The prover sends the natural `2^exponent + offset`, which it computes, and the verifier
takes it (`key` given). -/
def naturalProto (key : Key) (exponent offset : Nat) : Definition deployVocab :=
  .protocol key 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨10⟩ [2] (.compute [0] (.literal .nat [2])) [],
      .op ⟨11⟩ [3] (.compute [0] (.literal .nat [exponent])) [],
      .op ⟨12⟩ [4] (.compute [0] (.owned .natPow [] [])) [2, 3],
      .op ⟨13⟩ [5] (.compute [0] (.literal .nat [offset])) [],
      .op ⟨14⟩ [6] (.compute [0] (.owned .natAdd [] [])) [4, 5],
      .op ⟨15⟩ [7] (.event (.flow .message 0 [1]) .nat) [6]] [])

/-- The prover sends `2^64`, a natural that does not cross. -/
def unfitNaturalProto : Definition deployVocab := naturalProto ⟨212⟩ 64 0

/-- The prover sends `2^64 - 1`, the largest natural that crosses. -/
def fitNaturalProto : Definition deployVocab := naturalProto ⟨213⟩ 63 (2 ^ 63 - 1)

/-- A commitment of the prover, then a choice whose first arm draws the challenge and takes
the response (`key = 290`): a message before a choice that draws. -/
def choiceAfterMessageProto : Definition deployVocab :=
  .protocol ⟨290⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨610⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨611⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨612⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨608⟩ [20] (.compute [0, 1] (.row .same)) [1, 1],
      .choose ⟨609⟩ [0, 1] 20 []
        (.mk [] [
          .op ⟨613⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
          .op ⟨614⟩ [6] (.compute [0] (.row .mul)) [5, 0],
          .op ⟨615⟩ [7] (.compute [0] (.row .add)) [2, 6],
          .op ⟨616⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
          .op ⟨617⟩ [9] (.compute [1] (.row .base)) [8],
          .op ⟨618⟩ [10] (.compute [1] (.row .scale)) [5, 1],
          .op ⟨619⟩ [11] (.compute [1] (.row .plus)) [4, 10],
          .op ⟨620⟩ [12] (.compute [1] (.row .same)) [9, 11],
          .guard ⟨621⟩ [1] 12 .reject] [])
        (.mk [] [] [])] [])

/-- A commitment, a guard of the verifier, then the challenge and the response (`key = 291`):
a guard between a message and the draw that follows it. -/
def guardBetweenProto : Definition deployVocab :=
  .protocol ⟨291⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨630⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨631⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨632⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨640⟩ [30] (.compute [1] (.row .same)) [4, 4],
      .guard ⟨641⟩ [1] 30 .reject,
      .op ⟨633⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨634⟩ [6] (.compute [0] (.row .mul)) [5, 0],
      .op ⟨635⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨636⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
      .op ⟨637⟩ [9] (.compute [1] (.row .base)) [8],
      .op ⟨638⟩ [10] (.compute [1] (.row .scale)) [5, 1],
      .op ⟨639⟩ [11] (.compute [1] (.row .plus)) [4, 10],
      .op ⟨642⟩ [12] (.compute [1] (.row .same)) [9, 11],
      .guard ⟨643⟩ [1] 12 .reject] [])

/-- The prover's attempt sends a commitment; after it the verifier draws a challenge, which
the prover sends back (`key = 292`): a message inside an attempt that a draw follows. -/
def attemptThenDrawProto : Definition deployVocab :=
  .protocol ⟨292⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨650⟩ [0] [] (.mk [50] [
        .op ⟨651⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨652⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨653⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3]] []),
      .op ⟨654⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨655⟩ [6] (.event (.flow .message 0 [1]) dScalar) [5]] [])

/-- The loop of two Schnorr rounds under an application (`key = 293`). -/
def loopAppliedProto : Definition deployVocab :=
  .protocol ⟨293⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.op ⟨660⟩ [] (.apply ⟨207⟩ [0, 1]) [0, 1]] [])

/-- The second half of a Schnorr round with the roles exchanged (`key = 294`): the role `0`
draws and checks, the role `1` responds. -/
def swappedRoundProto : Definition deployVocab :=
  .protocol ⟨294⟩ 2 [⟨dScalar, [1]⟩, ⟨dPoint, [0, 1]⟩, ⟨dScalar, [1]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1, 2, 3] [
      .op ⟨673⟩ [5] (.event (.given (.coin .scalar) 0 [1]) dScalar) [],
      .op ⟨674⟩ [6] (.compute [1] (.row .mul)) [5, 0],
      .op ⟨675⟩ [7] (.compute [1] (.row .add)) [2, 6],
      .op ⟨676⟩ [8] (.event (.flow .message 1 [0]) dScalar) [7],
      .op ⟨677⟩ [9] (.compute [0] (.row .base)) [8],
      .op ⟨678⟩ [10] (.compute [0] (.row .scale)) [5, 1],
      .op ⟨679⟩ [11] (.compute [0] (.row .plus)) [3, 10],
      .op ⟨680⟩ [12] (.compute [0] (.row .same)) [9, 11],
      .guard ⟨681⟩ [0] 12 .reject] [])

/-- A commitment, then that second half applied with the roles exchanged (`key = 295`): a
message before an application whose draw is the verifier's only under the application's
renaming. -/
def swapAfterMessageProto : Definition deployVocab :=
  .protocol ⟨295⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨670⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨671⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨672⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨682⟩ [] (.apply ⟨294⟩ [1, 0]) [0, 1, 2, 4]] [])

def deployTestProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [fnWriteWord, fnReadWord, fnMiscountScalar,
    fnAbsorbNaturals, fnWriteByteNatural, fnReadByteNatural, fnWritePointNatural,
    fnReadPointNatural, fnSqueezeNatural, fnDecodeScalarNatural, fnRecoverOther] ++ [
    schnorrProto, multiDrawProto, retrySchnorrProto, branchingProto,
    authoredSchnorrProto, subRoundProto, doubleApplyProto, loopSchnorrProto,
    verifierAttemptProto, abortOutsideTargetProto, pairProto, unfitNaturalProto,
    fitNaturalProto, compositeProto, blockRoundsProto, blocksAppliedProto, coinAbortProto,
    choiceAfterMessageProto, guardBetweenProto, attemptThenDrawProto, loopAppliedProto,
    swappedRoundProto, swapAfterMessageProto
  ]

/-- The Schnorr exchange at keys from `k` and names from `v`. -/
def schnorrRound (k v : Nat) : List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [v] (.event (.given (.coin .scalar) 0 []) dScalar) [],
  .op ⟨k + 1⟩ [v + 1] (.compute [0] (.row .base)) [v],
  .op ⟨k + 2⟩ [v + 2] (.event (.flow .message 0 [1]) dPoint) [v + 1],
  .op ⟨k + 3⟩ [v + 3] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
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
  samples := []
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
  samples := []
  grinds := []
  commits := []
  pins := []

def doubleApplyDecl : Declaration :=
  { schnorrDecl with key := ⟨13⟩, entry := ⟨206⟩ }

def doubleApplySamplesDecl : Declaration :=
  { doubleApplyDecl with key := ⟨14⟩, samples := [⟨109⟩] }

def loopSchnorrDecl : Declaration :=
  { schnorrDecl with key := ⟨15⟩, entry := ⟨207⟩ }

/-- The Schnorr declaration at another entry, under a key of its own. -/
def shapeDecl (key entry : Nat) : Declaration :=
  { schnorrDecl with key := ⟨key⟩, entry := ⟨entry⟩ }

def choiceAfterMessageDecl : Declaration := shapeDecl 90 290
def guardBetweenDecl : Declaration := shapeDecl 91 291
def attemptThenDrawDecl : Declaration := shapeDecl 92 292
def loopAppliedDecl : Declaration := shapeDecl 93 293
def swapAfterMessageDecl : Declaration := shapeDecl 95 295

def loopSchnorrSamplesDecl : Declaration :=
  { loopSchnorrDecl with key := ⟨16⟩, samples := [⟨109⟩] }

def schnorrIdealOnlyDecl : Declaration :=
  { schnorrDecl with key := ⟨5⟩, construction := .derived toyIdealOnlySuite none }

def branchingStreamingDecl : Declaration :=
  { schnorrDecl with key := ⟨6⟩, entry := ⟨203⟩ }

/-- The Schnorr scheme with its challenge carried in the proof, read as it comes. -/
def schnorrCarriedDecl : Declaration :=
  { schnorrDecl with key := ⟨30⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], []⟩ }

/-- The scheme that sends `2^64` under the layout whose unit is a natural. -/
def unfitNaturalDecl : Declaration :=
  { schnorrDecl with key := ⟨42⟩, entry := ⟨212⟩, layout := some ⟨wordLayoutModule, [], []⟩ }

/-- The scheme that sends `2^64 - 1` under the layout whose unit is a natural. -/
def fitNaturalDecl : Declaration :=
  { unfitNaturalDecl with key := ⟨43⟩, entry := ⟨213⟩ }

/-- The Schnorr scheme under the layout whose reader of a scalar miscounts. -/
def miscountDecl : Declaration :=
  { schnorrDecl with key := ⟨44⟩, layout := some ⟨miscountLayoutModule, [], []⟩ }

/-- The retried Schnorr scheme with its commitment recovered. -/
def retryCompactDecl : Declaration :=
  { retryPlainDecl with
    key := ⟨32⟩
    layout := some ⟨toyLayoutModule, [⟨[], ⟨413⟩⟩], [(⟨[], ⟨412⟩⟩, ⟨108⟩)]⟩ }

/-- The Schnorr scheme whose suite's unit is a natural. -/
def naturalSuiteDecl : Declaration :=
  { schnorrDecl with key := ⟨46⟩, construction := .derived naturalSuite none }

/-- The scheme with a coin of a composite type and a coin of units, under the layout with the
leaf of the index `fin 2`. -/
def compositeDecl : Declaration :=
  { schnorrDecl with key := ⟨45⟩, entry := ⟨214⟩, layout := some ⟨pairLayoutModule, [], []⟩ }

/-- The Schnorr scheme over the suite whose decoder of a scalar rejects a byte from `88` on,
with no declared bound: one draw for each value. -/
def rejectingDecl : Declaration :=
  { schnorrDecl with key := ⟨47⟩, construction := .derived rejectingSuite none }

/-- The same scheme with the bound `4` declared for that decoder. -/
def rejectingBoundDecl : Declaration :=
  { schnorrDecl with key := ⟨48⟩, construction := .derived rejectingBoundSuite none [(⟨122⟩, 4)] }

/-- The scheme of two challenges over the rejecting decoder with the bound `4`. -/
def rejectingMultiDrawDecl : Declaration :=
  { multiDrawDecl with key := ⟨49⟩, construction := .derived rejectingBoundSuite none [(⟨122⟩, 4)] }

/-- The Schnorr scheme with derived samples over the rejecting decoder with the bound `4`: the
nonce is decoded by it too. -/
def rejectingSamplesDecl : Declaration :=
  { rejectingBoundDecl with key := ⟨50⟩, samples := [⟨150⟩] }

/-! ## Distribution-aware two-law vocabulary (`uniform` vs `nonzero` on `.fin 11`) -/

inductive TwoLaw where
  | uniform
  | nonzero
deriving DecidableEq

inductive TwoLawRow where
  | mix
  | byteToNonZero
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
    | .byteToNonZero => ⟨[tlByte], [tlElem], .pure⟩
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
    | .byteToNonZero, rfl, .cons b .nil => some (.cons (1 + b % 10) .nil)
    | .fin11ToByte, rfl, .cons x .nil => some (.cons (x % 256) .nil)
    | .byteToFin11, rfl, .cons b .nil => some (.cons (b % 11) .nil)
    | .fin11Add, rfl, .cons a (.cons b .nil) => some (.cons ((a + b) % 11) .nil)
  inDomain _ _ _ _ := true
  defined key _ known args := by
    cases key <;> cases known
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
  total _ _ _ _ _ := rfl
  decides key _ known _ kind _ := by cases key <;> cases known <;> cases kind
  keeps key _ known args outs _ h := by
    cases key <;> cases known
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons b r => cases r; injection h with e; subst e; exact ⟨Nat.add_lt_add_left (Nat.mod_lt b (show 0 < 10 by decide)) 1, trivial⟩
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
    | .byteToNonZero => [1]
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

def tlFnAbsorb : Definition twoLawVocab := mixAbsorb .mix ⟨101⟩

def tlFnEncode : Definition twoLawVocab :=
  .fn ⟨102⟩ [tlElem] [tlBytes] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.row .fin11ToByte) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq tlByte (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq tlByte (some 1)] []) [2]] [3])

/-- The second vocabulary's `squeeze` at the count `1`. -/
def tlFnSqueeze : Definition twoLawVocab := mixSqueeze .mix ⟨103⟩ 1

/-- A decoder of one byte of the second vocabulary: the index that the row `convert` gives. -/
def tlDecoder (key : Key) (convert : TwoLawRow) : Definition twoLawVocab :=
  .fn key [.seq tlByte (some 1)] [decodeOptionOf (V := twoLawVocab) tlElem] false Summary.empty
    (.mk [0] [
      .op ⟨1⟩ [1] (.owned .take [.seq tlByte (some 1)] []) [0],
      .op ⟨2⟩ [2] (.row convert) [1],
      .op ⟨3⟩ [3] (.owned .variant [decodeOptionOf (V := twoLawVocab) tlElem] [0]) [2]] [3])

/-- The decoder of the law `uniform`: the byte modulo `11`. -/
def tlFnDecodeUniform : Definition twoLawVocab := tlDecoder ⟨104⟩ .byteToFin11

/-- The decoder of the law `nonzero`: one more than the byte modulo `10`. -/
def tlFnDecodeNonZero : Definition twoLawVocab := tlDecoder ⟨105⟩ .byteToNonZero

/-- What the reader of the index `fin 11` gives: the index with the number of units taken, or
nothing. -/
abbrev tlReadOption : Ty Empty := .variant optionKey (readAlternatives (V := twoLawVocab) tlElem)

/-- `LayoutSlot.read` for `fin 11 : [bytes] → [Option<(fin 11, nat)>]`: a first byte below `11`
is the index, with the count `1`; otherwise nothing. -/
def tlFnRead : Definition twoLawVocab :=
  .fn ⟨106⟩ [tlBytes] [tlReadOption] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [0]) [],
    .op ⟨2⟩ [2] (.owned .seqLength [tlBytes] []) [0],
    .op ⟨3⟩ [3] (.owned .natLess [] []) [1, 2],
    .choose ⟨4⟩ () 3 [4]
      (.mk [] [
        .op ⟨5⟩ [10] (.literal .nat [0]) [],
        .op ⟨6⟩ [11] (.owned .seqAt [tlBytes] []) [0, 10],
        .op ⟨7⟩ [12] (.owned .finToNat [tlByte] []) [11],
        .op ⟨8⟩ [13] (.literal .nat [11]) [],
        .op ⟨9⟩ [14] (.owned .natLess [] []) [12, 13],
        .choose ⟨10⟩ () 14 [15]
          (.mk [] [
            .op ⟨11⟩ [20] (.row .byteToFin11) [11],
            .op ⟨12⟩ [21] (.literal .nat [1]) [],
            .op ⟨13⟩ [22] (.owned .make [.tuple (.cons tlElem (.cons .nat .nil))] []) [20, 21],
            .op ⟨14⟩ [23] (.owned .variant [tlReadOption] [0]) [22]] [23])
          (.mk [] [
            .op ⟨15⟩ [30] (.owned .make [.tuple .nil] []) [],
            .op ⟨16⟩ [31] (.owned .variant [tlReadOption] [1]) [30]] [31])] [15])
      (.mk [] [
        .op ⟨17⟩ [40] (.owned .make [.tuple .nil] []) [],
        .op ⟨18⟩ [41] (.owned .variant [tlReadOption] [1]) [40]] [41])] [4])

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
    (SuiteSlot.unitWrite, ⟨107⟩), (SuiteSlot.unitRead, ⟨108⟩),
    (SuiteSlot.unitWrite, ⟨109⟩), (SuiteSlot.unitRead, ⟨110⟩),
    (SuiteSlot.unitWrite, ⟨102⟩), (SuiteSlot.unitRead, ⟨106⟩),
    (SuiteSlot.squeeze, ⟨103⟩)
  ]
  lawMembers := [
    (SuiteSlot.decode, twoLawEncoder.lawKey .uniform, ⟨104⟩),
    (SuiteSlot.decode, twoLawEncoder.lawKey .nonzero, ⟨105⟩)
  ]

def twoLawSuiteSwapped : ModuleRef where
  members := twoLawSuite.members
  lawMembers := [
    (SuiteSlot.decode, twoLawEncoder.lawKey .uniform, ⟨105⟩),
    (SuiteSlot.decode, twoLawEncoder.lawKey .nonzero, ⟨105⟩)
  ]

def twoLawSuiteIncomplete : ModuleRef where
  members := twoLawSuite.members
  lawMembers := [
    (SuiteSlot.decode, twoLawEncoder.lawKey .uniform, ⟨104⟩)
  ]

def twoLawLayout : ModuleRef where
  members := [
    (LayoutSlot.write, ⟨102⟩),
    (LayoutSlot.read, ⟨106⟩)
  ]

def twoLawProgram : NamedProgram twoLawVocab where
  definitions := [tlFnStart, tlFnAbsorb, tlFnEncode, tlFnSqueeze, tlFnDecodeUniform,
    tlFnDecodeNonZero, tlFnRead, wordLeafWriter ⟨107⟩, wordLeafReader ⟨108⟩,
    byteLeafWriter ⟨109⟩, byteLeafReader ⟨110⟩, twoLawProto]

def twoLawDecl : Declaration where
  key := ⟨1⟩
  entry := ⟨200⟩
  kinds := [.online, .online]
  construction := .derived twoLawSuite none
  prover := none
  layout := some ⟨twoLawLayout, [], []⟩
  retry := none
  samples := []
  grinds := []
  commits := []
  pins := []

def twoLawSwappedDecl : Declaration :=
  { twoLawDecl with construction := .derived twoLawSuiteSwapped none }

/-! ## The shared environment (admitted once per run) -/

structure SuiteEnv where
  admittedSuite : Admitted deployVocab
  admittedDag : Admitted deployVocab
  admittedTwoLaw : Admitted twoLawVocab

def mustOk {ε α : Type} (label : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw <| IO.userError s!"CoreExec fixture setup failed: {label}"

def SuiteEnv.build : IO SuiteEnv := do
  let admittedSuite ← mustOk "admit deployTestProgram" (admit deployTestProgram noAssociation)
  let admittedDag ← mustOk "admit dagTestProgram" (admit dagTestProgram noAssociation)
  let admittedTwoLaw ← mustOk "admit twoLawProgram" (admit twoLawProgram noAssociation)
  pure { admittedSuite, admittedDag, admittedTwoLaw }

/-- Resolve a declaration's lines against the shared native suite program. -/
def SuiteEnv.linesOf (env : SuiteEnv) (declaration : Declaration) : Option (Lines deployVocab) :=
  (Declaration.resolve deployEncoder env.admittedSuite declaration).toOption.join

end Zkc.Core.Tests.CoreExec
