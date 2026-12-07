import Zkc.Core.Format.Canonical
import Zkc.Core.Program.Positional
import Zkc.Core.Scheme.Lines
import Zkc.Core.Run.Execute
import Zkc.Core.Admission.Admit
import Zkc.Core.Admission.Theorems
import Zkc.Tests.Core.Consumers

/-!
Computable shared models, suite/layout functions, witness protocols, and declarations for Core
deployment tests. Intentionally contains zero `noncomputable` declarations and no `Zkc.Kernel`
dependency so it is shared cleanly by both the kernel-audited mathematical witnesses
(`ZkcCoreTests`) and the native finite-model execution driver (`ZkcCoreExecTests`).

Includes:
- Toy Schnorr vocabulary (`deployVocab`) and multiplicative subgroup model (`deployModel`,
  `q = 11`, `p = 23`).
- Suite, layout, recovery, and deterministic sampling functions (`suiteAndLayoutDefs`).
- Core witness protocols (`schnorrProto`, `retrySchnorrProto`) and the depth-8 diamond-DAG
  subprotocol chain (`dagTestProgram`).
- Basic input and unit helpers.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

-- Compute concrete protocol runs by kernel reduction in tests.
unseal Zkc.Core.fnMeaning Zkc.Core.roleMeaning Zkc.Core.protocolMeaning

set_option maxRecDepth 16000

/-! ## Toy Schnorr vocabulary and concrete models (`q = 11`) -/

inductive DeployType where
  | scalar
  | point
deriving DecidableEq

inductive DeployRow where
  | base
  | add
  | mul
  | scale
  | plus
  | negScale
  | same
  | sameScalar
  | scalarToByte
  | byteToScalar
  | pointToByte
  | byteToPoint
  | mix
  | squeezeScalar
  | natToScalar
  | byteToBit
  | mixNaturals
  | natToPoint
deriving DecidableEq

/-- The laws of the coins: a scalar; the pair of a scalar and a Boolean; two bytes as they are
drawn. -/
inductive DeployLaw where
  | scalar
  | pair
  | units
deriving DecidableEq

abbrev dScalar : Ty DeployType := .nominal .scalar
abbrev dPoint : Ty DeployType := .nominal .point
abbrev dByte : Ty DeployType := .fin 256
abbrev dBytes : Ty DeployType := .seq dByte none
/-- The index `fin 2`: the leaf of a Boolean and of the tag of a variant of two alternatives. -/
abbrev dBit : Ty DeployType := .fin 2
/-- The pair of a scalar and a Boolean: a type that is not one leaf. Its format is the
scalar's leaf followed by the leaf of the index `fin 2`. -/
abbrev dPair : Ty DeployType := .tuple (.cons dScalar (.cons .bool .nil))
/-- Two bytes: the units of one draw of two. -/
abbrev dTwoBytes : Ty DeployType := .seq dByte (some 2)

/-- What each law gives: a scalar, the pair, and two bytes. -/
@[reducible] def deployLaw : DeployLaw → Ty DeployType
  | .scalar => dScalar
  | .pair => dPair
  | .units => dTwoBytes

/-- A vocabulary with a prime-order group, byte codecs, and a transcript sponge. -/
def deployVocab : Vocabulary where
  TypeKey := DeployType
  RowKey := DeployRow
  LawKey := DeployLaw
  row r := some <| match r with
    | .base => ⟨[dScalar], [dPoint], .pure⟩
    | .add => ⟨[dScalar, dScalar], [dScalar], .pure⟩
    | .mul => ⟨[dScalar, dScalar], [dScalar], .pure⟩
    | .scale => ⟨[dScalar, dPoint], [dPoint], .pure⟩
    | .plus => ⟨[dPoint, dPoint], [dPoint], .pure⟩
    | .negScale => ⟨[dScalar, dPoint], [dPoint], .pure⟩
    | .same => ⟨[dPoint, dPoint], [.bool], .pure⟩
    | .sameScalar => ⟨[dScalar, dScalar], [.bool], .pure⟩
    | .scalarToByte => ⟨[dScalar], [dByte], .pure⟩
    | .byteToScalar => ⟨[dByte], [dScalar], .pure⟩
    | .pointToByte => ⟨[dPoint], [dByte], .pure⟩
    | .byteToPoint => ⟨[dByte], [dPoint], .pure⟩
    | .mix => ⟨[.nat, dBytes], [.nat], .pure⟩
    | .squeezeScalar => ⟨[.nat, dBytes], [dScalar, .nat], .pure⟩
    | .natToScalar => ⟨[.nat], [dScalar], .pure⟩
    | .byteToBit => ⟨[dByte], [.fin 2], .pure⟩
    | .mixNaturals => ⟨[.nat, .seq .nat none], [.nat], .pure⟩
    | .natToPoint => ⟨[.nat], [dPoint], .pure⟩
  law l := some ⟨[], deployLaw l⟩
  literal _ _ := true
  decided key _ _ found kind := by cases key <;> cases found <;> cases kind

/-- Modular exponentiation `(base ^ exp) % modulus`. -/
def powMod (base : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | exp + 1, m => (base * powMod base exp m) % m

theorem powMod_lt (base exp m : Nat) (hm : 0 < m) : powMod base exp m < m := by
  cases exp with
  | zero => exact Nat.mod_lt 1 hm
  | succ _ => exact Nat.mod_lt _ hm

/-- Simple deterministic polynomial sponge state update for testing Fiat–Shamir binding. -/
def mixBytes (acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: rest => mixBytes ((acc * 131 + b + 31) % 65521) rest

/-- Concrete model for `deployVocab` (`q = 11`, `p = 23`, generator `g = 2`). -/
def deployModel : Model deployVocab where
  Carrier
    | .scalar => Nat
    | .point => Nat
  valid
    | .scalar, x => x < 11
    | .point, y => y < 23
  literal
    | .scalar, n => some (n % 11)
    | .point, n => some (n % 23)
  apply key _ known args :=
    match key, known, args with
    | .base, rfl, .cons s .nil => some (.cons (powMod 2 s 23) .nil)
    | .add, rfl, .cons a (.cons b .nil) => some (.cons ((a + b) % 11) .nil)
    | .mul, rfl, .cons a (.cons b .nil) => some (.cons ((a * b) % 11) .nil)
    | .scale, rfl, .cons s (.cons p .nil) => some (.cons (powMod p s 23) .nil)
    | .plus, rfl, .cons a (.cons b .nil) => some (.cons ((a * b) % 23) .nil)
    | .negScale, rfl, .cons s (.cons p .nil) => some (.cons (powMod p ((11 - s % 11) % 11) 23) .nil)
    | .same, rfl, .cons a (.cons b .nil) => some (.cons (decide (a = b)) .nil)
    | .sameScalar, rfl, .cons a (.cons b .nil) => some (.cons (decide (a = b)) .nil)
    | .scalarToByte, rfl, .cons s .nil => some (.cons (s % 256) .nil)
    | .byteToScalar, rfl, .cons b .nil => some (.cons (b % 11) .nil)
    | .pointToByte, rfl, .cons p .nil => some (.cons (p % 256) .nil)
    | .byteToPoint, rfl, .cons b .nil => some (.cons (b % 23) .nil)
    | .mix, rfl, .cons st (.cons bs .nil) => some (.cons (mixBytes st bs) .nil)
    | .squeezeScalar, rfl, .cons st (.cons lbl .nil) =>
        let st' := mixBytes st (0xFF :: lbl)
        some (.cons (st' % 11) (.cons st' .nil))
    | .natToScalar, rfl, .cons n .nil => some (.cons (n % 11) .nil)
    | .byteToBit, rfl, .cons b .nil => some (.cons (b % 2) .nil)
    | .mixNaturals, rfl, .cons st (.cons ns .nil) => some (.cons (mixBytes st ns) .nil)
    | .natToPoint, rfl, .cons n .nil => some (.cons (n % 23) .nil)
  inDomain _ _ _ _ := true
  defined key _ known args := by
    cases key <;> cases known
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r; rfl
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; rfl
    · cases args with | cons _ r => cases r; rfl
  total _ _ _ _ _ := rfl
  decides key _ known _ kind _ := by cases key <;> cases known <;> cases kind
  keeps key _ known args outs _ h := by
    cases key <;> cases known
    · cases args with | cons s r => cases r; injection h with e; subst e; exact ⟨powMod_lt 2 s 23 (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons s r => cases r with | cons p r2 => cases r2; injection h with e; subst e; exact ⟨powMod_lt p s 23 (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons s r => cases r with | cons p r2 => cases r2; injection h with e; subst e; exact ⟨powMod_lt p _ 23 (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial, trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
  literals key n _ := by
    cases key
    · exact ⟨n % 11, rfl, Nat.mod_lt _ (by decide)⟩
    · exact ⟨n % 23, rfl, Nat.mod_lt _ (by decide)⟩
  support law _ known _ v :=
    match law, known with
    | .scalar, rfl => v < 11
    | .pair, rfl => v.1 < 11 ∧ True ∧ True
    | .units, rfl => (∀ b, b ∈ v → b < 256) ∧ (∀ n, some 2 = some n → v.length = n)
  supported law _ known _ _ _ h := by
    cases law <;> cases known <;> exact h

/-- Lawful nominal codecs for `deployModel`. -/
def deployCodecs : Codecs deployModel where
  format
    | .scalar => Format.bounded (canonicalNatural 11) 11 .unfit .unread
    | .point => Format.bounded (canonicalNatural 23) 23 .unfit .unread
  lawful
    | .scalar => ⟨Format.bounded_readsBack (canonicalNatural_readsBack 11),
        Format.bounded_onlyWritten (canonicalNatural_onlyWritten 11)⟩
    | .point => ⟨Format.bounded_readsBack (canonicalNatural_readsBack 23),
        Format.bounded_onlyWritten (canonicalNatural_onlyWritten 23)⟩
  bytes
    | .scalar =>
        (Format.bounded_writes
          (Format.Writes.of (canonicalNatural_readsBack 11) (canonicalNatural_bytes 11))).units
    | .point =>
        (Format.bounded_writes
          (Format.Writes.of (canonicalNatural_readsBack 23) (canonicalNatural_bytes 23))).units

/-- Vocabulary encoder for `deployVocab`. -/
def deployEncoder : VocabEncoder deployVocab where
  typeKey
    | .scalar => [0]
    | .point => [1]
  rowKey
    | .base => [0]
    | .add => [1]
    | .mul => [2]
    | .scale => [3]
    | .plus => [4]
    | .negScale => [5]
    | .same => [6]
    | .sameScalar => [7]
    | .scalarToByte => [8]
    | .byteToScalar => [9]
    | .pointToByte => [10]
    | .byteToPoint => [11]
    | .mix => [12]
    | .squeezeScalar => [13]
    | .natToScalar => [14]
    | .byteToBit => [15]
    | .mixNaturals => [16]
    | .natToPoint => [17]
  lawKey
    | .scalar => [0]
    | .pair => [1]
    | .units => [2]

theorem deployEncoder_injective : deployEncoder.Injective := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ h; cases k₁ <;> cases k₂ <;> cases h <;> rfl
  · intro k₁ k₂ h; cases k₁ <;> cases k₂ <;> cases h <;> rfl
  · intro k₁ k₂ h; cases k₁ <;> cases k₂ <;> cases h <;> rfl

/-! ## Members over bytes, for any vocabulary

Functions of the core's own operations, with no row of a vocabulary except the mixing row
that a suite's state is updated by: the leaves of the index types that a label's composition
reads (`fin (2^64)`, the length of a collection with no size, and `fin 256`, a byte), and the
suite's absorption and `squeeze` over a mixing row `[nat, bytes] → [nat]`. -/

section
variable {V : Vocabulary}

/-- The key of the program's declaration of the variant that a leaf's reader gives: the
source's `Option<(τ, nat)>`. -/
def optionKey : Key := ⟨900⟩

/-- The key of the program's declaration of the variant that a decoder gives: the source's
`Option<τ>`. -/
def decodeKey : Key := ⟨901⟩

/-- A byte, the unit of the fixtures' layouts and suites. -/
abbrev byteOf (V : Vocabulary) : V.Ty := .fin 256

/-- Bytes with no size. -/
abbrev bytesOf (V : Vocabulary) : V.Ty := .seq (byteOf V) none

/-- `fin (2^64)`, the leaf at which a `nat` and the length of a collection with no size are
read. -/
abbrev wordOf (V : Vocabulary) : V.Ty := .fin Format.naturalBound

/-- What a leaf's reader gives at a type. -/
abbrev readOptionOf (τ : V.Ty) : V.Ty := .variant optionKey (readAlternatives τ)

/-- What a decoder gives at a type. -/
abbrev decodeOptionOf (τ : V.Ty) : V.Ty := .variant decodeKey (decodeAlternatives τ)

/-- The reader's alternative `none`, as the rest of a region. -/
def readNothing (τ : V.Ty) (key : Nat) (name : Nat) :
    List (Instruction (LocalRaw V) Unit) :=
  [.op ⟨key⟩ [name] (.owned .make [.tuple .nil] []) [],
    .op ⟨key + 1⟩ [name + 1] (.owned .variant [readOptionOf τ] [1]) [name]]

/-- The writer of `fin (2^64)` over bytes: the number as eight bytes, the most significant
first. -/
def wordLeafWriter (key : Key) : Definition V :=
  .fn key [wordOf V] [bytesOf V] false Summary.empty (.mk [0] (
    [.op ⟨1⟩ [1] (.owned .finToNat [wordOf V] []) [0],
     .op ⟨2⟩ [2] (.literal .nat [256]) []] ++
    (List.range 8).flatMap (fun k => [
      .op ⟨10 + 4 * k⟩ [10 + 4 * k] (.literal .nat [256 ^ (7 - k)]) [],
      .op ⟨11 + 4 * k⟩ [11 + 4 * k] (.owned .natDiv [] []) [1, 10 + 4 * k],
      .op ⟨12 + 4 * k⟩ [12 + 4 * k] (.owned .natRem [] []) [11 + 4 * k, 2],
      .op ⟨13 + 4 * k⟩ [13 + 4 * k] (.owned .natBelow [byteOf V] []) [12 + 4 * k]]) ++
    [.op ⟨50⟩ [50] (.owned .make [.seq (byteOf V) (some 8)] [])
        ((List.range 8).map fun k => 13 + 4 * k),
     .op ⟨51⟩ [51] (.owned .seqUnsized [.seq (byteOf V) (some 8)] []) [50]]) [51])

/-- The reader of `fin (2^64)` over bytes: eight bytes, the most significant first, with the
count `8`; fewer than eight bytes give nothing. -/
def wordLeafReader (key : Key) : Definition V :=
  .fn key [bytesOf V] [readOptionOf (wordOf V)] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [8]) [],
    .op ⟨2⟩ [2] (.owned .seqLength [bytesOf V] []) [0],
    .op ⟨3⟩ [3] (.owned .natLess [] []) [2, 1],
    .op ⟨4⟩ [4] (.owned .boolNot [] []) [3],
    .choose ⟨5⟩ () 4 [5]
      (.mk [] (
        [.op ⟨6⟩ [6] (.literal .nat [0]) [],
         .op ⟨7⟩ [7] (.owned .seqSlice [bytesOf V, .seq (byteOf V) (some 8)] []) [0, 6, 1],
         .op ⟨8⟩ [8] (.literal .nat [256]) [],
         .op ⟨9⟩ [1999] (.literal .nat [0]) []] ++
        (List.range 8).flatMap (fun k => [
          .op ⟨100 + 10 * k⟩ [100 + 10 * k] (.literal .nat [k]) [],
          .op ⟨101 + 10 * k⟩ [101 + 10 * k] (.owned .seqAt [.seq (byteOf V) (some 8)] [])
            [7, 100 + 10 * k],
          .op ⟨102 + 10 * k⟩ [102 + 10 * k] (.owned .finToNat [byteOf V] []) [101 + 10 * k],
          .op ⟨103 + 10 * k⟩ [103 + 10 * k] (.literal .nat [7 - k]) [],
          .op ⟨104 + 10 * k⟩ [104 + 10 * k] (.owned .natPow [] []) [8, 103 + 10 * k],
          .op ⟨105 + 10 * k⟩ [105 + 10 * k] (.owned .natMul [] [])
            [102 + 10 * k, 104 + 10 * k],
          .op ⟨106 + 10 * k⟩ [2000 + k] (.owned .natAdd [] [])
            [if k = 0 then 1999 else 2000 + (k - 1), 105 + 10 * k]]) ++
        [.op ⟨190⟩ [190] (.owned .natBelow [wordOf V] []) [2007],
         .op ⟨191⟩ [191] (.owned .make [.tuple (.cons (wordOf V) (.cons .nat .nil))] [])
           [190, 1],
         .op ⟨192⟩ [192] (.owned .variant [readOptionOf (wordOf V)] [0]) [191]]) [192])
      (.mk [] (readNothing (wordOf V) 193 300) [301])] [5])

/-- The writer of a byte, the leaf `fin 256` over bytes: the byte as it is. -/
def byteLeafWriter (key : Key) : Definition V :=
  .fn key [byteOf V] [bytesOf V] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.owned .seqFill [.seq (byteOf V) (some 1)] []) [0],
    .op ⟨2⟩ [2] (.owned .seqUnsized [.seq (byteOf V) (some 1)] []) [1]] [2])

/-- The reader of a byte: the first byte, with the count `1`; no byte gives nothing. -/
def byteLeafReader (key : Key) : Definition V :=
  .fn key [bytesOf V] [readOptionOf (byteOf V)] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [0]) [],
    .op ⟨2⟩ [2] (.owned .seqLength [bytesOf V] []) [0],
    .op ⟨3⟩ [3] (.owned .natLess [] []) [1, 2],
    .choose ⟨4⟩ () 3 [4]
      (.mk [] [
        .op ⟨5⟩ [10] (.owned .seqAt [bytesOf V] []) [0, 1],
        .op ⟨6⟩ [11] (.literal .nat [1]) [],
        .op ⟨7⟩ [12] (.owned .make [.tuple (.cons (byteOf V) (.cons .nat .nil))] []) [10, 11],
        .op ⟨8⟩ [13] (.owned .variant [readOptionOf (byteOf V)] [0]) [12]] [13])
      (.mk [] (readNothing (byteOf V) 9 20) [21])] [4])

/-- A suite's absorption over a mixing row: the state mixed with the units. -/
def mixAbsorb (mix : V.RowKey) (key : Key) : Definition V :=
  .fn key [.nat, bytesOf V] [.nat] false Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2] (.row mix) [0, 1]] [2])

/-- What a `squeeze` of a count gives: the state and the bytes of the draw. -/
abbrev squeezedOf (V : Vocabulary) (count : Nat) : V.Ty :=
  .tuple (.cons .nat (.cons (.seq (byteOf V) (some count)) .nil))

/-- **A suite's `squeeze` at a count over a mixing row**: for each byte of the draw, the state
mixed with the byte `255`, and the byte is that state modulo `256`. -/
def mixSqueeze (mix : V.RowKey) (key : Key) (count : Nat) : Definition V :=
  .fn key [.nat] [squeezedOf V count] false Summary.empty (.mk [0] (
    [.op ⟨1⟩ [1] (.literal .nat [255]) [],
     .op ⟨2⟩ [2] (.owned .natBelow [byteOf V] []) [1],
     .op ⟨3⟩ [3] (.owned .seqFill [.seq (byteOf V) (some 1)] []) [2],
     .op ⟨4⟩ [4] (.owned .seqUnsized [.seq (byteOf V) (some 1)] []) [3],
     .op ⟨5⟩ [5] (.literal .nat [256]) []] ++
    (List.range count).flatMap (fun k => [
      .op ⟨10 + 3 * k⟩ [100 + k + 1] (.row mix) [if k = 0 then 0 else 100 + k, 4],
      .op ⟨11 + 3 * k⟩ [200 + k] (.owned .natRem [] []) [100 + k + 1, 5],
      .op ⟨12 + 3 * k⟩ [300 + k] (.owned .natBelow [byteOf V] []) [200 + k]]) ++
    [.op ⟨400⟩ [400] (.owned .make [.seq (byteOf V) (some count)] [])
        ((List.range count).map fun k => 300 + k),
     .op ⟨401⟩ [401] (.owned .make [squeezedOf V count] [])
        [if count = 0 then 0 else 100 + count, 400]]) [401])

end

/-- The suite's state after the byte `255` is mixed in, the state of a `squeeze`'s draw of one
byte; its byte is that state modulo `256`. The reference of the schedule in the rows. -/
def squeezeStep (state : Nat) : Nat := mixBytes state [255]


/-! ## Suite, layout, recovery, and sample functions (`ModuleRef` targets) -/

/-- `SuiteSlot.start : [bytes] → [nat]`. -/
def fnStart : Definition deployVocab :=
  .fn ⟨100⟩ [dBytes] [.nat] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [1]) [],
    .op ⟨2⟩ [2] (.row .mix) [1, 0]] [2])

/-- `SuiteSlot.absorb : [nat, bytes] → [nat]`: the state mixed with the units. -/
def fnAbsorb : Definition deployVocab := mixAbsorb .mix ⟨101⟩

/-- `LayoutSlot.write` and `SuiteSlot.unitWrite` for `scalar : [scalar] → [bytes]`. -/
def fnEncodeScalar : Definition deployVocab :=
  .fn ⟨102⟩ [dScalar] [dBytes] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.row .scalarToByte) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq dByte (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq dByte (some 1)] []) [2]] [3])

/-- `LayoutSlot.write` and `SuiteSlot.unitWrite` for `point : [point] → [bytes]`. -/
def fnEncodePoint : Definition deployVocab :=
  .fn ⟨103⟩ [dPoint] [dBytes] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.row .pointToByte) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq dByte (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq dByte (some 1)] []) [2]] [3])

/-- `SuiteSlot.squeeze` at the count `1`: `[nat] → [(nat, [byte; 1])]`. -/
def fnSqueezeOne : Definition deployVocab := mixSqueeze .mix ⟨104⟩ 1

/-- `SuiteSlot.squeeze` at the count `2`: `[nat] → [(nat, [byte; 2])]`. -/
def fnSqueezeTwo : Definition deployVocab := mixSqueeze .mix ⟨121⟩ 2

/-- `SuiteSlot.squeeze` at the count `4`: `[nat] → [(nat, [byte; 4])]`, the reach of a scalar
over the rejecting decoder with the bound `4`. -/
def fnSqueezeFour : Definition deployVocab := mixSqueeze .mix ⟨151⟩ 4

/-- `SuiteSlot.unitWrite` and `SuiteSlot.unitRead` for `fin (2^64)`, the length of a label. -/
def fnWriteLength : Definition deployVocab := wordLeafWriter ⟨115⟩
def fnReadLength : Definition deployVocab := wordLeafReader ⟨116⟩

/-- `SuiteSlot.unitWrite` and `SuiteSlot.unitRead` for `fin 256`, a byte of a label. -/
def fnWriteByte : Definition deployVocab := byteLeafWriter ⟨117⟩
def fnReadByte : Definition deployVocab := byteLeafReader ⟨118⟩

/-- A decoder of one byte that gives a value for every byte: the value that the row `convert`
gives of it. -/
def byteDecoder (key : Key) (τ : Ty DeployType) (convert : DeployRow) : Definition deployVocab :=
  .fn key [.seq dByte (some 1)] [decodeOptionOf (V := deployVocab) τ] false Summary.empty
    (.mk [0] [
      .op ⟨1⟩ [1] (.owned .take [.seq dByte (some 1)] []) [0],
      .op ⟨2⟩ [2] (.row convert) [1],
      .op ⟨3⟩ [3] (.owned .variant [decodeOptionOf (V := deployVocab) τ] [0]) [2]] [3])

/-- A decoder of one byte that gives nothing for a byte from `bound` on: below it, the value
that the row `convert` gives of the byte. -/
def byteDecoderBelow (key : Key) (τ : Ty DeployType) (convert : DeployRow) (bound : Nat) :
    Definition deployVocab :=
  .fn key [.seq dByte (some 1)] [decodeOptionOf (V := deployVocab) τ] false Summary.empty
    (.mk [0] [
      .op ⟨1⟩ [1] (.owned .take [.seq dByte (some 1)] []) [0],
      .op ⟨2⟩ [2] (.owned .finToNat [dByte] []) [1],
      .op ⟨3⟩ [3] (.literal .nat [bound]) [],
      .op ⟨4⟩ [4] (.owned .natLess [] []) [2, 3],
      .choose ⟨5⟩ () 4 [5]
        (.mk [] [
          .op ⟨6⟩ [10] (.row convert) [1],
          .op ⟨7⟩ [11] (.owned .variant [decodeOptionOf (V := deployVocab) τ] [0]) [10]] [11])
        (.mk [] [
          .op ⟨8⟩ [20] (.owned .make [.tuple .nil] []) [],
          .op ⟨9⟩ [21] (.owned .variant [decodeOptionOf (V := deployVocab) τ] [1]) [20]] [21])]
      [5])

/-- `SuiteSlot.decode` of a scalar: the byte modulo `11`, for every byte. -/
def fnDecodeScalar : Definition deployVocab := byteDecoder ⟨119⟩ dScalar .byteToScalar

/-- `SuiteSlot.decode` of the index `fin 2`, which a Boolean is drawn as: the byte modulo `2`. -/
def fnDecodeBit : Definition deployVocab := byteDecoder ⟨120⟩ dBit .byteToBit

/-- `SuiteSlot.decode` of a scalar by rejection: a byte below `88 = 8 · 11` is the scalar of
the byte modulo `11`, and a byte from `88` on gives nothing. -/
def fnDecodeScalarBelow : Definition deployVocab :=
  byteDecoderBelow ⟨122⟩ dScalar .byteToScalar 88

/-- What a leaf's reader gives at a type: the value with the number of units that it took, or
nothing. -/
abbrev readOption (τ : Ty DeployType) : Ty DeployType :=
  .variant optionKey (readAlternatives (V := deployVocab) τ)

/-- The value with the number of units taken, the first alternative of `readOption τ`. -/
abbrev readPair (τ : Ty DeployType) : Ty DeployType := .tuple (.cons τ (.cons .nat .nil))

/-- A leaf's reader of one byte: where the units have a first byte below `bound`, the value
that the row `convert` gives of it, with the count `count`, which is `1` for an honest reader;
otherwise nothing. -/
def byteReader (key : Key) (τ : Ty DeployType) (bound : Nat) (convert : DeployRow)
    (count : Nat := 1) : Definition deployVocab :=
  .fn key [dBytes] [readOption τ] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [0]) [],
    .op ⟨2⟩ [2] (.owned .seqLength [dBytes] []) [0],
    .op ⟨3⟩ [3] (.owned .natLess [] []) [1, 2],
    .choose ⟨4⟩ () 3 [4]
      (.mk [] [
        .op ⟨5⟩ [10] (.literal .nat [0]) [],
        .op ⟨6⟩ [11] (.owned .seqAt [dBytes] []) [0, 10],
        .op ⟨7⟩ [12] (.owned .finToNat [dByte] []) [11],
        .op ⟨8⟩ [13] (.literal .nat [bound]) [],
        .op ⟨9⟩ [14] (.owned .natLess [] []) [12, 13],
        .choose ⟨10⟩ () 14 [15]
          (.mk [] [
            .op ⟨11⟩ [20] (.row convert) [11],
            .op ⟨12⟩ [21] (.literal .nat [count]) [],
            .op ⟨13⟩ [22] (.owned .make [readPair τ] []) [20, 21],
            .op ⟨14⟩ [23] (.owned .variant [readOption τ] [0]) [22]] [23])
          (.mk [] [
            .op ⟨15⟩ [30] (.owned .make [.tuple .nil] []) [],
            .op ⟨16⟩ [31] (.owned .variant [readOption τ] [1]) [30]] [31])] [15])
      (.mk [] [
        .op ⟨17⟩ [40] (.owned .make [.tuple .nil] []) [],
        .op ⟨18⟩ [41] (.owned .variant [readOption τ] [1]) [40]] [41])] [4])

/-- `LayoutSlot.read` for `scalar : [bytes] → [Option<(scalar, nat)>]`: a first byte below
`11` is the scalar, with the count `1`; a proof that has no first byte, or one that is not
below `11`, gives nothing. -/
def fnReadScalar : Definition deployVocab :=
  byteReader ⟨105⟩ dScalar 11 .byteToScalar

/-- `LayoutSlot.read` for `point : [bytes] → [Option<(point, nat)>]`: a first byte below `23`
is the point, with the count `1`; otherwise nothing. -/
def fnReadPoint : Definition deployVocab :=
  byteReader ⟨106⟩ dPoint 23 .byteToPoint

/-- `LayoutSlot.write` for the index `fin 2 : [fin 2] → [bytes]`, the leaf of a Boolean and of
the tag of a variant of two alternatives: the index as one byte. -/
def fnWriteBit : Definition deployVocab :=
  .fn ⟨110⟩ [dBit] [dBytes] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.owned .finWiden [dBit, dByte] []) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq dByte (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq dByte (some 1)] []) [2]] [3])

/-- `LayoutSlot.read` for the index `fin 2 : [bytes] → [Option<(fin 2, nat)>]`: a first byte
below `2` is the index, with the count `1`; otherwise nothing. -/
def fnReadBit : Definition deployVocab :=
  byteReader ⟨111⟩ dBit 2 .byteToBit

/-- `LayoutSlot.equal` for `scalar : [scalar, scalar] → [bool]`. -/
def fnEqScalar : Definition deployVocab :=
  .fn ⟨107⟩ [dScalar, dScalar] [.bool] false Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2] (.row .sameScalar) [0, 1]] [2])

/-- Compact Schnorr recovery: `A = g^z * Y^(-c)` from `(Y : point, c : scalar, z : scalar)`. -/
def fnRecoverCommit : Definition deployVocab :=
  .fn ⟨108⟩ [dPoint, dScalar, dScalar] [dPoint] false Summary.empty (.mk [0, 1, 2] [
    .op ⟨1⟩ [3] (.row .base) [2],
    .op ⟨2⟩ [4] (.row .negScale) [1, 0],
    .op ⟨3⟩ [5] (.row .plus) [3, 4]] [5])

/-- A definition with the signature of a recovery of the commitment that gives the
statement's point, which is the commitment only on a run whose nonce is the witness.
`[Y : point, c : scalar, z : scalar] → [point]`, as `fnRecoverCommit`. -/
def fnRecoverOther : Definition deployVocab :=
  .fn ⟨140⟩ [dPoint, dScalar, dScalar] [dPoint] false Summary.empty (.mk [0, 1, 2] [] [0])

/-- **Deterministic sample derivation at a count**, bound to the witness, the statement, the
session, the place and the attempt: `[w : scalar, Y : point, sess : bytes, place : bytes,
att : nat] → [[byte; count]]`, whose byte numbered `i` is that of
`mix(mix(w, sess) + Y, place) + 17 · att + 101 · i` modulo `256` (`sampleByte`). -/
def sampleFn (key : Key) (count : Nat) : Definition deployVocab :=
  .fn key [dScalar, dPoint, dBytes, dBytes, .nat] [.seq dByte (some count)] false
    Summary.empty
    (.mk [0, 1, 2, 3, 4] (
      [.op ⟨1⟩ [6] (.row .scalarToByte) [0],
       .op ⟨2⟩ [7] (.row .pointToByte) [1],
       .op ⟨3⟩ [8] (.owned .finToNat [dByte] []) [6],
       .op ⟨4⟩ [9] (.owned .finToNat [dByte] []) [7],
       .op ⟨5⟩ [10] (.row .mix) [8, 2],
       .op ⟨6⟩ [11] (.owned .natAdd [] []) [10, 9],
       .op ⟨7⟩ [12] (.row .mix) [11, 3],
       .op ⟨8⟩ [13] (.literal .nat [17]) [],
       .op ⟨9⟩ [14] (.owned .natMul [] []) [4, 13],
       .op ⟨10⟩ [15] (.owned .natAdd [] []) [12, 14],
       .op ⟨11⟩ [17] (.literal .nat [256]) []] ++
      (List.range count).flatMap (fun i => [
        .op ⟨20 + 4 * i⟩ [100 + i] (.literal .nat [101 * i]) [],
        .op ⟨21 + 4 * i⟩ [200 + i] (.owned .natAdd [] []) [15, 100 + i],
        .op ⟨22 + 4 * i⟩ [300 + i] (.owned .natRem [] []) [200 + i, 17],
        .op ⟨23 + 4 * i⟩ [400 + i] (.owned .natBelow [dByte] []) [300 + i]]) ++
      [.op ⟨500⟩ [500] (.owned .make [.seq dByte (some count)] [])
        ((List.range count).map fun i => 400 + i)]) [500])

/-- The fixtures' sampler at the reach `1`, of a sample that one byte decides. -/
def fnSamples : Definition deployVocab := sampleFn ⟨109⟩ 1

/-- The fixtures' sampler at the reach `4`, of a sample over the rejecting decoder with the
bound `4`. -/
def fnSamplesFour : Definition deployVocab := sampleFn ⟨150⟩ 4

/-- The leaves of the fixtures' suite's unit layout: the length and the bytes of a label, a
scalar and a point. -/
def toyUnitLeaves : List (Key × Key) := [
  (SuiteSlot.unitWrite, ⟨115⟩), (SuiteSlot.unitRead, ⟨116⟩),
  (SuiteSlot.unitWrite, ⟨117⟩), (SuiteSlot.unitRead, ⟨118⟩),
  (SuiteSlot.unitWrite, ⟨102⟩), (SuiteSlot.unitRead, ⟨105⟩),
  (SuiteSlot.unitWrite, ⟨103⟩), (SuiteSlot.unitRead, ⟨106⟩)]

/-- The fixtures' suite: the start, the absorption, the leaves of its unit layout, `squeeze` at
the counts `1` and `2`, and decoders of a scalar and of the index `fin 2` that give a value for
every byte. -/
def toySuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.absorb, ⟨101⟩)] ++ toyUnitLeaves ++ [
    (SuiteSlot.squeeze, ⟨104⟩), (SuiteSlot.squeeze, ⟨121⟩),
    (SuiteSlot.decode, ⟨119⟩), (SuiteSlot.decode, ⟨120⟩)]

/-- The fixtures' suite whose decoder of a scalar gives nothing for a byte from `88` on. -/
def rejectingSuite : ModuleRef where
  members := toySuite.members.map fun member =>
    if member = (SuiteSlot.decode, ⟨119⟩) then (SuiteSlot.decode, ⟨122⟩) else member

/-- That suite with `squeeze` at the count `4` too: the reach of a scalar where the rejecting
decoder's bound is `4`. -/
def rejectingBoundSuite : ModuleRef where
  members := rejectingSuite.members ++ [(SuiteSlot.squeeze, ⟨151⟩)]

def toyLayoutModule : ModuleRef where
  members := [
    (LayoutSlot.write, ⟨102⟩),
    (LayoutSlot.write, ⟨103⟩),
    (LayoutSlot.read, ⟨105⟩),
    (LayoutSlot.read, ⟨106⟩),
    (LayoutSlot.equal, ⟨107⟩)
  ]

/-- The fixtures' layout with the leaf of the index `fin 2`, which the flag of a pair needs. -/
def pairLayoutModule : ModuleRef where
  members := toyLayoutModule.members ++ [(LayoutSlot.write, ⟨110⟩), (LayoutSlot.read, ⟨111⟩)]

def suiteAndLayoutDefs : List (Definition deployVocab) :=
  [fnStart, fnAbsorb, fnEncodeScalar, fnEncodePoint, fnSqueezeOne, fnSqueezeTwo, fnSqueezeFour,
   fnReadScalar, fnReadPoint, fnEqScalar, fnRecoverCommit, fnSamples, fnSamplesFour, fnWriteBit,
   fnReadBit,
   fnWriteLength, fnReadLength, fnWriteByte, fnReadByte, fnDecodeScalar, fnDecodeBit,
   fnDecodeScalarBelow]

/-! ## Core witness protocols and depth-8 diamond-DAG chain -/

/-- Standard Schnorr identification protocol (`key = 200`). -/
def schnorrProto : Definition deployVocab :=
  .protocol ⟨200⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨10⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨11⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨12⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨13⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨14⟩ [6] (.compute [0] (.row .mul)) [5, 0],
      .op ⟨15⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨16⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
      .op ⟨17⟩ [9] (.compute [1] (.row .base)) [8],
      .op ⟨18⟩ [10] (.compute [1] (.row .scale)) [5, 1],
      .op ⟨19⟩ [11] (.compute [1] (.row .plus)) [4, 10],
      .op ⟨20⟩ [12] (.compute [1] (.row .same)) [9, 11],
      .guard ⟨21⟩ [1] 12 .reject] [])

/-- Retried Schnorr inside prover-owned `.attempt ⟨409⟩ [0]` (`key = 202`).
Attempt 0 sends `A` and derives `c` before aborting at the number `0`: the retry starts the
attempt `1` with the transcript's state and what is written as they were at the attempt's
beginning, and the nonce of that attempt is asked at another occurrence. -/
def retrySchnorrProto : Definition deployVocab :=
  .protocol ⟨202⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨409⟩ [0] [] (.mk [50] [
        .op ⟨410⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨411⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨412⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨413⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
        .op ⟨414⟩ [20] (.compute [0] (.literal .nat [0])) [],
        .op ⟨415⟩ [21] (.compute [0] (.owned .natEqual [] [])) [50, 20],
        .op ⟨416⟩ [22] (.compute [0] (.owned .boolNot [] [])) [21],
        .guard ⟨417⟩ [0] 22 .abort,
        .op ⟨418⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨419⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨420⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨421⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨422⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨423⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨424⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨425⟩ [1] 12 .reject] [])] [])

/-- Schnorr identification whose response is a pair (`key = 211`): the prover sends the
response `z` with the flag `c = z`, and the verifier checks `g^z = A · Y^c` and the flag. The
pair is the last message, after the challenge, so the transcript does not absorb it. -/
def pairProto : Definition deployVocab :=
  .protocol ⟨211⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨10⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨11⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨12⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨13⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨14⟩ [6] (.compute [0] (.row .mul)) [5, 0],
      .op ⟨15⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨16⟩ [8] (.compute [0] (.row .sameScalar)) [5, 7],
      .op ⟨17⟩ [9] (.compute [0] (.owned .make [dPair] [])) [7, 8],
      .op ⟨18⟩ [10] (.event (.flow .message 0 [1]) dPair) [9],
      .op ⟨19⟩ [11] (.compute [1] (.owned .get [dPair] [0])) [10],
      .op ⟨20⟩ [12] (.compute [1] (.owned .get [dPair] [1])) [10],
      .op ⟨21⟩ [13] (.compute [1] (.row .base)) [11],
      .op ⟨22⟩ [14] (.compute [1] (.row .scale)) [5, 1],
      .op ⟨23⟩ [15] (.compute [1] (.row .plus)) [4, 14],
      .op ⟨24⟩ [16] (.compute [1] (.row .same)) [13, 15],
      .guard ⟨25⟩ [1] 16 .reject,
      .op ⟨26⟩ [17] (.compute [1] (.row .sameScalar)) [5, 11],
      .op ⟨27⟩ [18] (.compute [1] (.owned .boolEqual [] [])) [12, 17],
      .guard ⟨28⟩ [1] 18 .reject] [])

/-- Authored non-interactive Schnorr (`key = 204`): derives the challenge directly in both roles
without verifier draws, exercising `.authored` layout-only deployment. -/
def authoredSchnorrProto : Definition deployVocab :=
  .protocol ⟨204⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨610⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨611⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨612⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨613⟩ [5] (.compute [0, 1] (.call ⟨103⟩)) [1],
      .op ⟨614⟩ [6] (.compute [0, 1] (.call ⟨103⟩)) [4],
      .op ⟨615⟩ [7] (.compute [0, 1] (.call ⟨100⟩)) [5],
      .op ⟨616⟩ [8] (.compute [0, 1] (.call ⟨101⟩)) [7, 6],
      .op ⟨617⟩ [9, 10] (.compute [0, 1] (.row .squeezeScalar)) [8, 6],
      .op ⟨618⟩ [11] (.compute [0] (.row .mul)) [9, 0],
      .op ⟨619⟩ [12] (.compute [0] (.row .add)) [2, 11],
      .op ⟨620⟩ [13] (.event (.flow .message 0 [1]) dScalar) [12],
      .op ⟨621⟩ [14] (.compute [1] (.row .base)) [13],
      .op ⟨622⟩ [15] (.compute [1] (.row .scale)) [9, 1],
      .op ⟨623⟩ [16] (.compute [1] (.row .plus)) [4, 15],
      .op ⟨624⟩ [17] (.compute [1] (.row .same)) [14, 16],
      .guard ⟨625⟩ [1] 17 .reject] [])

/-- A callee of two blocks (`key = 270`), each a Schnorr round with a nonce of its own: the two
rounds are at the same sites, under the frames of the two blocks. -/
def blockRoundsProto : Definition deployVocab :=
  .protocol ⟨270⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .block ⟨2700⟩ 0 [] (.mk [] [
        .op ⟨2710⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨2711⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨2712⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨2713⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
        .op ⟨2714⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨2715⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨2716⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨2717⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨2718⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨2719⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨2720⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨2721⟩ [1] 12 .reject] []),
      .block ⟨2700⟩ 1 [] (.mk [] [
        .op ⟨2710⟩ [22] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨2711⟩ [23] (.compute [0] (.row .base)) [22],
        .op ⟨2712⟩ [24] (.event (.flow .message 0 [1]) dPoint) [23],
        .op ⟨2713⟩ [25] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
        .op ⟨2714⟩ [26] (.compute [0] (.row .mul)) [25, 0],
        .op ⟨2715⟩ [27] (.compute [0] (.row .add)) [22, 26],
        .op ⟨2716⟩ [28] (.event (.flow .message 0 [1]) dScalar) [27],
        .op ⟨2717⟩ [29] (.compute [1] (.row .base)) [28],
        .op ⟨2718⟩ [30] (.compute [1] (.row .scale)) [25, 1],
        .op ⟨2719⟩ [31] (.compute [1] (.row .plus)) [24, 30],
        .op ⟨2720⟩ [32] (.compute [1] (.row .same)) [29, 31],
        .guard ⟨2721⟩ [1] 32 .reject] [])] [])

/-- The entry that applies the callee of two blocks (`key = 271`): blocks under an
application. -/
def blocksAppliedProto : Definition deployVocab :=
  .protocol ⟨271⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.op ⟨2730⟩ [] (.apply ⟨270⟩ [0, 1]) [0, 1]] [])

/-- A retried Schnorr round whose abort reads the public coin (`key = 272`): inside the
prover's attempt `⟨2809⟩` the prover stops with the reason `abort` where the challenge that it
heard is the scalar `2`. The scheme's identity, which its transcript starts on, holds this
literal, so the challenges of its runs are those of this literal. -/
def coinAbortProto : Definition deployVocab :=
  .protocol ⟨272⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨2809⟩ [0] [] (.mk [50] [
        .op ⟨2810⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨2811⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨2812⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨2813⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
        .op ⟨2814⟩ [20] (.compute [0] (.literal dScalar [2])) [],
        .op ⟨2815⟩ [21] (.compute [0] (.row .sameScalar)) [5, 20],
        .op ⟨2816⟩ [22] (.compute [0] (.owned .boolNot [] [])) [21],
        .guard ⟨2817⟩ [0] 22 .abort,
        .op ⟨2818⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨2819⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨2820⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨2821⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨2822⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨2823⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨2824⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨2825⟩ [1] 12 .reject] [])] [])

/-- Leaf gadget `dag0` (`key = 250`): doubles a shared scalar `x ↦ (x + x) mod 11`. -/
def dagLeafProto : Definition deployVocab :=
  .protocol ⟨250⟩ 2 [⟨dScalar, [0, 1]⟩] [⟨dScalar, [0, 1]⟩]
    (.mk [0] [
      .op ⟨3000⟩ [1] (.compute [0, 1] (.row .add)) [0, 0]] [1])

/-- Diamond level `dag(k+1)` (`key = 250 + k + 1`): calls `dag(k)` twice at distinct sites. -/
def dagLevelProto (k : Nat) : Definition deployVocab :=
  .protocol ⟨251 + k⟩ 2 [⟨dScalar, [0, 1]⟩] [⟨dScalar, [0, 1]⟩]
    (.mk [0] [
      .op ⟨3010 + 2 * k⟩ [1] (.apply ⟨250 + k⟩ [0, 1]) [0],
      .op ⟨3011 + 2 * k⟩ [2] (.apply ⟨250 + k⟩ [0, 1]) [1]] [2])

/-- Schnorr identification protocol calling `dag8` (`2^8 = 256` dynamic call paths) on the derived
Fiat–Shamir challenge `c` (`key = 260`). -/
def dagSchnorrProto : Definition deployVocab :=
  .protocol ⟨260⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨2610⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨2611⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨2612⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨2613⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨2614⟩ [20] (.apply ⟨258⟩ [0, 1]) [5],
      .op ⟨2615⟩ [6] (.compute [0] (.row .mul)) [20, 0],
      .op ⟨2616⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨2617⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
      .op ⟨2618⟩ [9] (.compute [1] (.row .base)) [8],
      .op ⟨2619⟩ [10] (.compute [1] (.row .scale)) [20, 1],
      .op ⟨2620⟩ [11] (.compute [1] (.row .plus)) [4, 10],
      .op ⟨2621⟩ [12] (.compute [1] (.row .same)) [9, 11],
      .guard ⟨2622⟩ [1] 12 .reject] [])

def dagChainDefs : List (Definition deployVocab) :=
  [dagLeafProto, dagLevelProto 0, dagLevelProto 1, dagLevelProto 2, dagLevelProto 3,
   dagLevelProto 4, dagLevelProto 5, dagLevelProto 6, dagLevelProto 7, dagSchnorrProto]

def dagTestProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ dagChainDefs

theorem except_toOption_get_ok {E A : Type} (x : Except E A) (h : x.toOption.isSome) :
    x = .ok (x.toOption.get h) := by
  cases x with
  | error _ => cases h
  | ok a => rfl

/-! ## Core witness declarations -/

def schnorrDecl : Declaration where
  key := ⟨1⟩
  entry := ⟨200⟩
  kinds := [.online, .online]
  construction := .derived toySuite none
  prover := none
  layout := some ⟨toyLayoutModule, [], []⟩
  retry := none
  samples := []
  grinds := []
  commits := []
  pins := []

def schnorrAppCtxDecl : Declaration :=
  { schnorrDecl with application := [42, 7, 3] }

def schnorrSamplesDecl : Declaration :=
  { schnorrDecl with key := ⟨10⟩, samples := [⟨109⟩] }

def schnorrCompactDecl : Declaration :=
  { schnorrDecl with
    key := ⟨2⟩
    layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ }

def retrySchnorrDecl : Declaration where
  key := ⟨4⟩
  entry := ⟨202⟩
  kinds := [.online, .online]
  construction := .derived toySuite none
  prover := none
  layout := some ⟨toyLayoutModule, [], []⟩
  retry := some (4, ⟨[], ⟨409⟩⟩)
  samples := [⟨109⟩]
  grinds := []
  commits := []
  pins := []

/-- The retried Schnorr scheme without derived samples: its body aborts at attempt `0` and
passes at attempt `1`. -/
def retryPlainDecl : Declaration :=
  { retrySchnorrDecl with key := ⟨31⟩, samples := [] }

/-- The scheme of the entry that applies the callee of two blocks. -/
def blocksAppliedDecl : Declaration :=
  { schnorrDecl with key := ⟨40⟩, entry := ⟨271⟩ }

/-- The retried scheme whose abort reads the public coin: four attempts of `⟨2809⟩`, no
samples. -/
def coinAbortDecl : Declaration :=
  { retryPlainDecl with key := ⟨41⟩, entry := ⟨272⟩, retry := some (4, ⟨[], ⟨2809⟩⟩) }

/-- The Schnorr scheme with its challenge carried and its commitment recovered by a
definition that gives the statement's point. -/
def otherRecoveryDecl : Declaration :=
  { schnorrDecl with
    key := ⟨42⟩
    layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨140⟩)]⟩ }

/-- The authored scheme: no transcript, the layout read as it comes. -/
def authoredDecl : Declaration where
  key := ⟨12⟩
  entry := ⟨204⟩
  kinds := [.online, .online]
  construction := .authored
  prover := none
  layout := some ⟨toyLayoutModule, [], []⟩
  retry := none
  samples := []
  grinds := []
  commits := []
  pins := []


def dagSchnorrDecl : Declaration :=
  { schnorrDecl with key := ⟨17⟩, entry := ⟨260⟩ }

/-- The scheme whose response is a pair, read as it comes, under the layout with the leaf of
the index `fin 2`. -/
def pairDecl : Declaration :=
  { schnorrDecl with key := ⟨41⟩, entry := ⟨211⟩, layout := some ⟨pairLayoutModule, [], []⟩ }

def idealServiceKey : Key := ⟨999⟩

/-! ## Shared computable helpers -/

/-- Fixed private randomness source returning `nonce % 11` for any scalar coin. -/
def fixedNonceSource (nonce : Nat) : Source deployModel := fun _ τ =>
  match τ with
  | .nominal .scalar => some (nonce % 11)
  | _ => none

/-- A source whose nonce, at a coin asked in an attempt, is the entry of a list at the
attempt's number (`Occurrence.attempt`: the number of the first attempt's frame on the
occurrence's path), and zero beyond the list. A coin asked in no attempt has the list's first
entry. The blocks and the applications on the path are not read. -/
def noncesByAttempt (nonces : List Nat) : Source deployModel := fun at_ τ =>
  match τ with
  | .nominal .scalar => some (nonces.getD at_.attempt 0 % 11)
  | _ => none

/-- The number of the first block on a path of frames, or zero with none. -/
def blockOf : List Frame → Nat
  | [] => 0
  | .iteration _ number :: _ => number
  | _ :: rest => blockOf rest

/-- A source whose nonce, at a coin asked in a block, is the entry of a list at the number of
the first block's frame on the occurrence's path (`blockOf`), which is the outermost block,
and zero beyond the list. A coin asked in no block has the list's first entry. The loop that
a block is of, a block inside that one and the attempts on the path are not read: the
fixtures that it is used at have one loop, with no block inside a block. -/
def noncesByBlock (nonces : List Nat) : Source deployModel := fun at_ τ =>
  match τ with
  | .nominal .scalar => some (nonces.getD (blockOf at_.path) 0 % 11)
  | _ => none

/-- A world of the asked service: the nonce `5`, and the byte `c` for every draw of one
unit. -/
def challengedBy (c : Nat) : Source deployModel := fun _ τ =>
  match τ with
  | .nominal .scalar => some (5 % 11)
  | .seq (.fin 256) (some 1) => some [c % 256]
  | _ => none

/-- Build `(witness, statement)` inputs for any of our Schnorr-shaped protocols. -/
def schnorrInputs (insTys : List (LTy deployVocab)) (witness statement : Nat) :
    Option (HList (LVal deployModel) insTys) :=
  match insTys with
  | [⟨.nominal .scalar, [0]⟩, ⟨.nominal .point, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) .nil))
  | _ => none

/-- The units of a proof as numbers, where the layout's unit is a byte. -/
def unitsOf {V : Vocabulary} (M : Model V) (L : Lines V) (proof : List (M.Val L.unitTy)) :
    Option (List Nat) :=
  if byte : L.unitTy = .fin 256 then some (cast (by rw [byte]) proof) else none

/-- The bytes of the session of a scheme's lines, where the scheme is derived. -/
def sessionOf {V : Vocabulary} (L : Lines V) : Option (List Nat) :=
  L.derived.map (·.session)

/-! ## The schedule of the fixtures' suites, written out

What the telling line computes over the fixtures' suites, written without it, so that a row can
say why a proof has its bytes. Over the suite whose unit is a byte: a label is its length as
eight bytes, the most significant first, and then its bytes; a scalar and a point are one byte;
the state starts as `mixBytes 1` of the bytes of the session, and takes the units of each input
of the statement under its label, of a message under its label, and of the label of a coin, by
`mixBytes`; a draw of one byte mixes the byte `255` into the state and is that state modulo
`256`. Over the suite whose unit is a natural, the length of a label is one unit, each byte and
a point is one, and a draw is the state after `255` is mixed in. -/

/-- A number below `2^64` as eight bytes, the most significant first. -/
def lengthBytes (n : Nat) : List Nat := (List.range 8).map fun k => n / 256 ^ (7 - k) % 256

/-- The units of a label over bytes: its length, then its bytes. -/
def labelBytes (label : List Nat) : List Nat := lengthBytes label.length ++ label

/-- The units of a label over naturals: its length as one unit, then its bytes. -/
def labelNaturals (label : List Nat) : List Nat := label.length :: label

/-- The state before the run: the start on the session, then each input of the statement, by
its number, under its label (`label` makes a label units). -/
def scheduleStart (label : List Nat → List Nat) (session : List Nat)
    (statement : List (List Nat)) : Nat :=
  (statement.zipIdx.foldl fun state input =>
    mixBytes state (label (stmtLabel input.2) ++ input.1)) (mixBytes 1 session)

/-- The state after a message at a site. -/
def scheduleMessage (label : List Nat → List Nat) (state : Nat) (site : Site)
    (value : List Nat) : Nat :=
  mixBytes state (label (msgLabel site) ++ value)

/-- The state after the label of a coin at a site. -/
def scheduleCoin (label : List Nat → List Nat) (state : Nat) (site : Site) : Nat :=
  mixBytes state (label (drawLabel site))

/-- Draws of one unit each: the state after each and the unit that it gives (`unit` of the
state), and the state after the last. -/
def scheduleDraws (unit : Nat → Nat) : Nat → Nat → List Nat × Nat
  | state, 0 => ([], state)
  | state, count + 1 =>
      let next := squeezeStep state
      let rest := scheduleDraws unit next count
      (unit next :: rest.1, rest.2)

/-- **The units that a Schnorr scheme of the fixtures draws for its challenge**, over bytes:
the statement `Y`, the commitment `A` at the site of the message, the label of the coin at its
site, then `count` draws. -/
def schnorrDrawsAt (message coin : Site) (session : List Nat) (statement commitment count : Nat) :
    List Nat :=
  (scheduleDraws (· % 256)
    (scheduleCoin labelBytes
      (scheduleMessage labelBytes (scheduleStart labelBytes session [[statement]]) message
        [commitment]) coin) count).1

/-- The same at the sites of `schnorrProto`: the message `12` and the coin `13`. -/
def schnorrDraws : List Nat → Nat → Nat → Nat → List Nat := schnorrDrawsAt ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩

/-- **The byte that the fixtures' sampler gives** (`fnSamples`), at the witness and the statement
(each below `256`), the session, the bytes of the place and the number of the attempt: the byte
numbered `index` of its units. -/
def sampleByte (witness statement : Nat) (session place : List Nat) (attempt index : Nat) : Nat :=
  (mixBytes (mixBytes witness session + statement) place + 17 * attempt + 101 * index) % 256

/-- The Schnorr proof `[A, z]` of the witness `w` with the nonce `r` and the challenge `c`:
`A = g^r`, `z = r + c·w`. -/
def schnorrProof (nonce witness challenge : Nat) : List Nat :=
  [powMod 2 nonce 23, (nonce + challenge * witness) % 11]

end Zkc.Core.Tests.Deployment
