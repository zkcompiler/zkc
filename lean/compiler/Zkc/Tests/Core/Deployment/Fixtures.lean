import Zkc.Core.Format.Canonical
import Zkc.Core.Scheme.Deploy.Compile
import Zkc.Core.Scheme.Lines
import Zkc.Core.Scheme.Theorems
import Zkc.Core.Run.Execute
import Zkc.Core.Run.Specialize.Sound
import Zkc.Core.Admission.Admit
import Zkc.Core.Admission.Theorems
import Zkc.Tests.Core.Consumers

/-!
Computable shared models, suite/layout functions, witness protocols, and declarations for Core
deployment tests. Intentionally contains zero `noncomputable` declarations and no `Zkc.Kernel`
dependency so it is shared cleanly by both the kernel-audited mathematical witnesses
(`ZkcCoreTests`) and the native finite-model execution driver (`ZkcCoreExecTests`).

Includes:
- Toy Schnorr vocabulary (`deployVocab`), multiplicative subgroup model (`deployModel`, `q = 11`,
  `p = 23`), and prime-order additive group model (`primeOrderModel`, `q = 11`, where every valid
  point has exact prime order `11` for compact Schnorr commitment recovery).
- Suite, layout, recovery, and deterministic sampling functions (`suiteAndLayoutDefs`).
- Core witness protocols (`schnorrProto`, `retrySchnorrProto`) and the depth-8 diamond-DAG
  subprotocol chain (`dagTestProgram`).
- Concrete partial random-oracle helper (`schnorrIdealRO`) and basic input/unit helpers.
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
deriving DecidableEq

abbrev dScalar : Ty DeployType := .nominal .scalar
abbrev dPoint : Ty DeployType := .nominal .point
abbrev dByte : Ty DeployType := .fin 256
abbrev dBytes : Ty DeployType := .seq dByte none

/-- A vocabulary with a prime-order group, byte codecs, and a transcript sponge. -/
def deployVocab : Vocabulary where
  TypeKey := DeployType
  RowKey := DeployRow
  LawKey := Unit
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
  law _ := some ⟨[], dScalar⟩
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
  literals key n _ := by
    cases key
    · exact ⟨n % 11, rfl, Nat.mod_lt _ (by decide)⟩
    · exact ⟨n % 23, rfl, Nat.mod_lt _ (by decide)⟩
  support law _ known _ v :=
    match law, known with
    | (), rfl => v < 11
  supported law _ known _ _ _ h := by
    cases law; cases known; exact h

/-- Prime-order additive group model for `deployVocab` (`G = ℤ_11`, every valid point has exact
prime order `11` with no cofactor), so Schnorr compact recovery `A = g^z + (-c)Y` holds for every
valid `(Y, c, z)`. -/
def primeOrderModel : Model deployVocab where
  Carrier
    | .scalar => Nat
    | .point => Nat
  valid
    | .scalar, x => x < 11
    | .point, y => y < 11
  literal
    | .scalar, n => some (n % 11)
    | .point, n => some (n % 11)
  apply key _ known args :=
    match key, known, args with
    | .base, rfl, .cons s .nil => some (.cons (s % 11) .nil)
    | .add, rfl, .cons a (.cons b .nil) => some (.cons ((a + b) % 11) .nil)
    | .mul, rfl, .cons a (.cons b .nil) => some (.cons ((a * b) % 11) .nil)
    | .scale, rfl, .cons s (.cons p .nil) => some (.cons ((s * p) % 11) .nil)
    | .plus, rfl, .cons a (.cons b .nil) => some (.cons ((a + b) % 11) .nil)
    | .negScale, rfl, .cons s (.cons p .nil) => some (.cons (((11 - s % 11) % 11 * p) % 11) .nil)
    | .same, rfl, .cons a (.cons b .nil) => some (.cons (decide (a = b)) .nil)
    | .sameScalar, rfl, .cons a (.cons b .nil) => some (.cons (decide (a = b)) .nil)
    | .scalarToByte, rfl, .cons s .nil => some (.cons (s % 256) .nil)
    | .byteToScalar, rfl, .cons b .nil => some (.cons (b % 11) .nil)
    | .pointToByte, rfl, .cons p .nil => some (.cons (p % 256) .nil)
    | .byteToPoint, rfl, .cons b .nil => some (.cons (b % 11) .nil)
    | .mix, rfl, .cons st (.cons bs .nil) => some (.cons (mixBytes st bs) .nil)
    | .squeezeScalar, rfl, .cons st (.cons lbl .nil) =>
        let st' := mixBytes st (0xFF :: lbl)
        some (.cons (st' % 11) (.cons st' .nil))
    | .natToScalar, rfl, .cons n .nil => some (.cons (n % 11) .nil)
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
  total _ _ _ _ _ := rfl
  decides key _ known _ kind _ := by cases key <;> cases known <;> cases kind
  keeps key _ known args outs _ h := by
    cases key <;> cases known
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨trivial, trivial⟩
    · cases args with | cons _ r => cases r with | cons _ r2 => cases r2; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial, trivial⟩
    · cases args with | cons _ r => cases r; injection h with e; subst e; exact ⟨Nat.mod_lt _ (by decide), trivial⟩
  literals key n _ := by
    cases key
    · exact ⟨n % 11, rfl, Nat.mod_lt _ (by decide)⟩
    · exact ⟨n % 11, rfl, Nat.mod_lt _ (by decide)⟩
  support law _ known _ v :=
    match law, known with
    | (), rfl => v < 11
  supported law _ known _ _ _ h := by
    cases law; cases known; exact h

/-- Lawful nominal codecs for `deployModel`. -/
def deployCodecs : Codecs deployModel where
  format
    | .scalar => formatFin 11
    | .point => formatFin 23
  lawful
    | .scalar => formatFin_lawful 11
    | .point => formatFin_lawful 23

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
  lawKey _ := [0]

theorem deployEncoder_injective : deployEncoder.Injective := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ h; cases k₁ <;> cases k₂ <;> cases h <;> rfl
  · intro k₁ k₂ h; cases k₁ <;> cases k₂ <;> cases h <;> rfl
  · intro k₁ k₂ _; cases k₁; cases k₂; rfl

/-! ## Suite, layout, recovery, and sample functions (`ModuleRef` targets) -/

/-- `SuiteSlot.start : [bytes] → [nat]`. -/
def fnStart : Definition deployVocab :=
  .fn ⟨100⟩ [dBytes] [.nat] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.literal .nat [1]) [],
    .op ⟨2⟩ [2] (.row .mix) [1, 0]] [2])

/-- `SuiteSlot.absorb : [nat, bytes, bytes] → [nat]`. -/
def fnAbsorb : Definition deployVocab :=
  .fn ⟨101⟩ [.nat, dBytes, dBytes] [.nat] false Summary.empty (.mk [0, 1, 2] [
    .op ⟨1⟩ [3] (.row .mix) [0, 1],
    .op ⟨2⟩ [4] (.row .mix) [3, 2]] [4])

/-- `SuiteSlot.encode` / `LayoutSlot.write` for `scalar : [scalar] → [bytes]`. -/
def fnEncodeScalar : Definition deployVocab :=
  .fn ⟨102⟩ [dScalar] [dBytes] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.row .scalarToByte) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq dByte (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq dByte (some 1)] []) [2]] [3])

/-- `SuiteSlot.encode` / `LayoutSlot.write` for `point : [point] → [bytes]`. -/
def fnEncodePoint : Definition deployVocab :=
  .fn ⟨103⟩ [dPoint] [dBytes] false Summary.empty (.mk [0] [
    .op ⟨1⟩ [1] (.row .pointToByte) [0],
    .op ⟨2⟩ [2] (.owned .seqFill [.seq dByte (some 1)] []) [1],
    .op ⟨3⟩ [3] (.owned .seqUnsized [.seq dByte (some 1)] []) [2]] [3])

/-- `SuiteSlot.derive : [nat, bytes] → [scalar, nat]`. -/
def fnDeriveScalar : Definition deployVocab :=
  .fn ⟨104⟩ [.nat, dBytes] [dScalar, .nat] false Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2, 3] (.row .squeezeScalar) [0, 1]] [2, 3])

/-- `LayoutSlot.read` for `scalar : [bytes, nat] → [scalar, nat]` (rejects EOF or byte ≥ 11). -/
def fnReadScalar : Definition deployVocab :=
  .fn ⟨105⟩ [dBytes, .nat] [dScalar, .nat] true Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2] (.owned .seqLength [dBytes] []) [0],
    .op ⟨2⟩ [3] (.owned .natLess [] []) [1, 2],
    .guard ⟨3⟩ () 3 .reject,
    .op ⟨4⟩ [4] (.owned .seqAt [dBytes] []) [0, 1],
    .op ⟨5⟩ [5] (.owned .finToNat [dByte] []) [4],
    .op ⟨6⟩ [6] (.literal .nat [11]) [],
    .op ⟨7⟩ [7] (.owned .natLess [] []) [5, 6],
    .guard ⟨8⟩ () 7 .reject,
    .op ⟨9⟩ [8] (.row .byteToScalar) [4],
    .op ⟨10⟩ [9] (.literal .nat [1]) [],
    .op ⟨11⟩ [10] (.owned .natAdd [] []) [1, 9]] [8, 10])

/-- `LayoutSlot.read` for `point : [bytes, nat] → [point, nat]` (rejects EOF or byte ≥ 23). -/
def fnReadPoint : Definition deployVocab :=
  .fn ⟨106⟩ [dBytes, .nat] [dPoint, .nat] true Summary.empty (.mk [0, 1] [
    .op ⟨1⟩ [2] (.owned .seqLength [dBytes] []) [0],
    .op ⟨2⟩ [3] (.owned .natLess [] []) [1, 2],
    .guard ⟨3⟩ () 3 .reject,
    .op ⟨4⟩ [4] (.owned .seqAt [dBytes] []) [0, 1],
    .op ⟨5⟩ [5] (.owned .finToNat [dByte] []) [4],
    .op ⟨6⟩ [6] (.literal .nat [23]) [],
    .op ⟨7⟩ [7] (.owned .natLess [] []) [5, 6],
    .guard ⟨8⟩ () 7 .reject,
    .op ⟨9⟩ [8] (.row .byteToPoint) [4],
    .op ⟨10⟩ [9] (.literal .nat [1]) [],
    .op ⟨11⟩ [10] (.owned .natAdd [] []) [1, 9]] [8, 10])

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

/-- Witness-, statement-, session-, site-, attempt-, and sequence-bound deterministic sample
derivation `[w : scalar, Y : point, sess : bytes, site : bytes, att : nat, seq : nat] → [scalar]`. -/
def fnSamples : Definition deployVocab :=
  .fn ⟨109⟩ [dScalar, dPoint, dBytes, dBytes, .nat, .nat] [dScalar] false Summary.empty
    (.mk [0, 1, 2, 3, 4, 5] [
      .op ⟨1⟩ [6] (.row .scalarToByte) [0],
      .op ⟨2⟩ [7] (.row .pointToByte) [1],
      .op ⟨3⟩ [8] (.owned .finToNat [dByte] []) [6],
      .op ⟨4⟩ [9] (.owned .finToNat [dByte] []) [7],
      .op ⟨5⟩ [10] (.row .mix) [8, 2],
      .op ⟨6⟩ [11] (.owned .natAdd [] []) [10, 9],
      .op ⟨7⟩ [12] (.row .mix) [11, 3],
      .op ⟨8⟩ [13] (.literal .nat [17]) [],
      .op ⟨9⟩ [14] (.owned .natMul [] []) [4, 13],
      .op ⟨10⟩ [15] (.owned .natAdd [] []) [12, 14],
      .op ⟨11⟩ [16] (.owned .natAdd [] []) [15, 5],
      .op ⟨12⟩ [17] (.row .natToScalar) [16]] [17])

def toySuite : ModuleRef where
  members := [
    (SuiteSlot.start, ⟨100⟩),
    (SuiteSlot.absorb, ⟨101⟩),
    (SuiteSlot.encode, ⟨102⟩),
    (SuiteSlot.encode, ⟨103⟩),
    (SuiteSlot.derive, ⟨104⟩)
  ]

def toyLayoutModule : ModuleRef where
  members := [
    (LayoutSlot.write, ⟨102⟩),
    (LayoutSlot.write, ⟨103⟩),
    (LayoutSlot.read, ⟨105⟩),
    (LayoutSlot.read, ⟨106⟩),
    (LayoutSlot.equal, ⟨107⟩)
  ]

def suiteAndLayoutDefs : List (Definition deployVocab) :=
  [fnStart, fnAbsorb, fnEncodeScalar, fnEncodePoint, fnDeriveScalar,
   fnReadScalar, fnReadPoint, fnEqScalar, fnRecoverCommit, fnSamples]

/-! ## Core witness protocols and depth-8 diamond-DAG chain -/

/-- Standard Schnorr identification protocol (`key = 200`). -/
def schnorrProto : Definition deployVocab :=
  .protocol ⟨200⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨10⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨11⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨12⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨13⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨14⟩ [6] (.compute [0] (.row .mul)) [5, 0],
      .op ⟨15⟩ [7] (.compute [0] (.row .add)) [2, 6],
      .op ⟨16⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
      .op ⟨17⟩ [9] (.compute [1] (.row .base)) [8],
      .op ⟨18⟩ [10] (.compute [1] (.row .scale)) [5, 1],
      .op ⟨19⟩ [11] (.compute [1] (.row .plus)) [4, 10],
      .op ⟨20⟩ [12] (.compute [1] (.row .same)) [9, 11],
      .guard ⟨21⟩ [1] 12 .reject] [])

/-- Retried Schnorr inside prover-owned `.attempt ⟨409⟩ [0]` (`key = 202`).
Attempt 0 sends `A` and derives `c` before aborting on `attemptIdx = 0`, exercising rollback of both
transcript state and proof buffer via `restoreAgain` while `samplesAgain` advances the attempt
counter and preserves `callSeq` so attempt 1 derives a strictly distinct nonce. -/
def retrySchnorrProto : Definition deployVocab :=
  .protocol ⟨202⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨409⟩ [0] [] (.mk [50] [
        .op ⟨410⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
        .op ⟨411⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨412⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨413⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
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
      .op ⟨2610⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨2611⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨2612⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨2613⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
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
  samples := none
  context := []
  grinds := []
  commits := []
  pins := []

def schnorrAppCtxDecl : Declaration :=
  { schnorrDecl with application := [42, 7, 3] }

def schnorrSamplesDecl : Declaration :=
  { schnorrDecl with key := ⟨10⟩, samples := some ⟨109⟩ }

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
  samples := some ⟨109⟩
  context := []
  grinds := []
  commits := []
  pins := []

/-- The retried Schnorr scheme without derived samples: its body aborts at attempt `0` and
passes at attempt `1`. -/
def retryPlainDecl : Declaration :=
  { retrySchnorrDecl with key := ⟨31⟩, samples := none }

def dagSchnorrDecl : Declaration :=
  { schnorrDecl with key := ⟨17⟩, entry := ⟨260⟩ }

def idealServiceKey : Key := ⟨999⟩

/-! ## Shared computable helpers -/

/-- Fixed private randomness source returning `nonce % 11` for any scalar coin. -/
def fixedNonceSource (nonce : Nat) : Source deployModel := fun _ τ =>
  match τ with
  | .nominal .scalar => some (nonce % 11)
  | _ => none

/-- Build `(witness, statement)` inputs for any of our Schnorr-shaped protocols. -/
def schnorrInputs (insTys : List (LTy deployVocab)) (witness statement : Nat) :
    Option (HList (LVal deployModel) insTys) :=
  match insTys with
  | [⟨.nominal .scalar, [0]⟩, ⟨.nominal .point, [0, 1]⟩] =>
      some (.cons (witness : Nat) (.cons (statement : Nat) .nil))
  | _ => none

/-- Fold a pure `(metaLog, dataLog)` ideal transcript path through the concrete toy sponge
(`fnStart`, `fnAbsorb`, `fnDeriveScalar`). -/
def foldIdealPathEntries (st : Nat) : List (List Nat) → List (List Nat) → Option Nat
  | [], [] => some st
  | (1 :: lbl) :: ms, enc :: ds => foldIdealPathEntries (mixBytes (mixBytes st lbl) enc) ms ds
  | (2 :: lbl) :: ms, enc :: ds => foldIdealPathEntries (mixBytes (mixBytes st lbl) enc) ms ds
  | (3 :: lbl) :: ms, _ :: ds => foldIdealPathEntries (mixBytes st (0xFF :: lbl)) ms ds
  | _, _ => none

def evalIdealPathConcrete : List (List Nat) → List (List Nat) → Option Nat
  | (0 :: sess) :: ms, ds => foldIdealPathEntries (mixBytes 1 sess) ms ds
  | _, _ => none

/-- Concrete partial random oracle `IdealRO deployModel dByte` answering scalar draws via
`evalIdealPathConcrete` and returning `none` on non-scalar types. -/
def schnorrIdealRO : LayerBuild.IdealRO deployModel dByte := fun st lbl τ =>
  match τ with
  | .nominal .scalar =>
      match evalIdealPathConcrete st.1 st.2.1 with
      | some s => some ((mixBytes s (0xFF :: lbl)) % 11)
      | none => some (0 : Nat)
  | _ => none

/-- The units of a proof as numbers, where the layout's unit is a byte. -/
def unitsOf {V : Vocabulary} (M : Model V) (L : Lines V) (proof : List (M.Val L.unitTy)) :
    Option (List Nat) :=
  if byte : L.unitTy = .fin 256 then some (cast (by rw [byte]) proof) else none

end Zkc.Core.Tests.Deployment
