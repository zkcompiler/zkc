module

public import QuodLibraryTests.Transport.Opening.ItemFormat
public import QuodLibrary.Clear.Datum

/-! A primitive type whose values take bytes, in the two wrappers in hand.

The kind and the programs are those of `QuodLibraryTests.Transport.Opening.ItemFormat`: vectors of
two items of a primitive type. Here the type has 128 values, each written as the byte of its number
(`formatsAt`). At one format a byte from 128 on is refused, and at the other it is read by its low
seven bits.

**What the laws of the wrappers ask of the formats.** The first format accepts nothing but what it
writes (`canonical`), and it reads bytes. Both read back what they write (`readsBack`), so at both,
and at the tree as at the payload in the clear, every occurrence and every commitment is read back
from its chunk and said by the line (`tree_exact`, `clear_exact`, `tree_said`, `clear_said`).

**Run.** At both formats the honest bytes, with the item's byte in them, are the same and are
accepted, at the tree and at the payload in the clear.

**Control.** The second format is not canonical (`not_canonical`): it reads the bytes 0 and 128 as
one item. Reading back does not tell the two formats apart, and what the verifier accepts does: a
proof with the item 5 written as the byte 133 is refused at the first format and accepted at the
second. -/

namespace QuodLibraryTests.Transport.Opening.ByteFormat

open Quod.Datum Demonstrandum Demonstrandum.Opening
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (runFixed)
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises (unserved_types)
open QuodLibraryTests.Transport.Opening.ItemFormat (atom item pair joint hearer decision speaker
  occurrence_label)

@[expose] public section

/-! ## The two formats -/

/-- The values of the primitive: the naturals below 128. -/
abbrev carrier : Carriers := fun _ => Fin 128

/-- The formats of the primitive: a value is the byte of its number, and the first byte is read by
its low seven bits, leaving what follows; a byte from 128 on is refused, unless `low` is set. -/
def formatsAt (low : Bool) : Formats carrier where
  write _ _ value := ⟨#[UInt8.ofNat value.val]⟩
  read _ _ bytes := match bytes.data.toList with
    | first :: rest =>
      if low || first.toNat < 128 then
        some (⟨first.toNat % 128, Nat.mod_lt _ (by decide)⟩, ⟨rest.toArray⟩)
      else none
    | [] => none

/-- The library of the line's unit at the formats. -/
def libraryAt (low : Bool) : Library joint where
  checked := by decide +kernel
  carrier := carrier
  inhabited := fun _ => ⟨0⟩
  units := [QuodLibrary.Transport.entry _ 1 1]
  formats := formatsAt low
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation at the formats. -/
abbrev J (low : Bool) := (libraryAt low).interpretation

/-- **The first format accepts nothing but what it writes.** -/
theorem canonical : (J false).formats.canonical 0 := by
  intro key bytes value rest found
  change (formatsAt false).read 0 key bytes = some (value, rest) at found
  obtain ⟨⟨list⟩⟩ := bytes
  cases list with
  | nil => cases found
  | cons first others =>
    simp only [formatsAt, Bool.false_or, decide_eq_true_eq] at found
    split at found
    · rename_i small
      cases found
      apply ByteArray.ext
      change (⟨first :: others⟩ : Array UInt8) =
        (⟨#[UInt8.ofNat (first.toNat % 128)]⟩ ++ ⟨others.toArray⟩ : ByteArray).data
      simp [Nat.mod_eq_of_lt small]
    · cases found

/-- **Both formats read back what they write.** -/
theorem readsBack (low : Bool) : (J low).formats.readsBack 0 := by
  intro key value rest
  change (formatsAt low).read 0 key (⟨#[UInt8.ofNat value.val]⟩ ++ rest) = some (value, rest)
  obtain ⟨number, small⟩ := value
  have whole : (⟨#[UInt8.ofNat number]⟩ ++ rest : ByteArray).data.toList =
      UInt8.ofNat number :: rest.data.toList := by simp
  have same : (UInt8.ofNat number).toNat = number := by
    simp [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 128 < 256))]
  simp only [formatsAt, whole, same, small, decide_true, Bool.or_true, ↓reduceIte,
    Nat.mod_eq_of_lt small]
  rfl

/-- **Control**: the second format reads the byte 128 as the item zero, which it writes as the byte
zero. -/
theorem not_canonical : ¬ (J true).formats.canonical 0 := by
  intro canonical
  have same := canonical atom.key ⟨#[128]⟩ (⟨0, by decide⟩ : Fin 128) ⟨#[]⟩ rfl
  exact absurd (congrArg ByteArray.data same) (by decide)

/-! ## The occurrences and the commitments, at the tree and in the clear -/

/-- The payload as its own commitment, for the same kind. -/
def clear : List Use := [⟨pair, Clear.code [atom] [] pair⟩]

variable (low : Bool)

/-- A value of data is read back from its chunk. -/
theorem back {type : GroundTy} (data : type.isData = true) (value : El (J low).carrier type) :
    chunkReader (J low) 0 type (writeValue (J low).formats 0 type value) = some value := by
  have read := readValue_writeValue (J low).formats 0 (readsBack low) type data value []
  rw [List.append_nil] at read
  unfold chunkReader
  rw [read]

/-- An occurrence of the payload in the clear has a value only at the label of the kind. -/
theorem clear_label {label : OracleLabel}
    (value : El (J low).carrier ((groundsOf clear).occurrence (v := joint) label)) :
    label = served := by
  cases serves : (groundsOf clear).serves label with
  | true => exact only_served clear (by decide +kernel) serves
  | false =>
    have evidence := value.2.1
    rw [(unserved_types serves).2] at evidence
    exact nomatch evidence

/-- **An occurrence at the tree is read back from its chunk**: the item, which takes a byte, and a
digest. -/
theorem tree_exact (label : OracleLabel)
    (value : El (J low).carrier ((groundsOf ItemFormat.uses).occurrence (v := joint) label)) :
    chunkReader (J low) 0 _ (writeValue (J low).formats 0 _ value) = some value := by
  obtain rfl := occurrence_label value
  exact back low (by decide +kernel) value

/-- **An occurrence of the payload in the clear is read back from its chunk**: the item alone. -/
theorem clear_exact (label : OracleLabel)
    (value : El (J low).carrier ((groundsOf clear).occurrence (v := joint) label)) :
    chunkReader (J low) 0 _ (writeValue (J low).formats 0 _ value) = some value := by
  obtain rfl := clear_label low value
  exact back low (by decide +kernel) value

/-- **What the types of the tree satisfy**: a commitment and an occurrence are said by the line, and
a commitment is read back from its bytes. -/
theorem tree_said : (groundsOf ItemFormat.uses).Said (J low) 0 where
  com label some := by
    obtain ⟨com⟩ := some
    obtain rfl := only_served _ (by decide +kernel) (groundsOf_only (J low) _ label com)
    decide +kernel
  occurrence label some := by
    obtain ⟨value⟩ := some
    obtain rfl := occurrence_label value
    decide +kernel
  written label com := by
    obtain rfl := only_served _ (by decide +kernel) (groundsOf_only (J low) _ label com)
    exact back low (by decide +kernel) com

/-- **What the types of the payload in the clear satisfy**: its commitment is the two items, a byte
each. -/
theorem clear_said : (groundsOf clear).Said (J low) 0 where
  com label some := by
    obtain ⟨com⟩ := some
    obtain rfl := only_served _ (by decide +kernel) (groundsOf_only (J low) _ label com)
    decide +kernel
  occurrence label some := by
    obtain ⟨value⟩ := some
    obtain rfl := clear_label low value
    decide +kernel
  written label com := by
    obtain rfl := only_served _ (by decide +kernel) (groundsOf_only (J low) _ label com)
    exact back low (by decide +kernel) com

/-! ## The wrappers in hand in the clear -/

/-- The code that fills the slot of the setups in the clear, at a use that takes the unit. -/
def reader : Resolved := .mk ((setupsDef? joint 0 Core.unit clear [none]).get
  (by decide +kernel)) 0 [] [] [] []

/-- The verifier in hand at the payload in the clear. -/
def clearVerifier : Resolved :=
  verifierInHand joint clear Run.root 0 1 1 hearer decision reader 0
    [Core.unit, ItemFormat.transcript, Core.unit]

/-- The sender in hand at the payload in the clear. -/
def clearSender : Resolved :=
  senderInHand joint clear [] Run.root 0 1 1 speaker decision reader 0 []
    [Core.unit, pair.payload, ItemFormat.transcript, Core.unit, .tuple []]

example : clearVerifier.checked joint = true ∧ clearSender.checked joint = true := by
  decide +kernel

/-! ## Run -/

/-- The bytes that a sender in hand gives of two items, at an offset of the line's hash; none where
it gives no bytes. -/
def proof (sender : Resolved) (offset : Nat) (vector : Fin 2 → Fin 128) : Option (List UInt8) :=
  match runFixed (J low) offset (meaning (J low) sender [] [.bytes ⟨#[]⟩, .tuple [],
      encode (J low).carrier (pair.payload.eval [] [] []) vector]) with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The verdict of a verifier in hand on a proof, at an offset: true where it accepts, false where
it rejects, and none where it stops. -/
def verdict (verifier : Resolved) (offset : Nat) (proof : List UInt8) : Option Bool :=
  match runFixed (J low) offset (meaning (J low) verifier [] [.bytes ⟨#[]⟩, .tuple [],
      .bytes ⟨proof.toArray⟩]) with
  | .ok _ => some true
  | .error .reject => some false
  | _ => none

-- The honest bytes of the items 5 and 100, at two offsets: the item opened is its byte. They are
-- the same at the two formats, and the verifier accepts them at both.
example : [false, true].map (fun low => [0, 1].map (proof low ItemFormat.sender · ![5, 100])) =
    List.replicate 2 [some [1, 126, 2, 5, 101], some [1, 126, 2, 100, 6]] := by decide +kernel
example : [false, true].map (fun low => [0, 1].map (proof low clearSender · ![5, 100])) =
    List.replicate 2 [some [2, 5, 100, 1, 5], some [2, 5, 100, 1, 100]] := by decide +kernel
example : [false, true].map (fun low =>
    [verdict low ItemFormat.verifier 0 [1, 126, 2, 5, 101],
      verdict low ItemFormat.verifier 1 [1, 126, 2, 100, 6],
      verdict low clearVerifier 0 [2, 5, 100, 1, 5],
      verdict low clearVerifier 1 [2, 5, 100, 1, 100]]) =
        List.replicate 2 (List.replicate 4 (some true)) := by decide +kernel

-- Another item is refused at both formats, at the tree and in the clear.
example : [false, true].map (fun low => [verdict low ItemFormat.verifier 0 [1, 126, 2, 6, 101],
    verdict low clearVerifier 0 [2, 5, 100, 1, 6]]) =
      List.replicate 2 [some false, some false] := by decide +kernel

/-- **The item 5 written as the byte 133 is refused at the format that is canonical and accepted at
the other**, at the tree and in the clear. -/
theorem other_byte :
    [false, true].map (fun low => verdict low ItemFormat.verifier 0 [1, 126, 2, 133, 101]) =
        [some false, some true] ∧
      [false, true].map (fun low => verdict low clearVerifier 0 [2, 5, 100, 1, 133]) =
        [some false, some true] := by
  decide +kernel

end

end QuodLibraryTests.Transport.Opening.ByteFormat
