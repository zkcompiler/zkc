module

public import QuodLibraryTests.Transport.Opening.ItemFormat
public import QuodLibrary.Clear.Datum

/-! A primitive type whose values take bytes, in the two wrappers in hand.

The kind and the programs are those of `QuodLibraryTests.Transport.Opening.ItemFormat`: vectors of
two items of a primitive type. Here the type has 128 values, each written as the byte of its number
(`items`). At one format a byte from 128 on is refused, and at the other it is read by its low
seven bits (`formatsAt`).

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
open QuodLibraryTests.VectorStage (digests vectorUse runFixed)
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises (unserved_types)
open QuodLibraryTests.Transport.Opening.ItemFormat (atom item pair joint hearer decision speaker
  occurrence_label)

@[expose] public section

/-! ## The two formats -/

/-- The items: the naturals below 128, each the byte of its number. A byte from 128 on is no
item. -/
def items : SuppliedType :=
  .ofLists atom.key (Fin 128) (inhabited := ⟨0⟩) (fun value => [UInt8.ofNat value.val])
    (fun
      | first :: rest =>
        if small : first.toNat < 128 then some (⟨first.toNat, small⟩, rest) else none
      | [] => none)
    (fun value rest => by
      have same : (UInt8.ofNat value.val).toNat = value.val := by
        simp [Nat.mod_eq_of_lt (Nat.lt_trans value.isLt (by decide : 128 < 256))]
      simp [same])
    (fun bytes value rest found => by
      cases bytes with
      | nil => cases found
      | cons first others =>
        simp only at found
        split at found
        · cases found
          simp
        · cases found)
    none

/-- The types that the units of the stage supply: the items, and the digests of the tree. -/
def types : List SuppliedType := [items, digests]

/-- Bytes with the high bit of the first cleared. -/
def lowered (bytes : ByteArray) : ByteArray := match bytes.data.toList with
  | first :: rest => ⟨(UInt8.ofNat (first.toNat % 128) :: rest).toArray⟩
  | [] => bytes

/-- The formats of the types of the stage. Where `low` is set, an item is read by the low seven bits
of its byte. -/
def formatsAt (low : Bool) : Formats (SuppliedType.carriers types) :=
  { SuppliedType.formats types with
    read := fun profile key bytes =>
      (SuppliedType.formats types).read profile key
        (if low && key = atom.key then lowered bytes else bytes) }

/-- The library of the line's unit and of the tree's at the formats. -/
def libraryAt (low : Bool) : Library joint where
  checked := by decide +kernel
  carrier := SuppliedType.carriers types
  inhabited := SuppliedType.inhabited_carriers types
  units := [QuodLibrary.Transport.entry _ 1 1, HashTree.entry _ vectorUse 1 rfl]
  equal := SuppliedType.equals types
  formats := formatsAt low
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation at the formats. -/
abbrev J (low : Bool) := (libraryAt low).interpretation

/-- **The first format accepts nothing but what it writes.** -/
theorem canonical : (J false).formats.canonical 0 := SuppliedType.formats_canonical types 0

/-- **Both formats read back what they write.** -/
theorem readsBack (low : Bool) : (J low).formats.readsBack 0 := by
  intro key value rest
  have back := SuppliedType.formats_readsBack types 0 key value rest
  change (SuppliedType.formats types).read 0 key (if low && key = atom.key then _ else _) = _
  split
  · next both =>
    obtain rfl := of_decide_eq_true (Bool.and_eq_true_iff.mp both).2
    obtain ⟨number, small⟩ := (value : Fin 128)
    have kept : lowered (⟨#[UInt8.ofNat number]⟩ ++ rest) = ⟨#[UInt8.ofNat number]⟩ ++ rest := by
      have same : (UInt8.ofNat number).toNat = number := by
        simp [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 128 < 256))]
      apply ByteArray.ext
      simp [lowered, same, Nat.mod_eq_of_lt small, ← Array.toList_inj]
    exact (congrArg ((SuppliedType.formats types).read 0 atom.key) kept).trans back
  · exact back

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
  senderInHand joint (committingUses (fun _ => Clear.committing [atom] [] pair) clear) []
    Run.root 0 1 1 speaker decision reader 0 []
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
