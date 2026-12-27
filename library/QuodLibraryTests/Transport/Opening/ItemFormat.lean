module

public import QuodLibraryTests.Commitment.Premises
public import Demonstrandum.Bridge.Line.Speaker
public import Demonstrandum.Bridge.Opening.Grounds
public import DemonstrandumTests.Support.KernelRfl

/-! The format of an item inside the chunk of an occurrence.

That the verifier in hand accepts what the sender in hand writes
(`QuodLibrary.Transport.accepts_of_inHand`) asks that an occurrence, an answer with its evidence,
is read back from the chunk that is written of it. This is the control of that premise. The kind
is of vectors of two items of a primitive type of one value, and a format of the item writes no
byte. At one format the item is read where nothing follows and nowhere else (`formatsAt false`);
at the other it is read everywhere and leaves what follows (`formatsAt true`). The digests of the
tree are written and read alike at both.

Both formats accept nothing but what they write (`canonical`), and at both an item alone is read
back (`alone`). In an occurrence at the tree the digest of the sibling follows the item: at the
first format the occurrence is not read back (`not_read`), and at the second every occurrence is
(`read`).

**The runs.** The two wrappers in hand are the same at the two formats. At both the sender gives the
same bytes, the frame of the root and the frame of one digest. The verifier refuses them at the
first format and accepts them at the second. -/

namespace QuodLibraryTests.Transport.Opening.ItemFormat

open Quod.Datum Demonstrandum Demonstrandum.Opening
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (vectorOf vectorUse vectorHandle digests runFixed)
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises (unserved_types)

@[expose] public section

/-! ## The kind and the two formats -/

/-- A primitive type of one value. -/
def atom : TypeDecl := ⟨key% "atom", false⟩

/-- The type of an item: the primitive. -/
def item : Ty := .primitive atom.key

/-- The kind: vectors of two items. -/
def pair : KindDecl :=
  { vectorOf 2 with
    payload := .sequence item (.literal 2)
    answer := item
    readArgs := ⟨[.literal 2], [item]⟩ }

/-- The vocabulary of the stage: what the line's unit and the tree's at one byte declare, the
primitive and the kind. -/
def joint : Vocabulary :=
  let whole := UnitData.vocabulary [pair] [declarations 1 1, HashTree.declarations vectorUse 1]
  { whole with types := atom :: whole.types }

/-- The formats of the types that the tree's unit supplies, but for the primitive of an item. It
writes no byte, and it reads its one value where nothing follows, or everywhere, leaving what
follows, where `leaves` is set. -/
def formatsAt (leaves : Bool) : Formats (SuppliedType.carriers [digests]) :=
  { SuppliedType.formats [digests] with
    read := fun profile key bytes =>
      if leaves || key ≠ atom.key || bytes.isEmpty then
        (SuppliedType.formats [digests]).read profile key bytes
      else none }

/-- The library of the line's unit and of the tree's at the formats. -/
def libraryAt (leaves : Bool) : Library joint where
  checked := by decide +kernel
  carrier := SuppliedType.carriers [digests]
  inhabited := SuppliedType.inhabited_carriers [digests]
  units := [QuodLibrary.Transport.entry _ 1 1, HashTree.entry _ vectorUse 1 rfl]
  equal := SuppliedType.equals [digests]
  formats := formatsAt leaves
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation at the formats. -/
abbrev J (leaves : Bool) := (libraryAt leaves).interpretation

/-! ## The formats alone -/

/-- **Both formats accept nothing but what they write.** -/
theorem canonical (leaves : Bool) : (J leaves).formats.canonical 0 := by
  intro key bytes value rest found
  change (if leaves || key ≠ atom.key || bytes.isEmpty then _ else none) = _ at found
  split at found
  · exact SuppliedType.formats_canonical [digests] 0 key bytes value rest found
  · contradiction

/-- **At both formats an item alone is read back from what it writes.** -/
theorem alone (leaves : Bool) (value : El (J leaves).carrier (item.eval [] [] [])) :
    chunkReader (J leaves) 0 _ (writeValue (J leaves).formats 0 _ value) = some value := by
  cases leaves <;> rfl

/-! ## An occurrence at the tree -/

/-- The use of the kind by the tree, at the layout of its length, with what a prover runs of it. -/
def committed : List CommittingUse := (HashTree.shape? pair).toList.map fun layout =>
  ⟨⟨pair, HashTree.code pair.key 0 1 [atom] pair layout⟩,
    HashTree.committing pair.key 0 1 [atom] pair layout⟩

/-- The use as a verifier has it. -/
def uses : List Use := checkedUses committed

/-- **At the format that reads where nothing follows, not every occurrence is read back**: the
digest of the sibling follows the item. -/
theorem not_read : ¬ ∀ label (value : El (J false).carrier
      ((groundsOf uses).occurrence (v := joint) label)),
    chunkReader (J false) 0 _ (writeValue (J false).formats 0 _ value) = some value := by
  intro read
  have back := read served ((), (fun _ => (fun _ => 0 : Digest 1)), ())
  cases (show _ = none by kernel_rfl).symm.trans back

/-- An occurrence has a value only at the label of the kind. -/
theorem occurrence_label {I : Interpretation joint} {place : OracleLabel}
    (value : El I.carrier ((groundsOf uses).occurrence (v := joint) place)) : place = served := by
  cases serves : (groundsOf uses).serves place with
  | true => exact only_served uses (by decide +kernel) serves
  | false =>
    have evidence := value.2.1
    rw [(unserved_types serves).2] at evidence
    exact nomatch evidence

/-- **At the format that leaves what follows every occurrence is read back.** -/
theorem read (label : OracleLabel)
    (value : El (J true).carrier ((groundsOf uses).occurrence (v := joint) label)) :
    chunkReader (J true) 0 _ (writeValue (J true).formats 0 _ value) = some value := by
  obtain rfl := occurrence_label value
  rw [writeValue_universal]
  exact readsBack_of_formats (I := J true) (SuppliedType.formats_readsBack [digests] 0) _ _
    (by decide +kernel) _
    (decode_encode _ _ _)

/-! ## The stage -/

/-- The transcript: the handle and a position drawn. -/
def transcript : Ty := .tuple [vectorHandle, .bounded (.literal 2)]

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def spoken : Ty := .tuple [transcript, Core.unit, .tuple []]

/-- A program in hand over the vocabulary, at a signature and a body. -/
def program (signature : Signature) (body : List Statement) (result : Nat) : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature
        body := .mk body result } 0 [] [] [] []

/-- The hearer: it hears the handle of a vector and draws a position. -/
def hearer : Resolved :=
  program ⟨0, [Core.unit], transcript, ⟨[Core.coin.key, .ofKind vectorUse .receive], []⟩⟩ [
    .op vectorHandle (.ofKind vectorUse .receive) ⟨[], []⟩ [],
    .op (.bounded (.literal 2)) Core.coin.key ⟨[], [.bounded (.literal 2)]⟩ [],
    .compute transcript (.tuple [1, 0])] 0

/-- The decision: it asks the vector at the position drawn and accepts. -/
def decision : Resolved :=
  program ⟨0, [Core.unit, transcript], Core.unit, ⟨[.ofKind vectorUse .query], []⟩⟩ [
    .compute vectorHandle (.project 0 0),
    .compute (.bounded (.literal 2)) (.project 1 1),
    .op item (.ofKind vectorUse .query) ⟨[], []⟩ [1, 0],
    .compute Core.unit (.tuple [])] 0

/-- The speaking group's program: of the claim and a vector, it sends the vector as the kind's
oracle message, awaits the coin, and gives the transcript. -/
def speaker : Resolved :=
  program ⟨0, [Core.unit, pair.payload], spoken,
      ⟨[.ofKind vectorUse .send, Core.getCoin.key], []⟩⟩ [
    .op vectorHandle (.ofKind vectorUse .send) ⟨[], []⟩ [0],
    .op (.bounded (.literal 2)) Core.getCoin.key ⟨[], [.bounded (.literal 2)]⟩ [],
    .compute transcript (.tuple [1, 0]),
    .compute Core.unit (.tuple []),
    .compute (.tuple []) (.tuple []),
    .compute spoken (.tuple [2, 1, 0])] 0

/-- The code that fills the slot of the setups, at a use that takes the unit. -/
def reader : Resolved := .mk ((setupsDef? joint 0 Core.unit uses [none]).get
  (by decide +kernel)) 0 [] [] [] []

/-- The verifier in hand at the stage. -/
def verifier : Resolved :=
  verifierInHand joint uses Run.root 0 1 1 hearer decision reader 0
    [Core.unit, transcript, Core.unit]

/-- The sender in hand at the stage. -/
def sender : Resolved :=
  senderInHand joint committed [] Run.root 0 1 1 speaker decision reader 0 []
    [Core.unit, pair.payload, transcript, Core.unit, .tuple []]

example : verifier.checked joint = true ∧ sender.checked joint = true := by decide +kernel

/-! ## The runs at the two formats -/

/-- The bytes that the sender in hand gives of the one vector, at the formats and an offset of the
line's hash; none where it gives no bytes. -/
def proof (leaves : Bool) (offset : Nat) : Option (List UInt8) :=
  match runFixed (J leaves) offset (meaning (J leaves) sender [] [.bytes ⟨#[]⟩, .tuple [],
      encode (J leaves).carrier (pair.payload.eval [] [] []) (fun _ => ())]) with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The verdict of the verifier in hand on a proof, at the formats and an offset: true where it
accepts, false where it rejects, and none where it stops. -/
def verdict (leaves : Bool) (offset : Nat) (proof : List UInt8) : Option Bool :=
  match runFixed (J leaves) offset (meaning (J leaves) verifier [] [.bytes ⟨#[]⟩, .tuple [],
      .bytes ⟨proof.toArray⟩]) with
  | .ok _ => some true
  | .error .reject => some false
  | _ => none

-- At three offsets, the bytes that the sender gives at each format: the frame of the root, and the
-- frame of the sibling's digest, the item having no byte.
example : (List.range 3).map (proof false) = List.replicate 3 (some [1, 11, 1, 1]) ∧
    (List.range 3).map (proof true) = List.replicate 3 (some [1, 11, 1, 1]) := by decide +kernel

/-- **The verifier refuses the honest proof at the format that reads where nothing follows, and
accepts it at the format that leaves what follows**, at three offsets of the line's hash. -/
theorem verdicts :
    (List.range 3).map (verdict false · [1, 11, 1, 1]) = List.replicate 3 (some false) ∧
      (List.range 3).map (verdict true · [1, 11, 1, 1]) = List.replicate 3 (some true) := by
  decide +kernel

end

end QuodLibraryTests.Transport.Opening.ItemFormat
