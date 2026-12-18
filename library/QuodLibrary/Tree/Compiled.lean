module

public import QuodLibrary.Tree.Law
public import QuodLibrary.Tree.Spec
public import QuodLibrary.Tree.Wrapper
public import QuodLibrary.Provider.Compiled
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Program.Positions
public import Demonstrandum.Bridge.Provider.Entry
public import Demonstrandum.Bridge.Line.Transport
public import Demonstrandum.Bridge.Provider.VectorLayout
public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Theory.Provider.Wire
public import Demonstrandum.Theory.Compose.Seq
public import Mathlib.Logic.Equiv.List
public import Quod.Datum.Check.Total
import Quod.Bytes.Natural.Laws

/-!
# The tree provider at the code's values

The theory's side of the binary hash tree at the values of code, for the law of the provider's
code at the tree (`QuodLibrary.Provider.Compiled`, `QuodLibrary.Tree.Share`).

**The theory's provider at chunks.** A plain value is a chunk, as in the line's route. A leaf is
the bytes that the code hashes, the format of an item at the deployment's profile; a commitment
is a digest. An opening is the chunk of the theory's opening, written one to one
(`openingChunk`), and read back (`chunkOpenings`); the code's value of an opening, the position,
the item and the siblings from the leaf up, reads as the theory's opening of the item's bytes
with the siblings from the root down (`readOpening`). A label's tree is at the depth of its
sequence, a position is the natural it is, and a leaf is answered by the item that its bytes
are the format of (`treeLayout`). The tree provider at chunks (`treeProvider`) is the provider
of a commitment over a hash at the tree's two sides.

**What the hearing gives, read back** (`heardBack`): the provider's read-back
(`QuodLibrary.Provider.heardBack`) at the tree's readers, a commitment decoded as a digest and
an opening read as the chunk of the theory's opening.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## Digests and openings -/

section Values

variable {v : Vocabulary} (I : Interpretation v)

/-- A digest as a value of the type of a digest. -/
def digestValue (width : Nat) (digest : Digest width) : El I.carrier (digestType width) :=
  cast (digest_values I.carrier width [] []) digest

/-- A value of the type of a digest as a digest. -/
def digestOfValue (width : Nat) (value : El I.carrier (digestType width)) : Digest width :=
  cast (digest_values I.carrier width [] []).symm value

/-- Digests from their universal values; none where one is not a digest. -/
def readDigests (width : Nat) (values : List (Val I.carrier)) : Option (List (Digest width)) :=
  values.mapM fun value => (decode I.carrier (digestType width) value).map (digestOfValue I width)

/-- Digests in their universal form. -/
def writeDigests (width : Nat) (digests : List (Digest width)) : List (Val I.carrier) :=
  digests.map fun digest => encode I.carrier _ (digestValue I width digest)

theorem readDigests_writeDigests (width : Nat) (digests : List (Digest width)) :
    readDigests I width (writeDigests I width digests) = some digests := by
  induction digests with
  | nil => rfl
  | cons digest rest held =>
    simp only [readDigests, writeDigests, List.map_cons, List.mapM_cons] at held ⊢
    rw [held]
    simp [digestOfValue, digestValue]

/-- The bytes of an item: its format at the profile. -/
def itemBytes (profile : Nat) (item : GroundTy) (value : El I.carrier item) : ByteArray :=
  ⟨(writeValue I.formats profile item value).toArray⟩

/-- An opening read from the code's value of an opening, the position, the item and the
siblings from the leaf up: the bytes of the item and the siblings from the root down. -/
def readOpening (profile width : Nat) (item : GroundTy) :
    Val I.carrier → Option (TreeOpening ByteArray (Digest width))
  | .tuple [.nat position, leaf, .sequence siblings] => do
    let value ← decode I.carrier item leaf
    let siblings ← readDigests I width siblings.toList
    pure ⟨position, itemBytes I profile item value, siblings.reverse⟩
  | _ => none

end Values

/-! ## The chunk of an opening -/

section Chunks

/-- An opening as naturals: the position, the bytes of the leaf, and the bytes of each
sibling. -/
def openingNaturals {width : Nat} (opening : TreeOpening ByteArray (Digest width)) :
    ℕ × List ℕ × List (List ℕ) :=
  (opening.position, opening.leaf.data.toList.map UInt8.toNat,
    opening.siblings.map fun digest => List.ofFn fun index => (digest index).val)

/-- An opening from naturals, the inverse of `openingNaturals` on what it gives. -/
def openingOfNaturals {width : Nat} (naturals : ℕ × List ℕ × List (List ℕ)) :
    TreeOpening ByteArray (Digest width) :=
  ⟨naturals.1, ⟨(naturals.2.1.map Nat.toUInt8).toArray⟩,
    naturals.2.2.map fun bytes index => ⟨bytes.getD index.val 0 % 256, Nat.mod_lt _ (by omega)⟩⟩

theorem openingOfNaturals_openingNaturals {width : Nat}
    (opening : TreeOpening ByteArray (Digest width)) :
    openingOfNaturals (openingNaturals opening) = opening := by
  obtain ⟨position, ⟨leaf⟩, siblings⟩ := opening
  simp only [openingOfNaturals, openingNaturals, List.map_map, TreeOpening.mk.injEq, true_and]
  constructor
  · congr 1
    rw [← Array.toList_inj]
    simp [Function.comp_def, UInt8.ofNat_toNat]
  · conv => rhs; rw [← List.map_id siblings]
    refine List.map_congr_left fun digest _ => funext fun index => Fin.ext ?_
    simp [List.getD_eq_getElem?_getD, index.isLt, Nat.mod_eq_of_lt (digest index).isLt]

/-- Openings as naturals, one to one. -/
@[instance_reducible] def openingEncodable (width : Nat) :
    Encodable (TreeOpening ByteArray (Digest width)) :=
  Encodable.ofLeftInverse openingNaturals openingOfNaturals openingOfNaturals_openingNaturals

/-- **The chunk of an opening**: the format of the natural that names it. -/
def openingChunk {width : Nat} (opening : TreeOpening ByteArray (Digest width)) : List UInt8 :=
  Quod.Datum.Bytes.writeNatural ((openingEncodable width).encode opening)

/-- The opening that a chunk is the chunk of; none where it is no chunk of an opening. -/
def chunkOpening (width : Nat) (chunk : List UInt8) :
    Option (TreeOpening ByteArray (Digest width)) :=
  match Quod.Datum.Bytes.readNatural chunk with
  | some (named, []) => (openingEncodable width).decode named
  | _ => none

theorem chunkOpening_openingChunk {width : Nat}
    (opening : TreeOpening ByteArray (Digest width)) :
    chunkOpening width (openingChunk opening) = some opening := by
  have read := Quod.Datum.Bytes.readNatural_writeNatural
    ((openingEncodable width).encode opening) []
  rw [List.append_nil] at read
  simp only [chunkOpening, openingChunk, read]
  exact @Encodable.encodek _ (openingEncodable width) opening

/-- **The format of an opening** at chunks: the chunk of an opening, read back. -/
def chunkOpenings (width : Nat) : OpeningFormat (List UInt8) ByteArray (Digest width) where
  write := openingChunk
  read := chunkOpening width
  read_write := chunkOpening_openingChunk

end Chunks

section Values

variable {v : Vocabulary} (I : Interpretation v)

/-- **The layout of a label's tree** at the code's values: the depth of its sequence, the
position that a natural is, and the item that a leaf's bytes are the format of. -/
noncomputable def treeLayout (profile : Nat) :
    TreeLayout OracleLabel (QueryPosition I) (AnswerOf I) ByteArray where
  depth := vectorDepth v
  index := vectorIndex I
  reply label position leaf :=
    (chunkReader I profile (label.answer v) leaf.data.toList).getD
      (someAnswer (I := I) position.property)

/-- **The tree provider at chunks.** -/
noncomputable abbrev treeProvider (profile width : Nat) :=
  Provider.tree (CoinType := CoinTypeOf v) (Coin := CoinOf I) (chunkOpenings width)
    (treeLayout I profile)

end Values

/-! ## What the hearing gives, read back -/

section Back

variable {v : Vocabulary} (I : Interpretation v)

/-- **What the hearing under the receipt gives, read back** at the tree's readers: the
provider's read-back, with a commitment decoded as a digest and an opening read as the chunk of
the theory's opening. -/
def heardBack (profile : Nat) (item : GroundTy) (label : OracleLabel) (width : Nat) :
    Val I.carrier → Option ((Val I.carrier × Handles OracleLabel fun _ => Digest width) ×
      List (List (List UInt8))) :=
  Provider.heardBack I
    (fun value => (decode I.carrier (digestType width) value).map (digestOfValue I width))
    (fun value => (readOpening I profile width item value).map openingChunk) label

end Back

end

end QuodLibrary.Tree
