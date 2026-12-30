module

public import Quod.Bytes.Digest
public import Quod.Bytes.Digest.Packed
import Quod.Bytes.Digest.Laws

/-!
# The digest of pieces

The digest of what a writer gives is the SHA-256 of its bytes, as a number: that of the 32 bytes of
the hash, the first byte highest (`Pieces.digest`). There is one digest, and it is computed in two
ways. The kernel packs the pieces and hashes the packed bytes; compiled code writes the bytes and
hashes them (`Pieces.digest_eq`). Bytes that are at hand are pieces too (`Pieces.raw`).

**Pieces with one digest have the same bytes, or their bytes collide** (`Pieces.eq_or_collide`).
-/

namespace Quod.Datum.Bytes

public section

/-- The 32 bytes of a hash are a number below `2 ^ 256`. -/
theorem number_hash_lt (bytes : List UInt8) :
    number (Sha256.hash ⟨bytes.toArray⟩).data.toList < 2 ^ 256 := by
  have small := number_lt (Sha256.hash ⟨bytes.toArray⟩).data.toList
  rwa [Array.length_toList, show (Sha256.hash ⟨bytes.toArray⟩).data.size = 32 from
    Sha256.size_hash _] at small

end

namespace Pieces

@[expose] public section

/-- The digest of pieces, as compiled code computes it. -/
def digestCompiled (pieces : Pieces) : Fin (2 ^ 256) :=
  ⟨number (Sha256.hash ⟨pieces.write.toArray⟩).data.toList, number_hash_lt _⟩

/-- **The digest of pieces**: the SHA-256 of their bytes, as the kernel computes it. -/
noncomputable def digest (pieces : Pieces) : Fin (2 ^ 256) :=
  ⟨Sha256.packed pieces.pack, by rw [pack_eq, Sha256.packed_of]; exact number_hash_lt _⟩

end

public section

/-- The kernel and compiled code compute one digest. -/
@[csimp] theorem digest_eq : @digest = @digestCompiled := by
  funext pieces
  exact Fin.ext ((congrArg Sha256.packed pieces.pack_eq).trans (Sha256.packed_of _))

/-- The digest is of the bytes: pieces with the same bytes have one digest. -/
theorem digest_congr {first second : Pieces} (same : first.write = second.write) :
    first.digest = second.digest := by
  simp only [digest_eq, digestCompiled, same]

/-- The bytes of the digest are those that SHA-256 gives of the bytes. -/
theorem lastBytes_digest (pieces : Pieces) :
    lastBytes 32 pieces.digest.val = (Sha256.hash ⟨pieces.write.toArray⟩).data.toList := by
  refine number_injective
    ((length_lastBytes 32 _).trans (Array.length_toList.trans (Sha256.size_hash _)).symm) ?_
  rw [number_lastBytes, digest_eq]
  exact Nat.mod_eq_of_lt (number_hash_lt _)

/-- Pieces with one digest have the same bytes, or their bytes collide under SHA-256. -/
theorem eq_or_collide {first second : Pieces} (same : first.digest = second.digest) :
    first.write = second.write ∨ Sha256.Collide first.write second.write := by
  refine (Classical.em _).imp_right fun other => ⟨other, ?_⟩
  have written := (lastBytes_digest first).symm.trans
    ((congrArg (lastBytes 32 ·.val) same).trans (lastBytes_digest second))
  exact ByteArray.ext (Array.toList_inj.mp written)

end

end Pieces

end Quod.Datum.Bytes
