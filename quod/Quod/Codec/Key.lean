module

public import Quod.Datum.Key
import Quod.Datum.KeyBytes
public import Quod.Bytes.Frame

/-!
# The canonical bytes of a key

A key is the number of its name's bytes, so its canonical bytes are those bytes, as a sequence
of bytes, and a reader accepts any of them. They are apart from the key: what reads a key by
evaluation, as a statement does, reads no bytes.

Every key is read back from its bytes (`Key.read_write`): the key of the bytes of a key is the
key (`Key.ofBytes_bytes`).
-/

namespace Quod.Datum

@[expose] public section

namespace Key

/-- The pieces of a key: its bytes. -/
def pieces (key : Key) : Bytes.Pieces := .bytes key.bytes.data.toList

/-- The canonical bytes of a key. -/
abbrev write (key : Key) : List UInt8 := key.pieces.write

/-- A key: its bytes. Every sequence of bytes is the bytes of one key. -/
def read : Bytes.Reader Key := do
  let bytes ← Bytes.bytes
  return ofBytes ⟨bytes.toArray⟩

end Key

end

/-! ## The bytes of a key read back -/

public section

namespace Key

/-- A key is read back from its bytes, followed by any bytes. -/
theorem read_write : Bytes.ReadsBack read write := by
  intro key rest
  simp only [read, write, pieces, Bytes.Pieces.writes, StateT.run_bind, Bytes.bytes_write,
    Bytes.ok_bind]
  change Except.ok (ofBytes ⟨key.bytes.data.toList.toArray⟩, rest) = _
  rw [Array.toArray_toList, ofBytes_bytes]

theorem write_ne_nil (key : Key) : write key ≠ [] := Bytes.writeBytes_ne_nil _

theorem write_injective : Function.Injective write := read_write.injective

end Key

end

end Quod.Datum
