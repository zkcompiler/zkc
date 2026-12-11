module

public import Quod.Datum.Key
public import Quod.Bytes.Frame

/-!
# The canonical bytes of a key

A key is the number of its name's bytes, so its canonical bytes are those bytes, and a reader
accepts the ones that are text. They are apart from the key: what reads a key by evaluation,
as a statement does, reads no bytes.
-/

namespace Quod.Datum

public section

namespace Key

/-- A key after `out`: its bytes. -/
def write (out : ByteArray) (key : Key) : ByteArray :=
  Bytes.writeBytes out key.bytes

/-- A key: its bytes. Every sequence of bytes is the bytes of one key, so every key that is
written is read back, and no key has two sequences of bytes. -/
def read : Bytes.Reader Key :=
  ofBytes <$> Bytes.readBytes

end Key

end

end Quod.Datum
