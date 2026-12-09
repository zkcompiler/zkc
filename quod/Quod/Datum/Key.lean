module

public import Quod.Datum.Bytes

/-!
# Keys

A key names something that the vocabulary declares and that is bound outside the datum: a
primitive type, a primitive function, an operation. It is part of the canonical bytes, because
an interpretation and an implementation are bound to it. The name of a definition, of a
parameter or of a field is not a key and is not in the bytes.
-/

public section

namespace Quod.Datum

/-- The key of a declaration of the vocabulary. -/
structure Key where
  name : String
  deriving BEq

namespace Key

/-- A key after `out`. -/
def write (out : ByteArray) (key : Key) : ByteArray :=
  Bytes.writeText out key.name

/-- A key. -/
def read : Bytes.Reader Key :=
  Key.mk <$> Bytes.readText

end Key

end Quod.Datum
