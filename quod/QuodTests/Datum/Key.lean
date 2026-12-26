module

meta import Quod.Codec.Key
meta import Quod.Datum.Key
import Quod.Datum.Key
import Quod.Datum.KeyBytes
import QuodTests.Support.Expect

/-!
# Tests of keys

A key is the number of its name's bytes; its canonical bytes are the name's. A key within a use
has the bytes of the use, a slash and the bytes of the key.
-/

namespace QuodTests.Datum.Key

open Quod.Datum QuodTests

-- The literal is the key of the name, and the kernel decides two keys as two numbers.
example : key% "field" = Key.ofName "field" := by decide
example : key% "hash.absorb" ≠ key% "hash.squeeze" := by decide
example : key% "" = ⟨0⟩ := rfl
example : key% "a" = ⟨98⟩ := rfl

-- A sequence of bytes and its key determine each other, also with zero bytes in front.
#guard [[], [0], [0, 0], [255], [1, 0], [0, 1], [255, 255, 0], [102, 105, 101, 108, 100]].all
  fun (bytes : List UInt8) => (Key.ofBytes ⟨bytes.toArray⟩).bytes.data.toList == bytes
#guard (List.range 70000).all fun code => Key.ofBytes (Key.mk code).bytes == ⟨code⟩

-- The name of a key, where its bytes are text.
#guard (key% "group.exp").name? == some "group.exp"
#guard (key% "証明").name? == some "証明"
#guard (Key.ofBytes ⟨#[255]⟩).name? == none

-- The canonical bytes of a key are its name as text, and they read back.
#guard (key% "aé").write == Bytes.writeBytes "aé".toUTF8.data.toList
#guard (key% "aé").write == [3, 97, 195, 169]
#guard ["", "send", "group.exp", "∀ x, 証明"].all fun name =>
  gives (Bytes.readWhole Key.read (Key.ofName name).write) (Key.ofName name)
-- A key whose bytes are not text is read back as well: the reader is the writer's inverse on
-- every key, and two sequences of bytes are never read as one key.
#guard [⟨#[255]⟩, ⟨#[0]⟩, ⟨#[0, 0]⟩, ⟨#[255, 0, 128]⟩].all fun (bytes : ByteArray) =>
  gives (Bytes.readWhole Key.read (Key.ofBytes bytes).write) (Key.ofBytes bytes)
#guard Key.ofBytes ⟨#[0]⟩ != Key.ofBytes ⟨#[0, 0]⟩ && Key.ofBytes ⟨#[]⟩ != Key.ofBytes ⟨#[0]⟩
-- The reader reads one key and leaves the bytes after it; bytes cut short end too early.
#guard gives (Key.read.run ((key% "f").write ++ [7, 8])) (key% "f", [7, 8])
#guard refuses (Bytes.readWhole Key.read [3, 97]) .truncated
#guard refuses (Bytes.readWhole Key.read ((key% "f").write ++ [0])) (.trailing 1)

-- A key and its bytes determine each other, as laws.
example (key : Key) : Key.ofBytes key.bytes = key := Key.ofBytes_bytes key
example (bytes : ByteArray) : (Key.ofBytes bytes).bytes = bytes := Key.bytes_ofBytes bytes
example (first second : ByteArray) (same : Key.ofBytes first = Key.ofBytes second) :
    first = second := Key.ofBytes_injective same

-- A key within a use: the bytes of the use, a slash, the bytes of the key.
#guard (Key.within (key% "rows") (key% "tree.leaf")).bytes.data.toList ==
  "rows/tree.leaf".toUTF8.data.toList
example (use key : Key) : (Key.within use key).bytes =
    ⟨use.bytes.data ++ "/".toUTF8.data ++ key.bytes.data⟩ := Key.bytes_within use key

-- Two keys within one use are one key, and a key with no slash is within no use.
example (use first second : Key) (same : Key.within use first = Key.within use second) :
    first = second := Key.within_injective use same
example (use key : Key) : Key.within use key ≠ key% "field" :=
  Key.within_ne use key (by decide +kernel)

-- Controls: a key and its use are not determined together, since the slash may be the use's; and
-- a key with a slash is a key within a use.
example : Key.within key% "a" key% "b/c" = Key.within key% "a/b" key% "c" := by decide +kernel
example : Key.within key% "rows" key% "field" = key% "rows/field" := by decide +kernel

end QuodTests.Datum.Key
