module

meta import Quod.Codec.Key
meta import Quod.Datum.Key
import Quod.Datum.Key
import QuodTests.Support.Expect

/-!
# Tests of keys

A key is the number of its name's bytes; its canonical bytes are the name's.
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

end QuodTests.Datum.Key
