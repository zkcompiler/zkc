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
#guard (Key.write .empty (key% "aé")).data == (Bytes.writeText .empty "aé").data
#guard ["", "send", "group.exp", "∀ x, 証明"].all fun name =>
  gives ((·.1) <$> (Key.read.run (Key.write .empty (Key.ofName name))).run 0) (Key.ofName name)
-- A key whose bytes are not text is read back as well: the reader is the writer's inverse on
-- every key, and two sequences of bytes are never read as one key.
#guard [⟨#[255]⟩, ⟨#[0]⟩, ⟨#[0, 0]⟩, ⟨#[255, 0, 128]⟩].all fun (bytes : ByteArray) =>
  gives ((·.1) <$> (Key.read.run (Key.write .empty (Key.ofBytes bytes))).run 0) (Key.ofBytes bytes)
#guard Key.ofBytes ⟨#[0]⟩ != Key.ofBytes ⟨#[0, 0]⟩ && Key.ofBytes ⟨#[]⟩ != Key.ofBytes ⟨#[0]⟩

end QuodTests.Datum.Key
