module

import Demonstrandum.Semantics.UseKey
import Quod.Datum.KeyBytes

/-!
The key of a declaration of a use.

A key and its bytes determine each other: the bytes of the key of the byte zero are the byte zero,
and the keys of no byte and of the byte zero are two, where the numbers of the two sequences in
base 256 are one. The key of `tree.leaf` within the use `rows` is the key of `rows/tree.leaf`. It
is the key of no operation of the interaction, at every use; the key `send` is one, and a key with
a slash is a key within a use, so the premise of `Key.within_ne` is needed.
-/

namespace DemonstrandumTests.Semantics.UseKey

open Quod.Datum

example : (Key.ofBytes ⟨#[0]⟩).bytes = ⟨#[0]⟩ := Key.bytes_ofBytes _

-- Control: a zero byte is a digit of a key, as it is none of a number in base 256.
example : Key.ofBytes ⟨#[]⟩ ≠ Key.ofBytes ⟨#[0]⟩ := by decide +kernel

example : Key.within key% "rows" key% "tree.leaf" = key% "rows/tree.leaf" := by decide +kernel

example (use : Key) : Key.within use key% "tree.leaf" ≠ Key.within use key% "tree.node" :=
  fun same => absurd (Key.within_injective use same) (by decide +kernel)

example (use : Key) : Core.isInteraction (.declared (Key.within use key% "tree.leaf")) = false :=
  Core.isInteraction_within use _

-- Control: the key `send` is of the interaction.
example : Core.isInteraction (.declared key% "send") = true := by decide +kernel

example (use : Key) : Key.within use key% "tree.leaf" ≠ key% "send" :=
  Key.within_ne use _ (by decide +kernel)

-- Control: a key whose bytes have a slash is a key within a use, so `Key.within_ne` with no
-- premise on the other key is false.
example : Key.within key% "rows" key% "send" = key% "rows/send" := by decide +kernel
example (law : ∀ use key other : Key, Key.within use key ≠ other) : False :=
  law key% "rows" key% "send" key% "rows/send" (by decide +kernel)

end DemonstrandumTests.Semantics.UseKey
