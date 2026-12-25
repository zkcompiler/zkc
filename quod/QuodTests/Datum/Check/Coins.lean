module

import Quod.Datum.Check.Code
import Quod.Datum.Core

/-! The check of a call of the core's coin from bytes: the type of the coin is a coin type of the
vocabulary. A primitive type is one where its declaration says so, whatever its values are, which
the check does not know. -/

namespace QuodTests.Datum.Check.Coins

open Quod.Datum

/-- A primitive type that is declared a coin type, and one that is not. -/
def vocabulary : Vocabulary := ⟨[⟨key% "trit", true⟩, ⟨key% "word", false⟩], [], [], []⟩

/-- A program that reduces its bytes to a coin of a type. -/
def reduceAt (type : Ty) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bytes], .variant [.tuple [], type], ⟨[], []⟩⟩
  body := .mk [.compute (.variant [.tuple [], type])
    (.function Core.coinDecode.key ⟨[], [type]⟩ [0])] 0

-- Admitted at a declared coin type and at a Boolean.
example : (reduceAt (.primitive key% "trit")).check = .ok () := by decide +kernel
example : (reduceAt .bool).check = .ok () := by decide +kernel
-- Refused at a primitive type that is declared no coin type, at a type that is not declared and
-- at bytes.
example : (reduceAt (.primitive key% "word")).check ≠ .ok () := by decide +kernel
example : (reduceAt (.primitive key% "other")).check ≠ .ok () := by decide +kernel
example : (reduceAt .bytes).check ≠ .ok () := by decide +kernel

end QuodTests.Datum.Check.Coins
