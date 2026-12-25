module

import Demonstrandum.Bridge.Line.Transport
import DemonstrandumTests.Support.Unwritten

/-! A coin of a primitive type from a slot of the line, at an interpretation that ranks the type's
three values and at one that ranks nothing: which slots support the type, the coin that a slot
gives, and the general theorems of a slot at the type. -/

namespace DemonstrandumTests.Bridge.Line.Ranked

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- One primitive type, a coin type. -/
def vocabulary : Vocabulary := ⟨[⟨key% "trit", true⟩], [], [], []⟩

/-- An interpretation that ranks no primitive type. -/
def plain : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Fin 3
  inhabited := fun _ => ⟨0⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl

/-- The same interpretation with the trits ranked, each at itself. -/
def ranked : Interpretation vocabulary :=
  { plain with ranks := fun key => if key = key% "trit" then some (.bounded 3) else none }

/-- The coin type of trits. -/
def tritCoin : CoinTypeOf vocabulary := ⟨.primitive key% "trit", by decide +kernel⟩

-- A slot of one byte supports the ranked trits and a slot of no byte does not. Where the
-- interpretation ranks nothing, no slot supports them.
example : slotSupports ranked 1 tritCoin = true := by decide +kernel
example : slotSupports ranked 0 tritCoin = false := by decide +kernel
example : slotSupports plain 1 tritCoin = false := by decide +kernel
example (width : Nat) : slotSupports plain width tritCoin = false := rfl

-- The trit of the byte 200 is two, its residue modulo three, and there is none where the
-- interpretation ranks nothing.
example : slotCoin ranked 1 tritCoin (fun _ => 200) = some (2 : Fin 3) := by rfl
example : slotCoin plain 1 tritCoin (fun _ => 200) = none := by rfl

-- By the general theorems: every slot of one byte gives a trit, and a uniform slot of one byte is
-- within seventeen sixteenths of a uniform coin at every coin type.
example (slot : Fin 1 → Fin 256) : (slotCoin ranked 1 tritCoin slot).isSome :=
  slotCoin_isSome ranked 1 tritCoin (by decide +kernel) slot

example [∀ type, SampleableType (CoinOf ranked type)] :
    SlotWithin (Fin 1 → Fin 256) (slotCoin ranked 1) (17 / 16) :=
  slotRatio_one ▸ slotCoin_within ranked 1

end DemonstrandumTests.Bridge.Line.Ranked
