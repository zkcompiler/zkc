module

import Demonstrandum.Bridge.World.Units
import DemonstrandumTests.Support.Unwritten

/-! The law of a unit's function in a library: a library of one unit with one function applies it
through its interpretation as the unit's meaning calls it, at every argument. The shadowing that
the law reads past: a key that a unit's list holds twice is found at its first entry, and two
units that declare one key give no meaning, so no library holds them. The control: a key of the
core is answered by the core, so the law is stated at a key of no core function. -/

namespace DemonstrandumTests.Bridge.World.Units

open Demonstrandum Quod.Datum

/-- The negation of a Boolean. -/
def flip : FunctionDecl := ⟨key% "units.flip", ⟨0, []⟩, [.bool], .bool, false, false⟩

def vocabulary : Vocabulary := ⟨[], [flip], [], []⟩

def declarations : UnitData := ⟨⟨key% "units", 1⟩, vocabulary, vocabulary⟩

def carrier : Carriers := fun _ => Unit

def negation : FunctionMeaning carrier flip := .total fun _ (bit, ()) => !bit

def entry : UnitSpec carrier where
  declarations := declarations
  functions := (negation, ())

def library : Library vocabulary where
  checked := rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  units := [entry]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

theorem valid : Ownership.valid vocabulary library.declarations = true := by decide +kernel

-- The law: through the interpretation, the function is the unit's meaning, at every argument.
theorem applies (arguments : List (Val carrier)) :
    library.interpretation.apply flip.key ⟨[], []⟩ arguments =
      negation.call ⟨[], []⟩ arguments :=
  library.apply_of_valid valid (List.mem_singleton_self _) (key := flip.key)
    (found := ⟨flip, negation⟩) rfl (by decide) _ _

example (bit : Bool) :
    library.interpretation.apply flip.key ⟨[], []⟩ [.bool bit] = .ok (.bool !bit) :=
  (applies _).trans rfl

-- A key that a unit's list holds twice is found at its first entry.
example : FunctionMeanings.find (carrier := carrier) [flip, flip]
    (negation, (.total fun _ (bit, ()) => bit : FunctionMeaning carrier flip), ()) flip.key =
      some ⟨flip, negation⟩ := rfl

-- Two units that declare one key give it no meaning.
example : FunctionMeanings.ofUnits [entry.meanings, entry.meanings] [flip] = none := rfl

-- The control: a key of the core is a key of a core function, which the core answers first.
example : Core.formatRead.key ∈ typedCore.map (·.key) := by decide

end DemonstrandumTests.Bridge.World.Units
