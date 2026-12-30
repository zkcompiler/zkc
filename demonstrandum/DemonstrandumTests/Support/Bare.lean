module

public import Demonstrandum.Bridge.World.Assembly
public import DemonstrandumTests.Support.Unwritten

/-!
# An assembly of nothing

The tests of statements over code written by hand need a vocabulary, a library and an assembly, and
read nothing of them: here the three declare nothing, and code of the vocabulary has no slot.
-/

namespace DemonstrandumTests.Bare

open Demonstrandum Quod.Datum

@[expose] public section

/-- The vocabulary that declares nothing. -/
def vocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- The library of no unit. -/
def library : Library vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := []
  readers := ReadersAligned.empty rfl
  formats := DemonstrandumTests.unwritten _
  supplied := rfl

/-- The assembly of no unit and no service. -/
def install : Assembly vocabulary :=
  ⟨library, ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩,
    []⟩

/-- Code of the vocabulary with no slot. -/
def code (args : List Ty) (result : Ty) (body : Body) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, args, result, ⟨[], []⟩⟩, body } 0 [] [] [] []

end

end DemonstrandumTests.Bare
