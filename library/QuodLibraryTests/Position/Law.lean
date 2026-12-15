module

import QuodLibrary.Position.Law
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.KernelRfl

/-! The law of the sum of positions at the library of the unit alone: the instance that the
library gives, and the function through the interpretation, by the law and by the kernel, at
positions whose sum passes the bound. The control: a unit with the same declarations whose
meaning is its first position is not refused by the checks of a library, and its interpretation
fails the law. -/

namespace QuodLibraryTests.Position.Law

open Demonstrandum Quod.Datum QuodLibrary.Position

/-- The library of the unit alone. -/
def library : Library vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [entry _]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

theorem valid : Ownership.valid vocabulary library.declarations = true := by decide +kernel

/-- **The law at the library of the unit alone.** -/
theorem law : PositionLaw library.interpretation :=
  PositionLaw.ofLibrary library valid (List.mem_singleton_self _)

-- One and two below four are three; three and two are one, past the bound.
example : library.interpretation.apply add.key ⟨[4], []⟩ [.nat 1, .nat 2] = .ok (.nat 3) :=
  law 4 1 2
example : library.interpretation.apply add.key ⟨[4], []⟩ [.nat 3, .nat 2] = .ok (.nat 1) :=
  law 4 3 2
example : library.interpretation.apply add.key ⟨[4], []⟩ [.nat 3, .nat 2] = .ok (.nat 1) := by
  kernel_rfl

/-! ## The control -/

/-- A unit with the declarations of the sum whose meaning is its first position. -/
def firstOnly (carrier : Carriers) : UnitSpec carrier where
  declarations := declarations
  functions := ((.total fun _ (first, _, ()) => first : FunctionMeaning carrier add), ())

/-- The library of that unit alone. -/
def broken : Library vocabulary :=
  { library with units := [firstOnly _], supplied := rfl }

-- The checks of a library do not refuse it: the meanings are not what they check.
example : Ownership.valid vocabulary broken.declarations = true := by decide +kernel

-- Its interpretation fails the law: one and two below four are one there.
example : ¬ PositionLaw broken.interpretation := fun holds => by
  have computed : broken.interpretation.apply add.key ⟨[4], []⟩ [.nat 1, .nat 2] =
      .ok (.nat 1) := by
    kernel_rfl
  have apart := (holds 4 1 2).symm.trans computed
  injection apart with apart
  injection apart with apart
  exact absurd apart (by decide)

end QuodLibraryTests.Position.Law
