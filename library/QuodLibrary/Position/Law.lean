module

public import QuodLibrary.Position.Spec
public import Demonstrandum.Bridge.World.Units
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size

/-!
# The law of the sum of positions

The law of the unit at an interpretation (`PositionLaw`): at every bound, the function applied at
the bound and two positions below it is the remainder of their sum at the bound, in the form in
which a scheme reads a function's meaning through its interpretation. A valid library that holds
the unit is an installation of it (`PositionLaw.ofLibrary`): the interpretation takes the
function's meaning from the unit (`Demonstrandum.Library.apply_of_valid`).
-/

namespace QuodLibrary.Position

open Quod.Datum Demonstrandum

@[expose] public section

/-- **The law of the sum of positions** at an interpretation: at a bound, of two positions below
it, the remainder of their sum at the bound. -/
def PositionLaw {v : Vocabulary} (I : Interpretation v) : Prop :=
  ∀ (bound : Nat) (first second : Fin bound),
    I.apply add.key ⟨[bound], []⟩ [.nat first.val, .nat second.val] =
      .ok (.nat ((first.val + second.val) % bound))

/-- **The law at a library that holds the unit**: a valid library takes the function's meaning
from the unit. -/
theorem PositionLaw.ofLibrary {v : Vocabulary} (library : Library v)
    (valid : Ownership.valid v library.declarations = true)
    (supplied : entry library.carrier ∈ library.units) :
    PositionLaw library.interpretation := by
  intro bound first second
  refine (library.apply_of_valid valid supplied (key := add.key)
    (found := ⟨add, (entry library.carrier).functions.1⟩) rfl
    (by exact (by decide : add.key ∉ typedCore.map (·.key))) _ _).trans ?_
  unfold FunctionMeaning.call
  split
  · have sized : (Size.parameter 0).eval [bound] [] = bound := Size.eval_parameter _ _ 0
    have decoded : decodeAll library.carrier (Ty.evalAll [bound] [] [] add.parameters)
        [.nat first.val, .nat second.val] =
          some (Fin.cast sized.symm first, Fin.cast sized.symm second, ()) :=
      decodeAll_encodeAll library.carrier (Ty.evalAll [bound] [] [] add.parameters)
        (Fin.cast sized.symm first, Fin.cast sized.symm second, ())
    dsimp only
    erw [decoded]
    show Except.ok (Val.nat ((first.val + second.val) % (Size.parameter 0).eval [bound] [])) = _
    rw [sized]
    rfl
  · rename_i apart
    exact absurd rfl apart

end

end QuodLibrary.Position
