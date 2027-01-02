module

import Demonstrandum.Semantics.Kind
import DemonstrandumTests.Support.Unwritten
import Mathlib.Algebra.Module.TransferInstance
import QuodLibrary.PrimeGroup.Unsized
import QuodLibrary.Transport.Spec

/-!
# An interpretation that has a group with its scalars, and what code means there

A vocabulary declares the unit where it holds the scalars, the elements and the four functions with
their types, beside whatever else it has (`Declared`). An interpretation of it has the operations of
a module where the four functions are those of a ring at its scalars and of a module over it at its
group (`OfModule`). The two together say the four equations, and the unit alone has both.

The arithmetic of a field has the key of the scalars and no group, so it does not declare the unit,
nor does a vocabulary that leaves one of the four functions out. Another group at the same elements
is not the one of an interpretation that declares the unit. One that does not declare it is of every
module: this is why the two are asked together.

Where both hold, a definition over the unit means the function that it is as typed code. Typed code
says a function by its place, and the places are those of the operators in the record of the unit.
-/

namespace QuodLibraryTests.PrimeGroup.Unsized

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary
open QuodLibrary.PrimeGroup hiding meaning

/-! ## Vocabularies -/

/-- What the unit of a line and the group declare together. -/
def beside : Vocabulary :=
  UnitData.vocabulary [] [QuodLibrary.Transport.declarations 64 1, declarations]

/-- The check of a vocabulary passes it, and it has two functions and an operation beside the
group. -/
example : passed beside.check = true ∧ beside.functions.length = 6 ∧
    beside.operations.length = 1 := by decide +kernel

instance : Declared beside where
  holds := by decide +kernel

/-- Whether the same declares the unit with one of its functions left out, or none. -/
def declaresWithout (left : Option Key) : Bool :=
  { beside with functions := beside.functions.filter (some ·.key != left) }.holds vocabulary

/-- With each function it does, and with one left out it does not, whichever it is. -/
example : declaresWithout none = true ∧
    (vocabulary.functions.map (declaresWithout <| some ·.key)).any id = false := by decide +kernel

/-- The arithmetic does not declare the unit, nor does the unit with a group that a coin is drawn
from. -/
example : Arithmetic.vocabulary.holds vocabulary = false ∧
    { beside with types := [⟨key% "field", true⟩, ⟨key% "group", true⟩] }.holds vocabulary =
      false := by decide +kernel

/-- **Typed code has a function where the record has its operator.** What is printed of a text takes
the place from the record. -/
example : primitives.map (·.key) = record.operators.map (·.2) := by decide +kernel

/-! ## The unit alone -/

section

variable (modulus order bytes scalarBytes : Nat) [NeZero modulus] [NeZero order]
  (fits : modulus ≤ 256 ^ bytes) (scalarFits : order ≤ 256 ^ scalarBytes)

/-- What the unit alone means at numbers. -/
abbrev interpretation : Interpretation
    (PlacedUnit.vocabulary [] [placed modulus order bytes scalarBytes fits scalarFits]) :=
  (PlacedUnit.library (alone modulus order bytes scalarBytes fits scalarFits)).interpretation

instance : Declared
    (PlacedUnit.vocabulary [] [placed modulus order bytes scalarBytes fits scalarFits]) where
  holds := show (UnitData.vocabulary [] [declarations]).holds vocabulary = true by decide +kernel

/-- The scalars are the residues of the order, and the elements those of the modulus whose power by
the order is one. -/
instance : Ring (Scalar (interpretation modulus order bytes scalarBytes fits scalarFits)) :=
  inferInstanceAs (Ring (ZMod order))

instance : AddCommGroup
    (GroupElement (interpretation modulus order bytes scalarBytes fits scalarFits)) :=
  inferInstanceAs (AddCommGroup (PrimeGroup.Element modulus order))

instance : Module (Scalar (interpretation modulus order bytes scalarBytes fits scalarFits))
    (GroupElement (interpretation modulus order bytes scalarBytes fits scalarFits)) :=
  inferInstanceAs (Module (ZMod order) (PrimeGroup.Element modulus order))

/-- **The unit alone has the operations of a module.** -/
instance : OfModule (interpretation modulus order bytes scalarBytes fits scalarFits) :=
  .of_laws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- **The four equations**, at an interpretation that has both: here the multiple. -/
example (scalar : ZMod order) (element : PrimeGroup.Element modulus order) :
    (interpretation modulus order bytes scalarBytes fits scalarFits).apply key% "group.scale"
        ⟨[], []⟩ [.primitive key% "field" scalar, .primitive key% "group" element] =
      .ok (.primitive key% "group" (scalar • element)) :=
  (OfModule.laws (I := interpretation modulus order bytes scalarBytes fits scalarFits)).2.2.2
    scalar element

/-- The values past the end are the two zeros. -/
example : past (interpretation modulus order bytes scalarBytes fits scalarFits) key% "field" =
      (0 : ZMod order) ∧
    past (interpretation modulus order bytes scalarBytes fits scalarFits) key% "group" =
      (0 : PrimeGroup.Element modulus order) := ⟨rfl, rfl⟩

/-- **Another group at the same elements is not the one of the unit**: where zero and another
element are exchanged, the sum of the two is zero. -/
example (other : PrimeGroup.Element modulus order) (apart : other ≠ 0) :
    let I := interpretation modulus order bytes scalarBytes fits scalarFits
    let exchanged : GroupElement I ≃ PrimeGroup.Element modulus order := Equiv.swap 0 other
    letI : AddCommGroup (GroupElement I) := exchanged.addCommGroup
    letI : Module (Scalar I) (GroupElement I) := exchanged.addEquiv.module (ZMod order)
    ¬ OfModule I := by
  intro I exchanged law
  rcases law.agree.2.2.1 [] [.primitive key% "group" (0 : PrimeGroup.Element modulus order),
      .primitive key% "group" other] ((0 : PrimeGroup.Element modulus order), other, ())
      (by refine ⟨_, _, rfl, ?_, _, _, rfl, ?_, rfl⟩ <;> rfl) with ⟨value, gives, is⟩ | fault
  · have sum : .primitive key% "group" ((0 : PrimeGroup.Element modulus order) + other) = value :=
      Except.ok.inj gives
    have same := eq_of_heq (Val.primitive.inj (sum.trans is)).2
    change (0 : PrimeGroup.Element modulus order) + other =
      (Equiv.swap 0 other).symm (Equiv.swap 0 other 0 + Equiv.swap 0 other other) at same
    simp at same
    exact apart same
  · cases fault

end

/-! ## Code -/

/-- A definition `moved(one, other, by)`: an element and the multiple of another, in the order in
which the text writes the two. -/
def moved (scaled : List Nat) (sum : List Nat) : Resolved :=
  let scalar : Ty := .primitive key% "field"
  let element : Ty := .primitive key% "group"
  .mk {
    vocabulary := PrimeGroup.vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, [element, element, scalar], element, ⟨[], []⟩⟩
    body := .mk [
      .compute element (.function key% "group.scale" ⟨[], []⟩ scaled),
      .compute element (.function key% "group.add" ⟨[], []⟩ sum)] 0 } 0 [] [] [] []

/-- The one that gives `one + by * other`, as typed code. -/
def movedTyped : Function primitives where
  parameters := [elementShape, elementShape, scalarShape]
  result := elementShape
  body :=
    .compute (.function (.at 3 rfl) [] (.at [0, 1] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [3, 0] rfl)) <|
    .result (.at 0 rfl)

/-- **Code over the unit means its function wherever the unit has the operations of a module**, here
with the unit of a line beside it. -/
example {I : Interpretation beside} [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] (one other : GroupElement I)
    (by_ : Scalar I) :
    Demonstrandum.meaning I (moved [0, 1] [3, 0]) []
        [encode I.carrier (.primitive key% "group") one,
          encode I.carrier (.primitive key% "group") other,
          encode I.carrier (.primitive key% "field") by_] =
      pure (encode I.carrier (.primitive key% "group") (one + by_ • other)) :=
  PrimeGroup.means I (function := movedTyped) (program := moved [0, 1] [3, 0])
    (by decide +kernel) [] rfl (one, other, by_, ())
    (known := (one, other, by_, ())) (.typed (.typed (.typed .nil)))

/-- The one that multiplies the other element is not that typed code, and one that adds them in
another order is not. -/
example : movedTyped.is (moved [0, 1] [3, 0]) = true ∧
    movedTyped.is (moved [0, 2] [2, 0]) = false ∧
    movedTyped.is (moved [0, 1] [0, 3]) = false := by decide +kernel

/-! ## Interpretations without the unit -/

/-- An interpretation with no function, whose elements are the integers. -/
def bare : Interpretation ⟨[], [], [], []⟩ where
  checked := by decide +kernel
  carrier := fun _ => Int
  inhabited := fun _ => ⟨(0 : Int)⟩
  functions := ()
  equal := fun _ => inferInstanceAs (DecidableEq Int)
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

/-- **It is of every module at its elements**, for each call of the unit is a fault there. It does
not declare the unit, and nothing is said of code over it. -/
example (ring : Ring (Scalar bare)) (group : AddCommGroup (GroupElement bare))
    (module_ : Module (Scalar bare) (GroupElement bare)) : OfModule bare :=
  ⟨fun _ _ _ _ => .inr rfl, fun _ _ _ _ => .inr rfl, fun _ _ _ _ => .inr rfl,
    fun _ _ _ _ => .inr rfl, trivial⟩

example : ¬ Declared ⟨[], [], [], []⟩ := fun held => absurd held.holds (by decide +kernel)

end QuodLibraryTests.PrimeGroup.Unsized
