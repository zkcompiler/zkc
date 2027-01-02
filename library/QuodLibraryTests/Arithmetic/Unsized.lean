module

import Demonstrandum.Semantics.Kind
import DemonstrandumTests.Support.Unwritten
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Data.ZMod.Basic
import QuodLibrary.Arithmetic.Unsized
import QuodLibrary.Transport.Spec

/-!
# An interpretation that has the arithmetic of a ring, and what code means there

A vocabulary declares the arithmetic where it holds the field, its five functions and their types,
beside whatever else it has (`Declared`). An interpretation of it has the arithmetic of a ring where
the sum, the difference, the product and the element that a natural is are those of the ring at its
field (`OfRing`). The two together say the four equations, and the unit alone has both, of the ring
that it is over.

A vocabulary without the arithmetic does not declare it, nor does one that leaves a function out,
that changes a declaration in any part, or whose field is no type of a coin. One with two functions
under a key of the arithmetic may declare it, and has no interpretation. Another ring at the same
elements is not the one of an interpretation that declares the arithmetic. One that does not declare
it is of every ring: this is why the two are asked together.

Where both hold, a definition over the arithmetic means the function that it is as typed code. Typed
code says a function by its place. The places are those of the operators in the record of the unit,
and behind them is the element that a natural is, which has no operator.
-/

namespace QuodLibraryTests.Arithmetic.Unsized

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary
open QuodLibrary.Arithmetic hiding meaning

/-! ## Vocabularies -/

/-- What the unit of a line and the arithmetic declare together. -/
def beside : Vocabulary :=
  UnitData.vocabulary [] [QuodLibrary.Transport.declarations 64 1, declarations]

/-- The check of a vocabulary passes it, and it has two functions and an operation beside the
arithmetic. -/
example : passed beside.check = true ∧ beside.functions.length = 7 ∧
    beside.operations.length = 1 := by decide +kernel

instance : Declared beside where
  holds := by decide +kernel

/-- Whether the same declares the arithmetic with one of its functions changed or left out. -/
def declares (key : Key) (change : FunctionDecl → Option FunctionDecl) : Bool :=
  { beside with functions := beside.functions.filterMap fun (one : FunctionDecl) =>
      if one.key = key then change one else some one }.holds Arithmetic.vocabulary

/-- With a function as it is it does, with one left out it does not, whichever it is. -/
example : (Arithmetic.vocabulary.functions.map (declares ·.key some)).all id = true ∧
    (Arithmetic.vocabulary.functions.map (declares ·.key fun _ => none)).any id = false := by
  decide +kernel

/-- **Each part of a declaration is compared**: another result, another number of arguments or of
naturals, a function that may stop, and one of statements alone. -/
example : declares key% "field.add" (fun one => some { one with result := .nat }) = false ∧
    declares key% "field.add" (fun one => some { one with
      parameters := .primitive key% "field" :: one.parameters }) = false ∧
    declares key% "field.add" (fun one => some { one with statics := ⟨1, []⟩ }) = false ∧
    declares key% "field.add" (fun one => some { one with guarded := true }) = false ∧
    declares key% "field.add" (fun one => some { one with statementOnly := true }) = false := by
  decide +kernel

/-- A line alone does not declare the arithmetic, nor does the arithmetic with a field that no coin
is drawn from. -/
example : (QuodLibrary.Transport.vocabulary 64 1).holds Arithmetic.vocabulary = false ∧
    { beside with types := [⟨key% "field", false⟩] }.holds Arithmetic.vocabulary = false := by
  decide +kernel

/-- A unit that declares a function under a key of the arithmetic, of naturals. -/
def other : UnitData :=
  let own : Vocabulary := ⟨[], [⟨key% "field.add", ⟨0, []⟩, [.nat, .nat], .nat, false, false⟩],
    [], []⟩
  ⟨⟨key% "other", 1⟩, own, own⟩

/-- **Two functions under one key have no interpretation.** With that unit after the arithmetic the
first of the two is found, so the arithmetic is declared, and before it it is not. The check passes
neither vocabulary, and an interpretation has one that passes. -/
example : (UnitData.vocabulary [] [declarations, other]).holds Arithmetic.vocabulary = true ∧
    (UnitData.vocabulary [] [other, declarations]).holds Arithmetic.vocabulary = false := by
  decide +kernel

example : IsEmpty (Interpretation (UnitData.vocabulary [] [declarations, other])) :=
  ⟨fun I => absurd (congrArg passed I.checked) (by decide +kernel)⟩

/-- **Typed code has a function where the record has its operator**, and behind these the element
that a natural is. What is printed of a text takes the place from the record. -/
example : primitives.map (·.key) = record.operators.map (·.2) ++ [key% "field.of"] := by
  decide +kernel

/-! ## Rings -/

section

variable (F : Type) [CommRing F] [DecidableEq F] (inverses : Inverses F) (presented : Presented F)

/-- What the unit alone gives, of the elements of its ring. -/
example (left right : F) : (ring (interpretation F inverses presented).carrier).1 []
    (left, right, ()) = left + right := rfl

/-- The value past the end is zero in the field, and a sequence with that value past its end is what
typed code computes with. -/
example : past (interpretation F inverses presented) key% "field" = (0 : F) := rfl

example (n : Nat) (items : Fin n → F) :
    nth items = Shape.loosen (past (interpretation F inverses presented))
      (.sequence (.primitive key% "field")) (.sequence n fun _ => .primitive key% "field") items :=
  rfl

/-- **The four equations**, at an interpretation that has both: here the difference. -/
example (left right : F) :
    (interpretation F inverses presented).apply key% "field.sub" ⟨[], []⟩
        [.primitive key% "field" left, .primitive key% "field" right] =
      .ok (.primitive key% "field" (left - right : F)) :=
  (OfRing.laws (I := interpretation F inverses presented)).2.1 left right

/-- **Another ring at the same elements is not the one of the unit**: where zero and one are
exchanged, the sum of the two is zero. -/
example [Nontrivial F] :
    letI : Ring (Element (interpretation F inverses presented)) := (Equiv.swap (0 : F) 1).ring
    ¬ OfRing (interpretation F inverses presented) := by
  intro law
  rcases law.agree.1 [] [.primitive key% "field" (0 : F), .primitive key% "field" (1 : F)]
      ((0 : F), (1 : F), ()) (by refine ⟨_, _, rfl, ?_, _, _, rfl, ?_, rfl⟩ <;> rfl)
    with ⟨value, gives, is⟩ | fault
  · have sum : .primitive key% "field" ((0 : F) + 1 : F) = value := Except.ok.inj gives
    have same := eq_of_heq (Val.primitive.inj (sum.trans is)).2
    change (0 : F) + 1 = (Equiv.swap (0 : F) 1).symm
      (Equiv.swap (0 : F) 1 0 + Equiv.swap (0 : F) 1 1) at same
    simp at same
  · cases fault

end

/-! ## Code -/

/-- A definition `joined<n>(left, right)` that joins two sequences item by item, by the function
that stands at a key of the arithmetic. -/
def joined (key : Key) : Resolved :=
  let field : Ty := .primitive key% "field"
  let items : Ty := .sequence field (.parameter 0)
  .mk {
    vocabulary := Arithmetic.vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨1, [items, items], items, ⟨[], []⟩⟩
    body := .mk [
      .compute (.tuple []) (.tuple []),
      .loop (.tuple [.tuple [], items]) (.parameter 0) (.tuple []) 0 [2, 1] field (.mk [
        .compute field (.function key ⟨[], []⟩ [2, 1]),
        .compute (.tuple [.tuple [], field]) (.tuple [1, 0])] 0),
      .compute items (.project 0 1)] 0 } 0 [] [] [] []

/-- The one that adds them, as typed code. -/
def addedTyped : Function primitives where
  parameters := [.sequence elementShape, .sequence elementShape]
  result := .sequence elementShape
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 2 rfl)) (.at 1 rfl))
      (.compute (.function (.at 0 rfl) [] (.at [2, 1] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- **Code over the arithmetic means its function wherever the arithmetic is that of a ring**, here
with the unit of a line beside it. One sequence is read as it is typed, with zero past its end, and
the other has a value at every natural. -/
example {I : Interpretation beside} [Ring (Element I)] [OfRing I] (n : Nat)
    (left : Fin n → Element I) (right : Nat → Element I) :
    Demonstrandum.meaning I (joined key% "field.add") [n]
        [encode I.carrier (.sequence n fun _ => .primitive key% "field") left,
          encode I.carrier (.sequence n fun _ => .primitive key% "field") fun place =>
            right place] =
      pure (encode I.carrier (.sequence n fun _ => .primitive key% "field") fun place =>
        nth left place + right place) :=
  Arithmetic.means I (function := addedTyped) (program := joined key% "field.add")
    (by decide +kernel) [n] rfl (left, fun place => right place, ())
    (known := ((nth left : Nat → Element I), right, ())) (.typed (.loose rfl .nil))

/-- The one that subtracts them is not that typed code. -/
example : addedTyped.is (joined key% "field.add") = true ∧
    addedTyped.is (joined key% "field.sub") = false := by decide +kernel

/-! ## Interpretations without the arithmetic -/

/-- An interpretation with no function, whose elements are the integers. -/
def bare : Interpretation ⟨[], [], [], []⟩ where
  checked := by decide +kernel
  carrier := fun _ => Int
  inhabited := fun _ => ⟨(0 : Int)⟩
  functions := ()
  equal := fun _ => inferInstanceAs (DecidableEq Int)
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

/-- **It is of every ring at its elements**, for each call of the arithmetic is a fault there. It
does not declare the arithmetic, and nothing is said of code over it. -/
example (any : Ring (Element bare)) : OfRing bare :=
  ⟨fun _ _ _ _ => .inr rfl, fun _ _ _ _ => .inr rfl, fun _ _ _ _ => .inr rfl,
    fun _ _ _ _ => .inr rfl, trivial⟩

example : ¬ Declared ⟨[], [], [], []⟩ := fun held => absurd held.holds (by decide +kernel)

end QuodLibraryTests.Arithmetic.Unsized
