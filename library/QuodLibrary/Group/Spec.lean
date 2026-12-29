module

public import QuodLibrary.Group.Datum
public import QuodLibrary.Arithmetic.Spec
public import Demonstrandum.Statement.Ownership
public import Mathlib.Algebra.Module.Defs

/-!
# The group unit over a module of the field

The group is any module over the field, with a generator; its functions are the module's
operations. The arithmetic unit is read at the carriers of the group, which give the field where the
arithmetic unit does.

The problem of the discrete logarithm is the unit's: the game draws a scalar uniformly, shows
the generator multiplied by it, and the player wins where it gives the scalar. Its advantage
is small only where the group is: the unit states no bound of it.

**The operators of the unit are those of the module** (`operator_law`): at all values the function
under `+` gives the sum of two elements, and the one under `*` the multiple of an element by a
scalar.
-/

namespace QuodLibrary.Group

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodLibrary.Arithmetic (field)

@[expose] public section

variable (F : Type) [Field F] [DecidableEq F] (G : Type) [AddCommGroup G] [Module F G]
  [DecidableEq G]

/-- The carriers, by key: the group, and the arithmetic unit's carriers otherwise. -/
def carrier : Carriers := fun key => if key = key% "group" then G else Arithmetic.carrier F key

omit [DecidableEq F] [Module F G] [DecidableEq G] in
theorem inhabited (key : Key) : Nonempty (carrier F G key) := by
  unfold carrier
  split
  · exact ⟨0⟩
  · exact Arithmetic.inhabited F key

/-- Equality of each carrier is decided: the group's, and the arithmetic unit's otherwise. -/
def equal (key : Key) : DecidableEq (carrier F G key) :=
  if group : key = key% "group" then
    cast (congrArg DecidableEq (by simp [carrier, group] : G = carrier F G key))
      (inferInstance : DecidableEq G)
  else
    cast (congrArg DecidableEq
      (by simp [carrier, group] : Arithmetic.carrier F key = carrier F G key))
      (Arithmetic.equal F key)

/-- The arithmetic unit at the carriers of the group: its functions, which give the field where
the arithmetic unit's carriers do. -/
def arithmetic : UnitSpec (carrier F G) where
  declarations := Arithmetic.declarations
  functions :=
    ((.total fun _ (natural, ()) => Arithmetic.ofNatural F natural :
        FunctionMeaning (carrier F G) (Arithmetic.function key% "field.of" [.nat] field)),
     (.total fun _ (left, right, ()) => Arithmetic.plus F left right :
        FunctionMeaning (carrier F G) (Arithmetic.function key% "field.add" [field, field] field)),
     (.total fun _ (value, ()) => Arithmetic.inverse F value :
        FunctionMeaning (carrier F G) (Arithmetic.function key% "field.inv" [field] field)),
     (.total fun _ (left, right, ()) => Arithmetic.times F left right :
        FunctionMeaning (carrier F G) (Arithmetic.function key% "field.mul" [field, field] field)),
     (.total fun _ (left, right, ()) => Arithmetic.minus F left right :
        FunctionMeaning (carrier F G) (Arithmetic.function key% "field.sub" [field, field] field)),
     ())

def plus (left right : G) : G := left + right
def scale (scalar : F) (element : G) : G := scalar • element

/-- **The game of the discrete logarithm**: a scalar drawn uniformly, the generator multiplied
by it shown, and won where the player gives the scalar. The player asks nothing. -/
noncomputable def logarithmGame [SampleableType F] (generator : G) : Game :=
  Game.search []ₒ (⟨fun query => PEmpty.elim query⟩ : QueryImpl.Stateful unifSpec []ₒ Unit) ()
    (StateT.lift ((fun scalar : F => (scalar, scalar • generator)) <$> ($ᵗ F)))
    (fun scalar (given : F) => pure (decide (given = scalar))) 0 []

/-- The unit at a generator: the group's functions and the problem of the discrete logarithm. -/
noncomputable def entry [SampleableType F] (generator : G) : UnitSpec (carrier F G) where
  declarations := declarations
  functions :=
    ((.total fun _ (left, right, ()) => plus G left right :
        FunctionMeaning (carrier F G) (function key% "group.add" [group, group] group)),
     (.total fun _ (scalar, element, ()) => scale F G scalar element :
        FunctionMeaning (carrier F G) (function key% "group.scale" [field, group] group)),
     (.total fun _ _ => generator :
        FunctionMeaning (carrier F G) (function key% "group.generator" [] group)), ())
  problems := [(discreteLogarithm, logarithmGame F G generator)]

/-! ## The operators -/

section Operators

variable [SampleableType F] (generator : G)

/-- The unit beside the arithmetic unit, as a library. No type is written as bytes. -/
noncomputable def library :
    Library (UnitData.vocabulary [] [Arithmetic.declarations, declarations]) where
  checked := rfl
  carrier := carrier F G
  inhabited := inhabited F G
  units := [arithmetic F G, entry F G generator]
  equal := equal F G
  formats := ⟨fun _ _ _ => .empty, fun _ _ _ => none⟩
  readers := ReadersAligned.empty rfl
  supplied := rfl

/-- Whether operators are those of the module: the list has `+` and `*`, in this order and nothing
else, and at all values the function under each gives what the operation of the module gives, of two
elements, and of a scalar and an element. -/
def OperatorLaw (operators : List (UnitOperator × Key)) : Prop :=
  let I := (library F G generator).interpretation
  let scalar (value : F) : Val I.carrier := .primitive key% "field" value
  let element (value : G) : Val I.carrier := .primitive key% "group" value
  ∀ (x : F) (g h : G),
    (operators.map fun (operator, function) =>
      (operator, I.apply function ⟨[], []⟩ (match operator with
        | .plus => [element g, element h]
        | .minus | .times | .power => [scalar x, element g]))) =
    [(.plus, .ok (element (g + h))), (.times, .ok (element (x • g)))]

/-- **The operators of the unit are those of the module.** -/
theorem operator_law : OperatorLaw F G generator operators := fun _ _ _ => rfl

end Operators

end

end QuodLibrary.Group
