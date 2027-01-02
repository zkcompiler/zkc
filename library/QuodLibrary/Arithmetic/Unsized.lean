module

public import Demonstrandum.Semantics.Unsized.Means
public import QuodLibrary.Arithmetic.Unit

/-!
# The arithmetic as functions that typed code calls

The functions of the arithmetic with the shapes of their types (`primitives`), and what each is
where the elements of the field are a ring (`ring`): the sum, the difference, the product, and the
element that a natural is. The inverse is not among them, so code that calls it is no typed code
over them.

What code over the arithmetic means (`means`) is said at every interpretation that has the
arithmetic, whatever units stand beside it. Two things are asked. The vocabulary declares the
arithmetic (`Declared`), which a program decides: code is then checked in the arithmetic's own
vocabulary, once. And the functions there are those of the ring (`OfRing`), which four equations
say (`OfRing.of_laws`) and which says no less than these (`OfRing.laws`). The unit alone is one such
interpretation.
-/

namespace QuodLibrary.Arithmetic

open Quod.Datum Demonstrandum Demonstrandum.Unsized

@[expose] public section

/-- The shape of an element of the field. -/
abbrev elementShape : Shape := .primitive key% "field"

/-- The functions of the arithmetic that typed code calls, with their shapes. The inverse is
none. -/
def primitives : List Primitive := [
  ⟨key% "field.add", [elementShape, elementShape], elementShape⟩,
  ⟨key% "field.sub", [elementShape, elementShape], elementShape⟩,
  ⟨key% "field.mul", [elementShape, elementShape], elementShape⟩,
  ⟨key% "field.of", [.nat], elementShape⟩]

/-- What the functions are over a ring that stands at the key of the field. -/
def ring (carrier : Carriers) [Ring (carrier key% "field")] : Primitive.Values carrier primitives :=
  let F := carrier key% "field"
  (fun _ values => HAdd.hAdd (α := F) (β := F) (γ := F) values.1 values.2.1,
    fun _ values => HSub.hSub (α := F) (β := F) (γ := F) values.1 values.2.1,
    fun _ values => HMul.hMul (α := F) (β := F) (γ := F) values.1 values.2.1,
    fun _ values => Nat.cast (R := F) values.1, ())

/-- **A vocabulary that declares the arithmetic**, beside whatever else it declares. -/
class Declared (v : Vocabulary) : Prop where
  holds : v.holds vocabulary = true

instance : Declared vocabulary where
  holds := by decide +kernel

section

variable {v : Vocabulary} (I : Interpretation v)

/-- The elements of the field in an interpretation. -/
abbrev Element : Type := I.carrier key% "field"

/-- The equality of elements is decided as the interpretation decides it. -/
instance : DecidableEq (Element I) := I.equal key% "field"

/-- **An interpretation whose arithmetic is that of a ring**, the one given at its field. It is
meant with `Declared`: alone it says nothing of a function that the vocabulary does not declare
(`Interprets`), and with it that the sum, the difference, the product and the element that a natural
is are those of the ring (`OfRing.laws`). The inverse is left open. -/
class OfRing [Ring (Element I)] : Prop where
  agree : Interprets I primitives (ring I.carrier)

/-- The value past the end of a sequence: zero in the field, and at another key some value that the
interpretation has. -/
noncomputable def past [Zero (Element I)] (key : Key) : I.carrier key :=
  if same : key = key% "field" then cast (congrArg I.carrier same.symm) (0 : Element I)
  else Classical.choice (I.inhabited key)

/-- What the arithmetic declares is declared where the arithmetic is. -/
private theorem declared [Declared v] {key : Key} {declaration : FunctionDecl}
    (own : vocabulary.functionInScope? key = some declaration) :
    v.functionInScope? key = some declaration :=
  Vocabulary.functionInScope?_of_holds Declared.holds own

variable {I} in
/-- **Four equations say that the arithmetic is that of the ring**: what each function gives at
elements, and at a natural. -/
theorem OfRing.of_laws [Declared v] [Ring (Element I)]
    (add : ∀ left right : Element I, I.apply key% "field.add" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left + right)))
    (sub : ∀ left right : Element I, I.apply key% "field.sub" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left - right)))
    (mul : ∀ left right : Element I, I.apply key% "field.mul" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left * right)))
    (of : ∀ natural : Nat, I.apply key% "field.of" ⟨[], []⟩ [.nat natural] =
      .ok (.primitive key% "field" (natural : Element I))) : OfRing I where
  agree := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rintro sizes _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (add _ _) sizes
    · rintro sizes _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (sub _ _) sizes
    · rintro sizes _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (mul _ _) sizes
    · rintro sizes _ _ ⟨_, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (of _) sizes

/-- **Where the arithmetic is declared, `OfRing` says the four equations** of `OfRing.of_laws`. So
an interpretation with both has the functions of the ring at these keys, and no others. -/
theorem OfRing.laws [Declared v] [Ring (Element I)] [OfRing I] :
    (∀ left right : Element I, I.apply key% "field.add" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left + right))) ∧
    (∀ left right : Element I, I.apply key% "field.sub" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left - right))) ∧
    (∀ left right : Element I, I.apply key% "field.mul" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left * right))) ∧
    ∀ natural : Nat, I.apply key% "field.of" ⟨[], []⟩ [.nat natural] =
      .ok (.primitive key% "field" (natural : Element I)) := by
  obtain ⟨add, sub, mul, of, -⟩ := OfRing.agree (I := I)
  exact ⟨
    fun left right => apply_of_right I (declared (key := key% "field.add") rfl) rfl rfl rfl
      (left, right, ()) (add [] _ (left, right, ()) ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩),
    fun left right => apply_of_right I (declared (key := key% "field.sub") rfl) rfl rfl rfl
      (left, right, ()) (sub [] _ (left, right, ()) ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩),
    fun left right => apply_of_right I (declared (key := key% "field.mul") rfl) rfl rfl rfl
      (left, right, ()) (mul [] _ (left, right, ()) ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩),
    fun natural => apply_of_right I (declared (key := key% "field.of") rfl) rfl rfl rfl
      (natural, ()) (of [] _ (natural, ()) ⟨_, _, rfl, rfl, rfl⟩)⟩

/-- **What a definition over the arithmetic means**, at every size: the function that its typed code
is, of what it reads of its arguments. Two things are asked of the definition, and both are closed:
that the typed code is that of the definition, and that the definition is in the arithmetic's
vocabulary with the types that it says. -/
theorem means [Declared v] [Ring (Element I)] [OfRing I] {function : Function primitives}
    {program : Resolved} (is : (function.is program && program.checked vocabulary false) = true)
    (given : List Nat) (counted : given.length = program.signature.naturals)
    (arguments : ElAll I.carrier (Ty.tidyAll given [] [] program.signature.parameters))
    {known : Shape.Values I.carrier function.parameters}
    (written : Shape.Written (past I) function.parameters
      (Ty.tidyAll given [] [] program.signature.parameters) arguments known) :
    Demonstrandum.meaning I program given (encodeAll I.carrier _ arguments) =
      pure (function.result.write (program.signature.result.tidy given [] [])
        (function.value (ring I.carrier) I.equal given known)) :=
  Function.meaning_eq Declared.holds OfRing.agree (Bool.and_eq_true_iff.mp is).1
    (Bool.and_eq_true_iff.mp is).2 given counted arguments written

end

/-! ## The unit alone -/

section Alone

variable (F : Type) [Ring F] [DecidableEq F] (inverses : Inverses F) (presented : Presented F)

instance : Declared (PlacedUnit.vocabulary [] [placed F inverses presented]) where
  holds := show (UnitData.vocabulary [] [declarations]).holds vocabulary = true by decide +kernel

/-- The elements in the unit alone are those of the ring that it is given. -/
instance : Ring (Element (interpretation F inverses presented)) := inferInstanceAs (Ring F)

instance : OfRing (interpretation F inverses presented) :=
  .of_laws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

end Alone

/-- Over a field they are those of the field. -/
instance (F : Type) [Field F] [DecidableEq F] (inverses : Inverses F) (presented : Presented F) :
    Field (Element (interpretation F inverses presented)) := inferInstanceAs (Field F)

end

end QuodLibrary.Arithmetic
