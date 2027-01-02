module

public import Demonstrandum.Semantics.Unsized.Means
public import QuodLibrary.PrimeGroup.Module
public import QuodLibrary.PrimeGroup.Unit

/-!
# A group with its scalars as functions that typed code calls

The functions of the unit with the shapes of their types (`primitives`), and what each is where the
scalars are a ring and the elements a module over it (`operations`): the sum and the product of two
scalars, the sum of two elements, and the multiple of an element by a scalar.

What code over the unit means (`means`) is said at every interpretation that has the unit, whatever
units stand beside it. Two things are asked. The vocabulary declares the unit (`Declared`), which a
program decides: code is then checked in the unit's own vocabulary, once. And the functions there
are those of the module (`OfModule`), which four equations say (`OfModule.of_laws`) and which says
no less than these (`OfModule.laws`).
-/

namespace QuodLibrary.PrimeGroup

open Quod.Datum Demonstrandum Demonstrandum.Unsized

@[expose] public section

/-- The shape of a scalar. -/
abbrev scalarShape : Shape := .primitive key% "field"

/-- The shape of an element of the group. -/
abbrev elementShape : Shape := .primitive key% "group"

/-- The functions of the unit, with their shapes. -/
def primitives : List Primitive := [
  ⟨key% "field.add", [scalarShape, scalarShape], scalarShape⟩,
  ⟨key% "field.mul", [scalarShape, scalarShape], scalarShape⟩,
  ⟨key% "group.add", [elementShape, elementShape], elementShape⟩,
  ⟨key% "group.scale", [scalarShape, elementShape], elementShape⟩]

/-- What the functions are over a ring that stands at the key of the scalars and a module over it
at the key of the group. -/
def operations (carrier : Carriers) [Ring (carrier key% "field")]
    [AddCommGroup (carrier key% "group")] [Module (carrier key% "field") (carrier key% "group")] :
    Primitive.Values carrier primitives :=
  let F := carrier key% "field"
  let G := carrier key% "group"
  (fun _ values => HAdd.hAdd (α := F) (β := F) (γ := F) values.1 values.2.1,
    fun _ values => HMul.hMul (α := F) (β := F) (γ := F) values.1 values.2.1,
    fun _ values => HAdd.hAdd (α := G) (β := G) (γ := G) values.1 values.2.1,
    fun _ values => HSMul.hSMul (α := F) (β := G) (γ := G) values.1 values.2.1, ())

/-- **A vocabulary that declares the unit**, beside whatever else it declares. -/
class Declared (v : Vocabulary) : Prop where
  holds : v.holds vocabulary = true

instance : Declared vocabulary where
  holds := by decide +kernel

section

variable {v : Vocabulary} (I : Interpretation v)

/-- The scalars in an interpretation. -/
abbrev Scalar : Type := I.carrier key% "field"

/-- The elements of the group in an interpretation. -/
abbrev GroupElement : Type := I.carrier key% "group"

/-- The equality of scalars is decided as the interpretation decides it. -/
instance : DecidableEq (Scalar I) := I.equal key% "field"

/-- So is that of elements. -/
instance : DecidableEq (GroupElement I) := I.equal key% "group"

/-- **An interpretation whose functions are those of a module**, the one given at its group over
the ring at its scalars. It is meant with `Declared`: alone it says nothing of a function that the
vocabulary does not declare (`Interprets`), and with it that the two sums, the product and the
multiple are those of the module (`OfModule.laws`). -/
class OfModule [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] : Prop where
  agree : Interprets I primitives (operations I.carrier)

/-- The value past the end of a sequence: zero among the scalars and in the group, and at another
key some value that the interpretation has. -/
noncomputable def past [Zero (Scalar I)] [Zero (GroupElement I)] (key : Key) : I.carrier key :=
  if same : key = key% "field" then cast (congrArg I.carrier same.symm) (0 : Scalar I)
  else if same : key = key% "group" then cast (congrArg I.carrier same.symm) (0 : GroupElement I)
  else Classical.choice (I.inhabited key)

/-- What the unit declares is declared where the unit is. -/
private theorem declared [Declared v] {key : Key} {declaration : FunctionDecl}
    (own : vocabulary.functionInScope? key = some declaration) :
    v.functionInScope? key = some declaration :=
  Vocabulary.functionInScope?_of_holds Declared.holds own

variable {I} [Ring (Scalar I)] [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)]

/-- **Four equations say that the functions are those of the module**: what each gives at scalars
and at elements. -/
theorem OfModule.of_laws [Declared v]
    (add : ∀ left right : Scalar I, I.apply key% "field.add" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left + right)))
    (mul : ∀ left right : Scalar I, I.apply key% "field.mul" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left * right)))
    (join : ∀ left right : GroupElement I, I.apply key% "group.add" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left + right)))
    (scale : ∀ (scalar : Scalar I) (element : GroupElement I),
      I.apply key% "group.scale" ⟨[], []⟩ [.primitive _ scalar, .primitive _ element] =
        .ok (.primitive _ (scalar • element))) : OfModule I where
  agree := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rintro sizes _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (add _ _) sizes
    · rintro sizes _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (mul _ _) sizes
    · rintro sizes _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (join _ _) sizes
    · rintro sizes _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      exact right_of_apply I (declared rfl) rfl (scale _ _) sizes

/-- **Where the unit is declared, `OfModule` says the four equations** of `OfModule.of_laws`. So an
interpretation with both has the functions of the module at these keys, and no others. -/
theorem OfModule.laws [Declared v] [OfModule I] :
    (∀ left right : Scalar I, I.apply key% "field.add" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left + right))) ∧
    (∀ left right : Scalar I, I.apply key% "field.mul" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left * right))) ∧
    (∀ left right : GroupElement I, I.apply key% "group.add" ⟨[], []⟩
      [.primitive _ left, .primitive _ right] = .ok (.primitive _ (left + right))) ∧
    ∀ (scalar : Scalar I) (element : GroupElement I),
      I.apply key% "group.scale" ⟨[], []⟩ [.primitive _ scalar, .primitive _ element] =
        .ok (.primitive _ (scalar • element)) := by
  obtain ⟨add, mul, join, scale, -⟩ := OfModule.agree (I := I)
  exact ⟨
    fun left right => apply_of_right I (declared (key := key% "field.add") rfl) rfl rfl rfl
      (left, right, ()) (add [] _ (left, right, ()) ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩),
    fun left right => apply_of_right I (declared (key := key% "field.mul") rfl) rfl rfl rfl
      (left, right, ()) (mul [] _ (left, right, ()) ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩),
    fun left right => apply_of_right I (declared (key := key% "group.add") rfl) rfl rfl rfl
      (left, right, ()) (join [] _ (left, right, ()) ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩),
    fun scalar element => apply_of_right I (declared (key := key% "group.scale") rfl) rfl rfl rfl
      (scalar, element, ())
      (scale [] _ (scalar, element, ()) ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩)⟩

variable (I) in
/-- **What a definition over the unit means**, at every size: the function that its typed code is,
of what it reads of its arguments. Two things are asked of the definition, and both are closed: that
the typed code is that of the definition, and that the definition is in the unit's vocabulary with
the types that it says. -/
theorem means [Declared v] [OfModule I] {function : Function primitives} {program : Resolved}
    (is : (function.is program && program.checked vocabulary false) = true)
    (given : List Nat) (counted : given.length = program.signature.naturals)
    (arguments : ElAll I.carrier (Ty.tidyAll given [] [] program.signature.parameters))
    {known : Shape.Values I.carrier function.parameters}
    (written : Shape.Written (past I) function.parameters
      (Ty.tidyAll given [] [] program.signature.parameters) arguments known) :
    Demonstrandum.meaning I program given (encodeAll I.carrier _ arguments) =
      pure (function.result.write (program.signature.result.tidy given [] [])
        (function.value (operations I.carrier) I.equal given known)) :=
  Function.meaning_eq Declared.holds OfModule.agree (Bool.and_eq_true_iff.mp is).1
    (Bool.and_eq_true_iff.mp is).2 given counted arguments written

end

end

end QuodLibrary.PrimeGroup
