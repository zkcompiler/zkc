module

public import Demonstrandum.Semantics.Spec.Interpretation
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Instantiate

/-!
# What it means to supply the same static arguments

An instance retains exactly the observations at the declared arities. Evaluation of a
well-scoped type factors through this instance. So does a call, including a failure to
decode or a stop. No hypothesis about the author's implementation is needed.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {signature : StaticSignature} {statics : Statics}

/-- Equality of what the signature asks for. -/
@[expose] def Statics.Agree (signature : StaticSignature) (first second : Statics) : Prop :=
  first.naturals = second.naturals ∧
    ∀ position arity, (signature.families.map (·.arity))[position]? = some arity →
      ∀ arguments : List Nat, arguments.length = arity →
        first.families.getD position (fun _ => .tuple []) arguments =
          second.families.getD position (fun _ => .tuple []) arguments

theorem Statics.counts (fits : statics.fits signature = true) :
    statics.naturals.length = signature.naturals ∧
    statics.families.length = signature.families.length := by
  simpa [Statics.fits] using fits

/-- Restricting to a signature keeps all and only the declared arguments. -/
theorem Statics.declared_eq {first second : Statics}
    (left : first.fits signature = true) (right : second.fits signature = true)
    (agree : Statics.Agree signature first second) :
    first.declared signature left = second.declared signature right := by
  obtain ⟨ns, fs⟩ := first
  obtain ⟨ns', gs⟩ := second
  obtain ⟨equal, agree⟩ := agree
  change ns = ns' at equal
  subst ns'
  unfold declared
  congr 1
  funext i xs count
  have inLeft : i.val < fs.length := (counts left).2.symm ▸ i.isLt
  have inRight : i.val < gs.length := (counts right).2.symm ▸ i.isLt
  have same := agree i.val _ (by rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl)
    xs count
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inLeft,
    List.getElem?_eq_getElem inRight, Option.getD_some] using same

/-- Extending a family for the type evaluator agrees with it at its own arity. -/
theorem TypeFamily.extend_eq (arity : Nat) (family : TypeFamily arity) (xs : List Nat)
    (count : xs.length = arity) : extend arity family xs = family xs count := by
  cases arity with
  | zero => obtain rfl := List.length_eq_zero_iff.mp count; rfl
  | succ n => simp [extend, count]

theorem Statics.agree_declared (fits : statics.fits signature = true) :
    Statics.Agree signature statics (statics.declared signature fits).values := by
  refine ⟨rfl, ?_⟩
  intro i arity found xs count
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
  have pos : i < signature.families.length := by simpa using hi
  have raw : i < statics.families.length := by rw [(counts fits).2]; exact pos
  have size : xs.length = signature.families[i].arity := by simpa using count
  simp [DeclaredStatics.values, List.getD, raw, pos, TypeFamily.extend_eq _ _ xs size,
    Statics.declared]

/-- Equality of restricted instances loses precisely the off-arity observations. -/
theorem Statics.declared_eq_iff {first second : Statics}
    (left : first.fits signature = true) (right : second.fits signature = true) :
    first.declared signature left = second.declared signature right ↔
      Statics.Agree signature first second := by
  refine ⟨fun equal => ?_, declared_eq left right⟩
  have one := agree_declared left
  rw [equal] at one
  have two := agree_declared right
  exact ⟨one.1.trans two.1.symm, fun i arity found xs count =>
    (one.2 i arity found xs count).trans (two.2 i arity found xs count).symm⟩

theorem DeclaredStatics.fits (inputs : DeclaredStatics signature) :
    inputs.values.fits signature = true := by
  simp [Statics.fits, DeclaredStatics.values, inputs.count]

/-- Every declared instance can be supplied by an ordinary call. -/
theorem DeclaredStatics.declared_values (inputs : DeclaredStatics signature) :
    inputs.values.declared signature inputs.fits = inputs := by
  obtain ⟨naturals, count, family⟩ := inputs
  unfold Statics.declared
  congr 1
  funext position xs length
  simp only [DeclaredStatics.values]
  erw [List.getElem_ofFn]
  exact TypeFamily.extend_eq _ (family position) xs length

theorem Statics.ground_declared (fits : statics.fits signature = true)
    {type : Ty} (closed : type.wellScoped signature.naturals
      (signature.families.map (·.arity)) 0 = true) :
    statics.ground type = (statics.declared signature fits).values.ground type :=
  Ty.eval_congr_families _ _ _ statics.naturals _ _ [] (agree_declared fits).2 _ closed

theorem Statics.groundAll_declared (fits : statics.fits signature = true)
    {types : List Ty} (closed : types.all (·.wellScoped signature.naturals
      (signature.families.map (·.arity)) 0) = true) :
    Ty.evalAll statics.naturals statics.families [] types =
      Ty.evalAll statics.naturals (statics.declared signature fits).values.families [] types :=
  Ty.evalAll_congr_families signature.naturals _ 0 statics.naturals _ _ []
    (agree_declared fits).2 _ (by rw [Ty.wellScopedAll_eq_all]; exact closed)

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

include I in
/-- The types of a function in scope of the interpretation's vocabulary are written over the
function's own static parameters: the vocabulary is a checked one, and the core passes the
same rule. -/
theorem Interpretation.functionInScope?_scoped {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration) :
    (declaration.result :: declaration.parameters).all
      (·.wellScoped declaration.statics.naturals
        (declaration.statics.families.map (·.arity)) 0) = true := by
  have scopedOf : ∀ functions : Vocabulary, declaration ∈ functions.functions →
      (∀ rule ∈ functions.formRules, rule.1 = true) →
      (declaration.result :: declaration.parameters).all
        (·.wellScoped declaration.statics.naturals
          (declaration.statics.families.map (·.arity)) 0) = true := by
    intro functions member rules
    have rule := rules (functions.functions.all fun declaration =>
        (declaration.result :: declaration.parameters).all
          (functions.forms declaration.statics.naturals declaration.statics.families 0),
        .scope "function")
      (by simp [Vocabulary.formRules])
    exact Vocabulary.wellScoped_of_formsAll (List.all_eq_true.mp rule declaration member)
  unfold Vocabulary.functionInScope? at found
  cases core : Core.vocabulary.function? key with
  | some first =>
    rw [core, Option.some_or, Option.some.injEq] at found
    subst found
    exact scopedOf Core.vocabulary (List.mem_of_find?_eq_some core)
      (holds_of_firstRefused _ (rfl : Core.vocabulary.wellFormed = .ok ()))
  | none =>
    rw [core, Option.none_or] at found
    exact scopedOf vocabulary (List.mem_of_find?_eq_some found)
      fun rule member => holds_of_firstRefused _ I.checked rule (List.mem_append_left _ member)

include I in
/-- Totality is checked for both sources of a function in scope. -/
theorem Interpretation.canReturn_of_functionInScope? {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration) :
    declaration.canReturn = true := by
  unfold Vocabulary.functionInScope? at found
  cases core : Core.vocabulary.function? key with
  | some first =>
    rw [core, Option.some_or, Option.some.injEq] at found
    subst found
    exact List.all_eq_true.mp (show Core.vocabulary.functions.all (·.canReturn) = true by
      decide +kernel) first (List.mem_of_find?_eq_some core)
  | none =>
    rw [core, Option.none_or] at found
    have all := holds_of_firstRefused _ I.checked
      (vocabulary.functions.all (·.canReturn), .type "function result")
      (by simp [Vocabulary.formRules])
    exact List.all_eq_true.mp all declaration (List.mem_of_find?_eq_some found)

/-! ## Calling a function -/

/-- No primitive can distinguish two extensions of the same declared families.
This includes every guarded outcome and every list of universal values. -/
theorem Interpretation.apply_congr {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration) {first second : Statics}
    (left : first.fits declaration.statics = true)
    (right : second.fits declaration.statics = true)
    (agree : Statics.Agree declaration.statics first second)
    (arguments : List (Val I.carrier)) :
    I.apply key first arguments = I.apply key second arguments := by
  obtain ⟨meaning, typed⟩ := I.typed?_of_functionInScope? found
  simp only [Interpretation.apply, typed, FunctionMeaning.call, dite_eq_left left,
    dite_eq_left right]
  rw [Statics.declared_eq left right agree]

/-- After successful decoding a call is exactly the typed computation. -/
theorem Interpretation.apply_of_decodeAll {key : Key} {declaration : FunctionDecl}
    {meaning : FunctionMeaning I.carrier declaration}
    (found : I.typed? key = some ⟨declaration, meaning⟩) (statics : Statics)
    (fits : statics.fits declaration.statics = true) (arguments : List (Val I.carrier))
    (typed : Arguments I.carrier (statics.declared declaration.statics fits).values
      declaration.parameters)
    (decoded : decodeAll I.carrier _ arguments = some typed) :
    I.apply key statics arguments =
      meaning.finish (statics.declared declaration.statics fits) typed := by
  simp only [Interpretation.apply, found, FunctionMeaning.call, dite_eq_left fits, decoded]
  rfl

/-- On arguments written from typed values, the reading goes away. -/
theorem Interpretation.apply_encodeAll (key : Key) (declaration : FunctionDecl)
    (meaning : FunctionMeaning I.carrier declaration)
    (found : I.typed? key = some ⟨declaration, meaning⟩) (statics : Statics)
    (fits : statics.fits declaration.statics = true)
    (arguments : Arguments I.carrier (statics.declared declaration.statics fits).values
      declaration.parameters) :
    I.apply key statics (encodeAll I.carrier _ arguments) =
      meaning.finish (statics.declared declaration.statics fits) arguments :=
  I.apply_of_decodeAll found statics fits _ _ (decodeAll_encodeAll _ _ arguments)

end

end Demonstrandum
