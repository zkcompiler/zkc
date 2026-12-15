module

import Demonstrandum.Semantics.Checked.Function
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Checked.Strict
public import Demonstrandum.Semantics.Checked.Safe
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Types.Size

/-!
# A checked expression

An expression that the check passes at a type has a value that reads at the type, or the run
ends there with no fault. The check of each form is the interpreter's reading of that form:
a function is the typed meaning of the declaration in scope, at the values of its static
arguments, which are sizes in scope, and its instantiated types evaluate to the declaration's
types there; a natural in scope has a strict value or stops the run; a part and a case read
what is in scope at the types in scope; and the item of a written sequence at a position reads
at the sequence's item type at that position and the number of items after it.

A function that only a statement may call is a declaration of the interpretation's
vocabulary as every other one is, with a meaning there: the interpreter does not read that a
function is for statements only. So the law holds whether or not the place is a statement's.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## The law of a checked expression -/

/-- A result of the interpreter that ends with no fault, and gives a value that `good` holds
of. -/
private def EndsWell {α : Type} (good : α → Prop) : Except Ending α → Prop
  | .ok value => good value
  | .error which => which ≠ .fault

/-- A checked expression, at values that read at the types in scope and at naturals as many
as the place's, in an interpretation whose vocabulary holds the place's, ends well. -/
private theorem evalExpression_endsWell (place : Place) (environment : Environment I)
    (naturals : List Nat) {bindings : List (List OperationKey)}
    (fits : Fits I place bindings environment naturals) (indices : List Nat) (context : List Ty)
    (values : List (Val I.carrier)) (type : Ty)
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    (expression : Expression) →
    place.checkExpression indices.length context type expression = .ok () →
    EndsWell (Reads I (type.eval naturals environment.families indices))
      (evalExpression I environment naturals indices values expression)
  | .function key statics arguments, checked => by
    cases declared : place.vocabulary.functionInScope? key with
    | none => simp [Place.checkExpression, declared] at checked
    | some declaration =>
      simp only [Place.checkExpression, declared] at checked
      have rules := holds_of_firstRefused _ checked
      have naturalsCount : statics.naturals.length = declaration.statics.naturals := by
        simpa using rules (statics.naturals.length == declaration.statics.naturals,
          .scope "static naturals") (by simp [Place.staticRules])
      have naturalsScoped :
          statics.naturals.all (·.wellScoped naturals.length indices.length) = true := by
        rw [fits.naturals]
        exact Place.wellScoped_of_sizesAll (rules (statics.naturals.all
          (place.sizes indices.length), .scope "static natural") (by simp [Place.staticRules]))
      have familiesCount :
          statics.families.length = declaration.statics.families.length := by
        simpa using rules (statics.families.length == declaration.statics.families.length,
          .scope "static families") (by simp [Place.staticRules])
      have familiesChecked := rules
        ((declaration.statics.families.zip statics.families).all (fun entry =>
          place.scopes (indices.length + entry.1.arity) entry.2 &&
            entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2),
          .type "static family") (by simp [Place.staticRules])
      have argumentsTyped : typesAt context arguments = some (declaration.parameters.map
          (Ty.instantiate statics.naturals statics.families)) := by
        simpa using rules (typesAt context arguments == some (declaration.parameters.map
          (Ty.instantiate statics.naturals statics.families)), .type "arguments") (by simp)
      have resultTyped :
          type = Ty.instantiate statics.naturals statics.families declaration.result := by
        simpa using rules (type == Ty.instantiate statics.naturals statics.families
          declaration.result, .type "result") (by simp)
      have inScopeHere := Vocabulary.functionInScope?_of_holds fits.holds declared
      obtain ⟨meaning, typedMeaning⟩ := I.typed?_of_functionInScope? inScopeHere
      have closed := I.functionInScope?_scoped inScopeHere
      rw [List.all_cons, Bool.and_eq_true] at closed
      have arities : statics.families.length =
          (declaration.statics.families.map (·.arity)).length := by
        simp [familiesCount]
      have sizesAre :=
        mapM_sized_of_wellScoped naturals indices statics.naturals naturalsScoped
      obtain ⟨found, located, foundReads⟩ := typed.valuesAt I arguments _ argumentsTyped
      simp only [evalExpression, sizesAre, bind, Except.bind, located, inScope]
      have groundArguments :
          groundAll naturals environment.families indices
              (declaration.parameters.map (Ty.instantiate statics.naturals statics.families)) =
            Ty.evalAll (statics.naturals.map (·.eval naturals indices))
              (statics.families.map (Ty.family naturals environment.families indices)) []
              declaration.parameters := by
        simp only [groundAll]
        rw [← Ty.evalAll_eq_map, evalAll_instantiate _ _ _ _
          (by rw [Ty.wellScopedAll_eq_all, naturalsCount]; exact closed.2) arities]
      let actual : Statics := ⟨statics.naturals.map (·.eval naturals indices),
        statics.families.map (Ty.family naturals environment.families indices)⟩
      have shape : actual.fits declaration.statics = true := by
        simp [actual, Statics.fits, naturalsCount, familiesCount]
      rw [groundArguments.trans (Statics.groundAll_declared shape closed.2)] at foundReads
      obtain ⟨typedArguments, decoded⟩ := Option.isSome_iff_exists.mp foundReads
      rw [I.apply_of_decodeAll typedMeaning actual shape found typedArguments decoded]
      unfold FunctionMeaning.finish
      cases outcome : meaning.run (actual.declared declaration.statics shape) typedArguments with
      | none =>
        cases guarded : declaration.guarded with
        | true => simp [inDomain, Except.map, EndsWell]
        | false =>
          have returns := meaning.returns_of_canReturn (I.canReturn_of_functionInScope? inScopeHere)
            guarded (Statics.declared_hasValues shape (fun i xs _ =>
              hasValue_of_staticFamilies fits indices _ _ familiesCount familiesChecked
                i.val (by simp) xs)) typedArguments
          simp [outcome] at returns
      | some result =>
        have resultType : type.eval naturals environment.families indices =
            (actual.declared declaration.statics shape).values.ground declaration.result := by
          rw [← Statics.ground_declared shape closed.1, resultTyped, eval_instantiate _ _ _ _
            (by rw [naturalsCount]; exact closed.1) arities]
        rw [resultType]
        exact reads_encode I _ result
  | .natural value, checked => by
    simp only [Place.checkExpression] at checked
    have rules := holds_of_firstRefused _ checked
    have within : value.wellScoped naturals.length indices.length = true := by
      rw [fits.naturals]
      exact rules (value.wellScoped place.naturals indices.length, .scope "natural") (by simp)
    have isNatural : type = .nat := by
      simpa using rules (type == .nat, .type "natural") (by simp)
    obtain ⟨stops, gives⟩ := strict_of_wellScoped naturals indices value within
    simp only [evalExpression]
    cases strictIs : strict naturals indices value with
    | error which =>
      simp only [Functor.map, Except.map, EndsWell]
      rw [stops which strictIs]
      nofun
    | ok size =>
      simp only [Functor.map, Except.map, EndsWell]
      rw [isNatural]
      exact reads_encode I .nat size
  | .boolean value, checked => by
    simp only [Place.checkExpression] at checked
    have isBoolean : type = .bool := by
      simpa using holds_of_firstRefused _ checked (type == .bool, .type "boolean") (by simp)
    simp only [evalExpression, EndsWell]
    rw [isBoolean]
    exact reads_encode I .bool value
  | .bytes value, checked => by
    simp only [Place.checkExpression] at checked
    have isBytes : type = .bytes := by
      simpa using holds_of_firstRefused _ checked (type == .bytes, .type "bytes") (by simp)
    simp only [evalExpression, EndsWell]
    rw [isBytes]
    exact reads_encode I .bytes value
  | .tuple items, checked => by
    simp only [Place.checkExpression] at checked
    have shaped := holds_of_firstRefused _ checked
      ((typesAt context items).map Ty.tuple == some type, .type "tuple") (by simp)
    cases typesIs : typesAt context items with
    | none => simp [typesIs] at shaped
    | some types =>
      have isTuple : type = .tuple types := by
        simp only [typesIs, Option.map_some, beq_iff_eq, Option.some.injEq] at shaped
        exact shaped.symm
      obtain ⟨found, located, foundReads⟩ := typed.valuesAt I items types typesIs
      simp only [evalExpression, located, inScope, Functor.map, Except.map, EndsWell]
      rw [isTuple]
      have evaluated : ReadsAll I (Ty.evalAll naturals environment.families indices types) found :=
        by rw [Ty.evalAll_eq_map]; exact foundReads
      exact (reads_tuple I).mpr ⟨_, rfl, evaluated⟩
  | .project tuple position, checked => by
    simp only [Place.checkExpression] at checked
    split at checked
    · rename_i types tupleType
      have partType : types[position]? = some type := by
        simpa using holds_of_firstRefused _ checked
          (types[position]? == some type, .type "part") (by simp)
      obtain ⟨value, located, valueReads⟩ := typed.at I tuple
        (.tuple (Ty.evalAll naturals environment.families indices types))
        (by simp [groundAll, tupleType, Ty.eval])
      obtain ⟨items, rfl, itemsRead⟩ := (reads_tuple I).mp valueReads
      obtain ⟨item, itemAt, itemReads⟩ := itemsRead.at I position
        (type.eval naturals environment.families indices)
        (by rw [Ty.evalAll_eq_map, List.getElem?_map, partType]; rfl)
      simp only [evalExpression, located, itemAt, inScope, EndsWell]
      exact itemReads
    · nomatch checked
  | .inject position payload, checked => by
    simp only [Place.checkExpression] at checked
    split at checked
    · rename_i cases
      have caseRule := holds_of_firstRefused _ checked
        (context[payload]?.isSome && cases[position]? == context[payload]?, .type "case")
        (by simp)
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at caseRule
      obtain ⟨⟨payloadType, payloadIs⟩, caseIs⟩ := caseRule
      rw [payloadIs] at caseIs
      obtain ⟨value, located, valueReads⟩ := typed.at I payload
        (payloadType.eval naturals environment.families indices) (by simp [groundAll, payloadIs])
      simp only [evalExpression, located, inScope, Functor.map, Except.map, EndsWell]
      exact (reads_variant I (cases := Ty.evalAll naturals environment.families indices cases)).mpr
        ⟨_, _, _, rfl, by rw [Ty.evalAll_eq_map, List.getElem?_map, caseIs]; rfl, valueReads⟩
    · nomatch checked
  | .sequence items, checked => by
    simp only [Place.checkExpression] at checked
    split at checked
    · rename_i item length
      have rules := holds_of_firstRefused _ checked
      have lengthIs : length = .literal items.length := by
        simpa using rules (length == .literal items.length, .type "length") (by simp)
      have itemsTyped : typesAt context items = some ((List.range items.length).map
          fun position =>
            item.atRound (.literal position) (.literal (items.length - position - 1))) := by
        simpa using rules (typesAt context items == some ((List.range items.length).map
          fun position =>
            item.atRound (.literal position) (.literal (items.length - position - 1))),
          .type "items") (by simp)
      obtain ⟨found, located, foundReads⟩ := typed.valuesAt I items _ itemsTyped
      have foundCount : found.length = items.length := by
        simpa using foundReads.length_eq I
      simp only [evalExpression, located, inScope, Functor.map, Except.map, EndsWell]
      subst lengthIs
      simp only [Ty.eval]
      rw [Size.eval_literal]
      refine (reads_sequence I).mpr
        ⟨found.toArray, rfl, by simpa using foundCount, fun position => ?_⟩
      obtain ⟨value, valueAt, valueReads⟩ := foundReads.at I position.val
        (item.eval naturals environment.families
          (position.val :: (items.length - position.val - 1) :: indices))
        (by simp [groundAll, Ty.eval_atRound, Size.eval_literal, position.isLt])
      obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp valueAt
      simp only [List.getElem_toArray]
      rw [same]
      exact valueReads
    · nomatch checked
  | .handleName handle, checked => by
    simp only [Place.checkExpression] at checked
    split at checked
    · nomatch checked
    · rename_i provided kind sizes types _ handleType
      have isNatural : type = .nat := by
        simpa using holds_of_firstRefused _ checked (type == .nat, .type "name") (by simp)
      obtain ⟨value, located, valueReads⟩ := typed.at I handle
        ((Ty.handle kind sizes types).eval naturals environment.families indices)
        (by simp [groundAll, handleType])
      obtain ⟨name, rfl⟩ := (reads_handle I).mp valueReads
      simp only [evalExpression, located, EndsWell]
      rw [isNatural]
      exact reads_encode I .nat name
    · nomatch checked
  | .namedHandle kind statics name, checked => by
    simp only [Place.checkExpression] at checked
    have rules := holds_of_firstRefused _ checked
    have formed := Vocabulary.wellScoped_of_forms (rules (place.scopes indices.length
      (.handle kind statics.naturals statics.families), .scope "handle") (by simp))
    have naturalsScoped :
        statics.naturals.all (·.wellScoped naturals.length indices.length) = true := by
      rw [fits.naturals]
      simp only [Ty.wellScoped, Bool.and_eq_true] at formed
      exact formed.1
    have isHandle : type = .handle kind statics.naturals statics.families := by
      simpa using rules (type == .handle kind statics.naturals statics.families,
        .type "handle") (by simp)
    have named : context[name]? = some .nat := by
      simpa using rules (context[name]? == some .nat, .type "named") (by simp)
    obtain ⟨value, located, valueReads⟩ := typed.at I name .nat
      (by simp [groundAll, named, Ty.eval])
    obtain ⟨number, rfl⟩ := (reads_nat I).mp valueReads
    simp only [evalExpression, mapM_sized_of_wellScoped naturals indices statics.naturals
      naturalsScoped, bind, Except.bind, located, EndsWell]
    rw [isHandle]
    exact (reads_handle I).mpr ⟨number, by simp only [Ty.evalAll_eq_map]⟩

/-- A checked expression, at values that read at the types in scope: no fault, and a value
that reads at the type that the expression is bound at. -/
theorem checkExpression_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier)) (type : Ty)
    (expression : Expression)
    (checked : place.checkExpression indices.length context type expression = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    (∀ which, evalExpression I environment naturals indices values expression = .error which →
      which ≠ .fault) ∧
    ∀ value, evalExpression I environment naturals indices values expression = .ok value →
      Reads I (type.eval naturals environment.families indices) value :=
  have ends := evalExpression_endsWell I place environment naturals fits
    indices context values type typed expression checked
  ⟨fun which gives => by rw [gives] at ends; exact ends,
    fun value gives => by rw [gives] at ends; exact ends⟩

end

end Demonstrandum
