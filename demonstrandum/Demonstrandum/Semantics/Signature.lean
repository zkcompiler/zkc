module

public import Demonstrandum.Semantics.Spec.Signature
public import Demonstrandum.Semantics.Value
public import Demonstrandum.Semantics.Function

/-!
# Laws of the signature of code

What holds of the values, the functions and the exits of an interpretation, and is no part of
what a statement about code reads: a value of a type of data holds no handle; on arguments
written from typed values a function is its typed meaning; a kind of a checked vocabulary is
of data; and a process that stands at an exit is that exit.
-/

namespace Demonstrandum

open Quod.Datum

variable {vocabulary : Vocabulary}

public section

/-- No value of a list holds a handle exactly where none of them does. -/
theorem Val.anyHoldsHandle_eq_false {carrier : Carriers} :
    (values : List (Val carrier)) →
      (Val.anyHoldsHandle values = false ↔ ∀ value ∈ values, value.holdsHandle = false)
  | [] => by simp [Val.anyHoldsHandle]
  | _ :: rest => by simp [Val.anyHoldsHandle, Val.anyHoldsHandle_eq_false rest]

mutual

/-- A value of a type of data holds no handle. -/
theorem holdsHandle_encode (carrier : Carriers) :
    (type : GroundTy) → GroundTy.isData type = true → (value : El carrier type) →
      (encode carrier type value).holdsHandle = false
  | .bool, _, _ => by simp [encode, Val.holdsHandle]
  | .nat, _, _ => by simp [encode, Val.holdsHandle]
  | .bounded _, _, _ => by simp [encode, Val.holdsHandle]
  | .bytes, _, _ => by simp [encode, Val.holdsHandle]
  | .primitive _, _, _ => by simp [encode, Val.holdsHandle]
  | .sequence length item, data, value => by
    have each : ∀ position, GroundTy.isData (item position) = true := by
      rw [GroundTy.isData] at data
      exact everyPosition_eq_true.mp data
    rw [encode, Val.holdsHandle, Val.anyHoldsHandle_eq_false]
    intro found member
    obtain ⟨position, rfl⟩ := by simpa [Array.mem_ofFn] using member
    exact holdsHandle_encode carrier (item position) (each position) (value position)
  | .tuple items, data, value => by
    rw [encode, Val.holdsHandle]
    exact anyHoldsHandle_encodeAll carrier items (by rw [GroundTy.isData] at data; exact data) value
  | .variant cases, data, value => by
    rw [encode, Val.holdsHandle]
    exact holdsHandle_encodeAny carrier cases (by rw [GroundTy.isData] at data; exact data) value
  | .handle _ _ _, data, _ => absurd data (by simp [GroundTy.isData])
termination_by structural type => type

/-- The values of a tuple of types of data hold no handle. -/
theorem anyHoldsHandle_encodeAll (carrier : Carriers) :
    (types : List GroundTy) → GroundTy.isDataAll types = true → (values : ElAll carrier types) →
      Val.anyHoldsHandle (encodeAll carrier types values) = false
  | [], _, _ => by simp [encodeAll, Val.anyHoldsHandle]
  | type :: rest, data, (first, others) => by
    rw [GroundTy.isDataAll, Bool.and_eq_true] at data
    rw [encodeAll, Val.anyHoldsHandle, holdsHandle_encode carrier type data.1 first,
      anyHoldsHandle_encodeAll carrier rest data.2 others]
    rfl
termination_by structural types => types

/-- The payload of a value of a variant of types of data holds no handle. -/
theorem holdsHandle_encodeAny (carrier : Carriers) :
    (types : List GroundTy) → GroundTy.isDataAll types = true → (value : ElAny carrier types) →
      (encodeAny carrier types value).2.holdsHandle = false
  | [], _, value => nomatch value
  | type :: _, data, .inl value => by
    rw [GroundTy.isDataAll, Bool.and_eq_true] at data
    rw [encodeAny]
    exact holdsHandle_encode carrier type data.1 value
  | _ :: rest, data, .inr value => by
    rw [GroundTy.isDataAll, Bool.and_eq_true] at data
    rw [encodeAny]
    exact holdsHandle_encodeAny carrier rest data.2 value
termination_by structural types => types

end

/-- There is a meaning for each declaration over any inhabited assignment of carriers.
This witnesses existence only. A particular library must supply its own computations. -/
theorem functionMeanings_nonempty {carrier : Carriers}
    (inhabited : ∀ key, Nonempty (carrier key)) :
    (declarations : List FunctionDecl) → Nonempty (FunctionMeanings carrier declarations)
  | [] => ⟨()⟩
  | declaration :: rest => by
    obtain ⟨others⟩ := functionMeanings_nonempty inhabited rest
    let pick : FunctionMeaning carrier declaration := {
      run := fun inputs _ =>
        if has : (inputs.values.ground declaration.result).hasValue = true then
          some (Classical.choice (nonemptyAt inhabited _ has))
        else none
      defined := by
        intro inputs _ _ has
        rw [dite_eq_left has]
        rfl }
    exact ⟨pick, others⟩

/-- A checked vocabulary has an interpretation at any inhabited carriers and formats.
This says nothing about a specific model's laws or the security of its primitives. -/
theorem interpretation_exists (checked : vocabulary.check = .ok ()) (carrier : Carriers)
    (inhabited : ∀ key, Nonempty (carrier key)) (formats : Formats carrier) :
    ∃ I : Interpretation vocabulary, I.carrier = carrier ∧ HEq I.formats formats := by
  obtain ⟨functions⟩ := functionMeanings_nonempty inhabited vocabulary.functions
  exact ⟨⟨checked, carrier, inhabited, functions, fun _ => Classical.decEq _, formats,
    Ranks.none carrier, ReadersAligned.of_check checked⟩, rfl, HEq.rfl⟩

/-- A kind of oracle message of an interpretation's vocabulary is of data: the vocabulary is
a checked one. -/
theorem Interpretation.kind_isData (I : Interpretation vocabulary) {key : Key} {kind : KindDecl}
    (found : vocabulary.kind? key = some kind) : kind.isData = true :=
  Vocabulary.isData_of_check I.checked found

/-- At an exit a process ends, whatever follows. Nothing is to be said of what follows: no
value of the empty type reaches it. -/
@[simp] theorem exit_bind {I : Interpretation vocabulary} (which : Ending) {α β : Type}
    (rest : α → Process I β) : (exit which : Process I α) >>= rest = exit which := by
  simp only [exit, bind_assoc]
  exact congrArg _ (funext fun impossible => nomatch impossible)

/-- An exit mapped is the exit. -/
theorem map_exit {I : Interpretation vocabulary} {α β : Type} (change : α → β) (which : Ending) :
    change <$> (exit which : Process I α) = exit which := by
  rw [map_eq_bind_pure_comp, exit_bind]

/-- An exit gives no value. -/
theorem support_exit {I : Interpretation vocabulary} (which : Ending) {α : Type} :
    support (exit which : Process I α) = ∅ := by
  ext value
  simp only [exit, mem_support_bind_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨impossible, -, -⟩
  exact nomatch impossible

/-- A process that stands at an exit is that exit: what its node says would follow is of no
value of the empty type. -/
theorem eq_exit_of_exitAt {I : Interpretation vocabulary} {α : Type} {process : Process I α}
    {which : Ending} (stands : exitAt process = some which) : process = exit which := by
  induction process using OracleComp.inductionOn with
  | pure value => simp [exitAt] at stands
  | query_bind node rest _ =>
    cases node with
    | inl operation => simp [exitAt] at stands
    | inr found =>
      simp only [exitAt, OracleComp.construct_query_bind, Option.some.injEq] at stands
      subst stands
      exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))

end

end Demonstrandum
