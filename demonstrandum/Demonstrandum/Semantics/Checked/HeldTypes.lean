module

import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Checked.HandleFunctions
public import Demonstrandum.Semantics.Checked.HandleValues

/-!
# What an operation has that is data

The declaration of an operation says which of its types are data, and the operation is admitted at
types of its classes, so what the declaration says of a type holds of the operation's own type
(`Operation.dataTypes`, `Operation.data_ground`). The payload, the index and the answer of a kind
are data. So what a query of a kind asks at holds no handle (`Operation.index_known`), and neither
does an argument of an operation that makes a handle of a kind (`Operation.maker_known`).
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- The type parameters of an operation that its declaration says are data are data. -/
theorem Operation.dataTypes (operation : Operation I) (position : Nat)
    (isData : (operation.declaration.statics.types[position]?.map (·.isData)).getD false = true)
    (arguments : List Nat) :
    GroundTy.isData (operation.statics.families.getD position (fun _ => .tuple []) arguments) =
      true := by
  have admitted := operation.admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
  have counted := length_of_admitsTypes _ _ admitted.1.2
  cases found : operation.declaration.statics.types[position]? with
  | none => simp [found] at isData
  | some bound =>
    simp only [found, Option.map_some, Option.getD_some] at isData
    have below : position < operation.types.length := by
      rw [counted]; exact (List.getElem?_eq_some_iff.mp found).1
    simp only [Operation.statics, Statics.ofTypes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem below, Option.map_some, Option.getD_some]
    exact boundData isData
      (ofClass_of_admitsTypes _ _ admitted.1.2 position bound _ found
        (List.getElem?_eq_getElem below))

/-- A type of an operation's declaration that is data at the declaration's classes is data at the
operation. -/
theorem Operation.data_ground (operation : Operation I) {type : Ty}
    (isData : type.isData (fun position =>
      (operation.declaration.statics.types[position]?.map (·.isData)).getD false) = true) :
    GroundTy.isData (operation.statics.ground type) = true :=
  isData_eval _ _ _ (Operation.dataTypes operation) type [] isData

/-- What a query of a kind asks at holds no handle: the index of a kind is data. -/
theorem Operation.index_known (P : OracleLabel → Nat → Prop) (operation : Operation I) {kind : Key}
    (key : operation.declaration.key = .ofKind kind .query)
    (index : PositionOf I (operation.label kind)) :
    Known P (encode I.carrier _ index) := by
  obtain ⟨declared, found, same⟩ := operation.declared_kind key
  have isData := I.kind_isData found
  simp only [KindDecl.isData, Bool.and_eq_true] at isData
  refine data P ?_ index
  have ground := Operation.data_ground operation (type := declared.index)
    (by rw [same]; exact isData.1.2)
  rw [OracleLabel.index, show (operation.label kind).kind = kind from rfl, found]
  exact ground

/-- The arguments of an operation that makes a handle of a kind hold none: the payload of a kind is
data. -/
theorem Operation.maker_known (P : OracleLabel → Nat → Prop) (operation : Operation I) {kind : Key}
    {action : KindOperation} (key : operation.declaration.key = .ofKind kind action)
    (maker : action ≠ .query) : Knows P (encodeAll I.carrier _ operation.arguments) := by
  obtain ⟨declared, found, same⟩ := operation.declared_kind key
  have isData := I.kind_isData found
  simp only [KindDecl.isData, Bool.and_eq_true] at isData
  cases action with
  | query => exact absurd rfl maker
  | send =>
    obtain ⟨-, payload, encoded⟩ := operation.send_shape key
    rw [encoded]
    refine ⟨data P ?_ payload, trivial⟩
    have ground := Operation.data_ground operation (type := declared.payload)
      (by rw [same]; exact isData.1.1)
    rw [OracleLabel.payload, show (operation.label kind).kind = kind from rfl, found]
    exact ground
  | receive =>
    have count := (readsAll_encodeAll I _ operation.arguments).length_eq I
    have none : operation.declaration.parameters = [] := by rw [same]; rfl
    replace count := count.trans (congrArg (fun types : List Ty => (Ty.evalAll
      operation.statics.naturals operation.statics.families [] types).length) none)
    rw [List.eq_nil_of_length_eq_zero count]
    trivial

end

end Demonstrandum.Provenance
