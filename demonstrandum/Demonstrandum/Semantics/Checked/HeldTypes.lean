module

import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.HandleFunctions
public import Demonstrandum.Semantics.Checked.HandleValues
public import Quod.Datum.Check.Code

/-!
# Values that hold no handle of some kinds

The check of a body under a package that holds a kind reads off a type that no value of it holds a
handle of the kind (`Quod.Datum.Ty.mayHold`). Here that is a fact of the values: a value that reads
at such a type, where the type stands, holds no handle of the kinds (`known_of_type`). For an
operation it follows from its declaration alone, since its arguments and its reply are typed: an
operation that passes a package that holds kinds (`Quod.Datum.Vocabulary.passes`) has no handle of
the kinds in an argument (`Operation.arguments_apart`), and none in any reply
(`Operation.reply_apart`).

"No handle of the kinds" is a predicate of permitted names like any other (`Provenance.Known`): the
names permitted are those of every other kind (`outside`).
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- The names of the handles of every kind but some: of a value that holds permitted names only,
that it holds no handle of the kinds. -/
def outside (kinds : List Key) : OracleLabel → Nat → Prop := fun label _ => label.kind ∉ kinds

/-- A value that reads at a type of data holds no handle, so permitted names only. -/
theorem known_of_data {P : OracleLabel → Nat → Prop} {type : GroundTy} {value : Val I.carrier}
    (isData : type.isData = true) (reads : Reads I type value) : Known P value := by
  obtain ⟨typed, decoded⟩ := Option.isSome_iff_exists.mp reads
  rw [← reencode type value typed decoded]
  exact data P isData typed

section

variable (kinds : List Key) (data : Nat → Bool) (naturals : List Nat)
  (families : List (List Nat → GroundTy))

mutual

/-- **A value of a type that may hold no handle of some kinds holds none**: at a written type of
which `Ty.mayHold` is false, read at families that are data where it takes them to be. -/
theorem known_of_type (isData : ∀ position, data position = true →
      ∀ arguments : List Nat,
        GroundTy.isData (families.getD position (fun _ => .tuple []) arguments) = true) :
    (type : Ty) → (indices : List Nat) → (value : Val I.carrier) →
    type.mayHold data kinds = false → Reads I (type.eval naturals families indices) value →
      Known (outside kinds) value
  | .bool, _, _, _, reads | .nat, _, _, _, reads | .bytes, _, _, _, reads
  | .bounded _, _, _, _, reads | .primitive _, _, _, _, reads => by
    simp only [Ty.eval] at reads
    exact known_of_data (by simp only [GroundTy.isData]) reads
  | .sequence item length, indices, value, free, reads => by
    simp only [Ty.eval] at reads
    obtain ⟨items, rfl, size, each⟩ := (reads_sequence I).mp reads
    exact arrayKnown.mpr fun position below =>
      known_of_type isData item _ _ (by simpa only [Ty.mayHold] using free)
        (each ⟨position, size ▸ below⟩)
  | .tuple types, indices, value, free, reads => by
    simp only [Ty.eval] at reads
    obtain ⟨items, rfl, each⟩ := (reads_tuple I).mp reads
    exact knows_of_types isData types indices items (by simpa only [Ty.mayHold] using free) each
  | .variant types, indices, value, free, reads => by
    simp only [Ty.eval] at reads
    obtain ⟨position, payload, type, rfl, found, each⟩ := (reads_variant I).mp reads
    exact known_of_case isData types indices position payload type
      (by simpa only [Ty.mayHold] using free) found each
  | .handle kind sizes types, indices, value, free, reads => by
    simp only [Ty.eval] at reads
    obtain ⟨name, rfl⟩ := (reads_handle I).mp reads
    simp only [Ty.mayHold, Bool.or_eq_false_iff] at free
    show kind ∉ kinds
    simpa using free.1
  | .parameter position arguments, indices, value, free, reads => by
    simp only [Ty.mayHold, Bool.not_eq_eq_eq_not, Bool.not_false] at free
    simp only [Ty.eval] at reads
    exact known_of_data (isData position free _) reads
termination_by structural type => type

/-- `known_of_type`, of values at types one by one. -/
theorem knows_of_types (isData : ∀ position, data position = true →
      ∀ arguments : List Nat,
        GroundTy.isData (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → (values : List (Val I.carrier)) →
    Ty.mayHoldAny data kinds types = false →
    ReadsAll I (Ty.evalAll naturals families indices types) values →
      Knows (outside kinds) values
  | [], _, [], _, _ => trivial
  | [], _, _ :: _, _, reads => by simp [Ty.evalAll, ReadsAll, decodeAll] at reads
  | _ :: _, _, [], _, reads => by simp [Ty.evalAll, ReadsAll, decodeAll] at reads
  | type :: rest, indices, value :: values, free, reads => by
    simp only [Ty.mayHoldAny, Bool.or_eq_false_iff] at free
    simp only [Ty.evalAll] at reads
    obtain ⟨first, others⟩ := (readsAll_cons I).mp reads
    exact ⟨known_of_type isData type indices value free.1 first,
      knows_of_types isData rest indices values free.2 others⟩
termination_by structural types => types

/-- `known_of_type`, of a payload at a case of some types. -/
theorem known_of_case (isData : ∀ position, data position = true →
      ∀ arguments : List Nat,
        GroundTy.isData (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → (position : Nat) →
    (payload : Val I.carrier) → (type : GroundTy) → Ty.mayHoldAny data kinds types = false →
    (Ty.evalAll naturals families indices types)[position]? = some type →
    Reads I type payload → Known (outside kinds) payload
  | [], _, _, _, _, _, found, _ => by simp [Ty.evalAll] at found
  | type :: _, indices, 0, payload, _, free, found, reads => by
    simp only [Ty.mayHoldAny, Bool.or_eq_false_iff] at free
    simp only [Ty.evalAll, List.getElem?_cons_zero, Option.some.injEq] at found
    exact known_of_type isData type indices payload free.1 (found ▸ reads)
  | _ :: rest, indices, position + 1, payload, type, free, found, reads => by
    simp only [Ty.mayHoldAny, Bool.or_eq_false_iff] at free
    simp only [Ty.evalAll, List.getElem?_cons_succ] at found
    exact known_of_case isData rest indices position payload type free.2 found reads
termination_by structural types => types

end

end

/-! ## The arguments and the replies of an operation -/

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

/-- **An operation that passes a package that holds some kinds is given no handle of them**: it is
an operation of another kind, or its declaration takes none. -/
theorem Operation.arguments_apart {part : Vocabulary} {kinds : List Key} (operation : Operation I)
    (holds : vocabulary.holds part = true)
    (passes : part.passes kinds operation.declaration.key = true) :
    Knows (outside kinds) (encodeAll I.carrier _ operation.arguments) := by
  simp only [Vocabulary.passes, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at passes
  obtain ⟨other, takes⟩ := passes
  have typed := readsAll_encodeAll I _ operation.arguments
  cases key : operation.declaration.key with
  | declared name =>
    simp only [Vocabulary.takesNone, key] at takes
    split at takes
    · cases takes
    · rename_i declaration found
      have here := Vocabulary.operationInScope?_of_holds holds found
      have admitted := operation.admitted
      simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
      rw [← key, admitted.1.1.1] at here
      cases Option.some.inj here
      exact knows_of_types kinds _ _ _ (Operation.dataTypes operation) _ []
        _ (by simpa using takes) typed
  | ofKind kind action =>
    have apart : kind ∉ kinds := by simpa [key, OperationKey.kind?] using other
    by_cases query : action = .query
    · subst query
      obtain ⟨-, name, index, encoded⟩ := operation.query_shape key
      rw [encoded]
      exact ⟨apart, Operation.index_known _ operation key index, trivial⟩
    · exact Operation.maker_known _ operation key query

/-- The reply of a declared operation is data. -/
private theorem data_of_declared (operation : Operation I) {name : Key}
    (key : operation.declaration.key = .declared name) :
    GroundTy.isData operation.reply = true := by
  refine Operation.data_ground operation ?_
  have admitted := operation.admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
  let onlyData := fun declaration : OperationDecl => declaration.reply.isData fun position =>
    (declaration.statics.types[position]?.map (·.isData)).getD false
  have found := admitted.1.1.1
  rw [key, Vocabulary.operationInScope?] at found
  cases core : Core.vocabulary.operation? (.declared name) with
  | some first =>
    rw [core, Option.some_or] at found
    cases found
    rw [Vocabulary.operation?] at core
    exact List.all_eq_true.mp (show Core.vocabulary.operations.all onlyData = true from rfl) _
      (List.mem_of_find?_eq_some core)
  | none =>
    rw [core, Option.none_or, Vocabulary.operation?] at found
    have rule := holds_of_firstRefused _ I.checked (vocabulary.operations.all onlyData,
      .type "operation") (by simp [Vocabulary.formRules]; exact Or.inl rfl)
    exact List.all_eq_true.mp rule _ (List.mem_of_find?_eq_some found)

/-- **A reply of an operation that is of none of some kinds holds no handle of them**: it is data,
or a handle of the operation's own kind. -/
theorem Operation.reply_apart {kinds : List Key} (operation : Operation I)
    (other : operation.declaration.key.kind?.any kinds.contains = false)
    (reply : El I.carrier operation.reply) :
    Known (outside kinds) (encode I.carrier operation.reply reply) := by
  cases key : operation.declaration.key with
  | declared name => exact data _ (data_of_declared operation key) reply
  | ofKind kind action =>
    have apart : kind ∉ kinds := by simpa [key, OperationKey.kind?] using other
    have handles : operation.reply = .handle kind operation.naturals operation.types →
        Known (outside kinds) (encode I.carrier operation.reply reply) := by
      intro same
      have reads := reads_encode I operation.reply reply
      generalize encode I.carrier operation.reply reply = value at reads ⊢
      rw [same] at reads
      obtain ⟨name, rfl⟩ := (reads_handle I).mp reads
      exact apart
    cases action with
    | send => exact handles (operation.send_shape key).1
    | receive => exact handles (operation.receive_shape key)
    | query =>
      obtain ⟨declared, found, same⟩ := operation.declared_kind key
      have isData := I.kind_isData found
      simp only [KindDecl.isData, Bool.and_eq_true] at isData
      refine data _ (Operation.data_ground operation ?_) reply
      rw [same]
      exact isData.2

end

end Demonstrandum.Provenance
