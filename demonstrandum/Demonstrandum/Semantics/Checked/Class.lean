module

public import Demonstrandum.Semantics.Checked.Safe

/-!
# A class of types, written and at an instance

The check decides the class of a type on the written type: data holds no handle, and a coin
type is one, with each family parameter of the class that its place gives it. What it
decides holds of the ground type at every instance: at every naturals and indices, and at
every families that are of their classes.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-! ## Classes of ground types -/

mutual

/-- A coin type has the form of a coin type. -/
theorem isCoinForm_of_isCoin (coin : Key → Bool) :
    (type : GroundTy) → isCoin coin type = true → isCoinForm coin type = true
  | .bool, _ | .bounded _, _ => by simp only [isCoinForm]
  | .primitive _, drawn => by simpa only [isCoin, isCoinForm] using drawn
  | .sequence _ item, drawn => by
    rw [isCoin, everyPosition_eq_true] at drawn
    rw [isCoinForm, everyPosition_eq_true]
    exact fun position => isCoinForm_of_isCoin coin (item position) (drawn position)
  | .tuple items, drawn => by
    rw [isCoin] at drawn
    rw [isCoinForm]
    exact isCoinFormAll_of_isCoinAll coin items drawn
  | .nat, drawn | .bytes, drawn | .variant _, drawn | .handle _ _ _, drawn => by
    simp only [isCoin, Bool.false_eq_true] at drawn
termination_by structural type => type

/-- Coin types have the form of coin types. -/
theorem isCoinFormAll_of_isCoinAll (coin : Key → Bool) :
    (types : List GroundTy) → isCoinAll coin types = true → isCoinFormAll coin types = true
  | [], _ => by simp only [isCoinFormAll]
  | type :: rest, drawn => by
    rw [isCoinAll, Bool.and_eq_true] at drawn
    rw [isCoinFormAll, isCoinForm_of_isCoin coin type drawn.1,
      isCoinFormAll_of_isCoinAll coin rest drawn.2]
    rfl
termination_by structural types => types

end

mutual

/-- A type of the form of a coin type is data. -/
theorem isData_of_isCoinForm (coin : Key → Bool) :
    (type : GroundTy) → isCoinForm coin type = true → isData type = true
  | .bool, _ | .bounded _, _ | .primitive _, _ => by simp only [isData]
  | .sequence _ item, form => by
    rw [isCoinForm, everyPosition_eq_true] at form
    rw [isData, everyPosition_eq_true]
    exact fun position => isData_of_isCoinForm coin (item position) (form position)
  | .tuple items, form => by
    rw [isCoinForm] at form
    rw [isData]
    exact isDataAll_of_isCoinFormAll coin items form
  | .nat, form | .bytes, form | .variant _, form | .handle _ _ _, form => by
    simp only [isCoinForm, Bool.false_eq_true] at form
termination_by structural type => type

/-- Types of the form of coin types are data. -/
theorem isDataAll_of_isCoinFormAll (coin : Key → Bool) :
    (types : List GroundTy) → isCoinFormAll coin types = true → isDataAll types = true
  | [], _ => by simp only [isDataAll]
  | type :: rest, form => by
    rw [isCoinFormAll, Bool.and_eq_true] at form
    rw [isDataAll, isData_of_isCoinForm coin type form.1,
      isDataAll_of_isCoinFormAll coin rest form.2]
    rfl
termination_by structural types => types

end

mutual

/-- A type of the form of a coin type, by which primitive types are coin types, is one by any
wider choice of them. -/
theorem isCoinForm_mono {coin wider : Key → Bool}
    (within : ∀ key, coin key = true → wider key = true) :
    (type : GroundTy) → isCoinForm coin type = true → isCoinForm wider type = true
  | .bool, _ | .bounded _, _ => by simp only [isCoinForm]
  | .primitive key, form => by
    rw [isCoinForm] at form ⊢
    exact within key form
  | .sequence _ item, form => by
    rw [isCoinForm, everyPosition_eq_true] at form
    rw [isCoinForm, everyPosition_eq_true]
    exact fun position => isCoinForm_mono within (item position) (form position)
  | .tuple items, form => by
    rw [isCoinForm] at form ⊢
    exact isCoinFormAll_mono within items form
  | .nat, form | .bytes, form | .variant _, form | .handle _ _ _, form => by
    simp only [isCoinForm, Bool.false_eq_true] at form
termination_by structural type => type

/-- Types of the form of coin types, by which primitive types are coin types, are such by any
wider choice of them. -/
theorem isCoinFormAll_mono {coin wider : Key → Bool}
    (within : ∀ key, coin key = true → wider key = true) :
    (types : List GroundTy) → isCoinFormAll coin types = true →
      isCoinFormAll wider types = true
  | [], _ => by simp only [isCoinFormAll]
  | type :: rest, form => by
    rw [isCoinFormAll, Bool.and_eq_true] at form
    rw [isCoinFormAll, isCoinForm_mono within type form.1, isCoinFormAll_mono within rest form.2]
    rfl
termination_by structural types => types

end

/-- A primitive type that a vocabulary declares a coin type is one in a vocabulary that holds
it. -/
theorem coinType_of_holds {whole part : Vocabulary} (holds : whole.holds part = true)
    {key : Key} (coin : part.coinType key = true) : whole.coinType key = true := by
  unfold Vocabulary.coinType at coin ⊢
  cases found : part.type? key with
  | none => simp only [found, Bool.false_eq_true] at coin
  | some declaration =>
    rw [found] at coin
    rw [Vocabulary.type?_of_holds holds found]
    exact coin

/-! ## Written types at an instance -/

mutual

/-- A written type that is data, given which family parameters are, is data at every
instance whose families are data at every argument where the parameter is said to be. -/
theorem isData_eval (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (data : ∀ position, parameters position = true → ∀ arguments : List Nat,
      isData (families.getD position (fun _ => .tuple []) arguments) = true) :
    (type : Ty) → (indices : List Nat) → type.isData parameters = true →
      isData (type.eval naturals families indices) = true
  | .bool, _, _ | .nat, _, _ | .bytes, _, _ | .bounded _, _, _ | .primitive _, _, _ => by
    simp only [Ty.eval, isData]
  | .sequence item _, indices, written => by
    rw [Ty.isData] at written
    rw [Ty.eval, isData, everyPosition_eq_true]
    exact fun position =>
      isData_eval parameters naturals families data item (position.val :: _ :: indices) written
  | .tuple items, indices, written => by
    rw [Ty.isData] at written
    rw [Ty.eval, isData]
    exact isDataAll_evalAll parameters naturals families data items indices written
  | .variant cases, indices, written => by
    rw [Ty.isData] at written
    rw [Ty.eval, isData]
    exact isDataAll_evalAll parameters naturals families data cases indices written
  | .handle _ _ _, _, written => by
    simp only [Ty.isData, Bool.false_eq_true] at written
  | .parameter position _, _, written => by
    rw [Ty.isData] at written
    rw [Ty.eval]
    exact data position written _
termination_by structural type => type

/-- Written types that are data, given which family parameters are, are data at every
instance whose families are data at every argument where the parameter is said to be. -/
theorem isDataAll_evalAll (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (data : ∀ position, parameters position = true → ∀ arguments : List Nat,
      isData (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → Ty.isDataAll parameters types = true →
      isDataAll (Ty.evalAll naturals families indices types) = true
  | [], _, _ => by simp only [Ty.evalAll, isDataAll]
  | type :: rest, indices, written => by
    rw [Ty.isDataAll, Bool.and_eq_true] at written
    rw [Ty.evalAll, isDataAll, isData_eval parameters naturals families data type indices written.1,
      isDataAll_evalAll parameters naturals families data rest indices written.2]
    rfl
termination_by structural types => types

end

mutual

/-- A written type of the form of a coin type, given which family parameters are coin types,
has the form of a coin type at every instance whose families have it at every argument where
the parameter is said to. -/
theorem isCoinForm_eval (coin : Key → Bool) (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (form : ∀ position, parameters position = true → ∀ arguments : List Nat,
      isCoinForm coin (families.getD position (fun _ => .tuple []) arguments) = true) :
    (type : Ty) → (indices : List Nat) → type.coinForm coin parameters = true →
      isCoinForm coin (type.eval naturals families indices) = true
  | .bool, _, _ | .bounded _, _, _ => by simp only [Ty.eval, isCoinForm]
  | .primitive _, _, written => by
    rw [Ty.coinForm] at written
    rw [Ty.eval, isCoinForm]
    exact written
  | .sequence item _, indices, written => by
    rw [Ty.coinForm] at written
    rw [Ty.eval, isCoinForm, everyPosition_eq_true]
    exact fun position =>
      isCoinForm_eval coin parameters naturals families form item
        (position.val :: _ :: indices) written
  | .tuple items, indices, written => by
    rw [Ty.coinForm] at written
    rw [Ty.eval, isCoinForm]
    exact isCoinFormAll_evalAll coin parameters naturals families form items indices written
  | .parameter position _, _, written => by
    rw [Ty.coinForm] at written
    rw [Ty.eval]
    exact form position written _
  | .nat, _, written | .bytes, _, written | .variant _, _, written
  | .handle _ _ _, _, written => by
    simp only [Ty.coinForm, Bool.false_eq_true] at written
termination_by structural type => type

/-- Written types of the form of coin types, given which family parameters are coin types,
have the form of coin types at every instance whose families have it at every argument where
the parameter is said to. -/
theorem isCoinFormAll_evalAll (coin : Key → Bool) (parameters : Nat → Bool)
    (naturals : List Nat) (families : List (List Nat → GroundTy))
    (form : ∀ position, parameters position = true → ∀ arguments : List Nat,
      isCoinForm coin (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → Ty.coinFormAll coin parameters types = true →
      isCoinFormAll coin (Ty.evalAll naturals families indices types) = true
  | [], _, _ => by simp only [Ty.evalAll, isCoinFormAll]
  | type :: rest, indices, written => by
    rw [Ty.coinFormAll, Bool.and_eq_true] at written
    rw [Ty.evalAll, isCoinFormAll,
      isCoinForm_eval coin parameters naturals families form type indices written.1,
      isCoinFormAll_evalAll coin parameters naturals families form rest indices written.2]
    rfl
termination_by structural types => types

end

/-! ## The three facts of a class -/

/-- A written type of a class is of the class, in form, at every instance whose families are
of their classes in form. -/
theorem ofClassForm_eval (coin : Key → Bool) (classes : Nat → Option TypeClass)
    (bound : TypeClass) (type : Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat)
    (admitted : bound.admitsWritten coin classes type = true)
    (known : ∀ position found, classes position = some found → ∀ arguments : List Nat,
      ofClassForm coin found (families.getD position (fun _ => .tuple []) arguments) = true) :
    ofClassForm coin bound (type.eval naturals families indices) = true := by
  cases bound with
  | any => rfl
  | data =>
    rw [TypeClass.admitsWritten] at admitted
    refine isData_eval _ naturals families ?_ type indices admitted
    intro position said arguments
    cases found : classes position with
    | none => simp only [found, Option.map_none, Option.getD_none, Bool.false_eq_true] at said
    | some parameterClass =>
      have ofFound := known position parameterClass found arguments
      cases parameterClass with
      | any =>
        simp only [found, Option.map_some, Option.getD_some, TypeClass.isData,
          Bool.false_eq_true] at said
      | data => exact ofFound
      | coin => exact isData_of_isCoinForm coin _ ofFound
  | coin =>
    rw [TypeClass.admitsWritten] at admitted
    refine isCoinForm_eval coin _ naturals families ?_ type indices admitted
    intro position said arguments
    exact known position .coin (beq_iff_eq.mp said) arguments

/-- A type of a class in form by the coin types of a vocabulary is one by those of a
vocabulary that holds it. -/
theorem ofClassForm_of_holds {whole part : Vocabulary} (holds : whole.holds part = true)
    (bound : TypeClass) (type : GroundTy)
    (ofPart : ofClassForm part.coinType bound type = true) :
    ofClassForm whole.coinType bound type = true := by
  cases bound with
  | any => rfl
  | data => exact ofPart
  | coin => exact isCoinForm_mono (fun _ => coinType_of_holds holds) type ofPart

/-- A type of a class is of the class in form. -/
theorem ofClassForm_of_ofClass (coin : Key → Bool) (bound : TypeClass) (type : GroundTy)
    (ofClass : ofClass coin bound type = true) : ofClassForm coin bound type = true := by
  cases bound with
  | any => rfl
  | data => exact ofClass
  | coin => exact isCoinForm_of_isCoin coin type ofClass

end

end Demonstrandum
