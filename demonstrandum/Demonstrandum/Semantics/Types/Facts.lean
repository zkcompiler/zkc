module

public import Demonstrandum.Semantics.Checked.Safe
public import Demonstrandum.Semantics.Types.Size

/-!
# A class of types, written and at an instance

The check decides the class of a type on the written type: it has a value, data holds no
handle, and a coin type is one with bounds that are positive by their form, with each family
parameter of the class that its place gives it. What it decides holds of the ground type at
every instance: at every naturals and indices, and at every families that are of their
classes. So no fact of a node waits for a run, and none is found by going through the
positions of a sequence: a table of any length is of its class by the law.

The existence of a value can also follow from supplied values. Those hypotheses
concern types evaluated at the same indices. They are kept outside fresh binders.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-! ## Classes of ground types -/

mutual

/-- A coin type is data. -/
theorem isData_of_isCoin (coin : Key → Bool) :
    (type : GroundTy) → GroundTy.isCoin coin type = true → GroundTy.isData type = true
  | .bool, _ | .bounded _, _ | .primitive _, _ => by simp only [GroundTy.isData]
  | .sequence _ item, drawn => by
    rw [GroundTy.isCoin, everyPosition_eq_true] at drawn
    rw [GroundTy.isData, everyPosition_eq_true]
    exact fun position => isData_of_isCoin coin (item position) (drawn position)
  | .tuple items, drawn => by
    rw [GroundTy.isCoin] at drawn
    rw [GroundTy.isData]
    exact isDataAll_of_isCoinAll coin items drawn
  | .nat, drawn | .bytes, drawn | .variant _, drawn | .handle _ _ _, drawn => by
    simp only [GroundTy.isCoin, Bool.false_eq_true] at drawn
termination_by structural type => type

/-- Coin types are data. -/
theorem isDataAll_of_isCoinAll (coin : Key → Bool) :
    (types : List GroundTy) → GroundTy.isCoinAll coin types = true → GroundTy.isDataAll types = true
  | [], _ => by simp only [GroundTy.isDataAll]
  | type :: rest, drawn => by
    rw [GroundTy.isCoinAll, Bool.and_eq_true] at drawn
    rw [GroundTy.isDataAll, isData_of_isCoin coin type drawn.1,
      isDataAll_of_isCoinAll coin rest drawn.2]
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

mutual

/-- A coin type, by some primitive coin types, is one by any wider choice of them. -/
theorem isCoin_mono {coin wider : Key → Bool}
    (within : ∀ key, coin key = true → wider key = true) :
    (type : GroundTy) → GroundTy.isCoin coin type = true → GroundTy.isCoin wider type = true
  | .bool, _ => by simp only [GroundTy.isCoin]
  | .bounded _, drawn => by simpa only [GroundTy.isCoin] using drawn
  | .primitive key, drawn => by
    simp only [GroundTy.isCoin] at drawn ⊢
    exact within key drawn
  | .sequence length item, drawn => by
    rw [GroundTy.isCoin, everyPosition_eq_true] at drawn ⊢
    exact fun position => isCoin_mono within (item position) (drawn position)
  | .tuple items, drawn => by
    simp only [GroundTy.isCoin] at drawn ⊢
    exact isCoinAll_mono within items drawn
  | .nat, drawn | .bytes, drawn | .variant _, drawn | .handle _ _ _, drawn => by
    simp only [GroundTy.isCoin, Bool.false_eq_true] at drawn
termination_by structural type => type

theorem isCoinAll_mono {coin wider : Key → Bool}
    (within : ∀ key, coin key = true → wider key = true) :
    (types : List GroundTy) → GroundTy.isCoinAll coin types = true →
      GroundTy.isCoinAll wider types = true
  | [], _ => by simp only [GroundTy.isCoinAll]
  | type :: rest, drawn => by
    simp only [GroundTy.isCoinAll, Bool.and_eq_true] at drawn ⊢
    exact ⟨isCoin_mono within type drawn.1, isCoinAll_mono within rest drawn.2⟩
termination_by structural types => types

end

theorem admitsTypes_mono {coin wider : Key → Bool}
    (within : ∀ key, coin key = true → wider key = true) :
    (bounds : List TypeClass) → (types : List GroundTy) → admitsTypes coin bounds types = true →
      admitsTypes wider bounds types = true
  | [], [], _ => rfl
  | [], _ :: _, admitted | _ :: _, [], admitted => by simp [admitsTypes] at admitted
  | bound :: bounds, type :: types, admitted => by
    simp only [admitsTypes, Bool.and_eq_true] at admitted ⊢
    refine ⟨?_, admitsTypes_mono within bounds types admitted.2⟩
    have here := admitted.1
    simp only [ofClass, Bool.and_eq_true] at here ⊢
    refine ⟨here.1, ?_⟩
    cases bound with
    | any | data => exact here.2
    | coin => exact isCoin_mono within type here.2

/-- What a smaller vocabulary admits a larger one does. -/
theorem admits_of_holds {v small : Vocabulary} (held : v.holds small = true)
    {declaration : OperationDecl} {naturals : List Nat} {types : List GroundTy}
    (admitted : admits small declaration naturals types = true) :
    admits v declaration naturals types = true := by
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted ⊢
  exact ⟨⟨⟨Vocabulary.operationInScope?_of_holds held admitted.1.1.1, admitted.1.1.2⟩,
    admitsTypes_mono (fun _ => coinType_of_holds held) _ _ admitted.1.2⟩, admitted.2⟩

/-! ## Written types at an instance -/

mutual

/-- A written type that is data, given which family parameters are, is data at every
instance whose families are data at every argument where the parameter is said to be. -/
theorem isData_eval (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (data : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.isData (families.getD position (fun _ => .tuple []) arguments) = true) :
    (type : Ty) → (indices : List Nat) → type.isData parameters = true →
      GroundTy.isData (type.eval naturals families indices) = true
  | .bool, _, _ | .nat, _, _ | .bytes, _, _ | .bounded _, _, _ | .primitive _, _, _ => by
    simp only [Ty.eval, GroundTy.isData]
  | .sequence item _, indices, written => by
    rw [Ty.isData] at written
    rw [Ty.eval, GroundTy.isData, everyPosition_eq_true]
    exact fun position =>
      isData_eval parameters naturals families data item (position.val :: _ :: indices) written
  | .tuple items, indices, written => by
    rw [Ty.isData] at written
    rw [Ty.eval, GroundTy.isData]
    exact isDataAll_evalAll parameters naturals families data items indices written
  | .variant cases, indices, written => by
    rw [Ty.isData] at written
    rw [Ty.eval, GroundTy.isData]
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
      GroundTy.isData (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → Ty.isDataAll parameters types = true →
      GroundTy.isDataAll (Ty.evalAll naturals families indices types) = true
  | [], _, _ => by simp only [Ty.evalAll, GroundTy.isDataAll]
  | type :: rest, indices, written => by
    rw [Ty.isDataAll, Bool.and_eq_true] at written
    rw [Ty.evalAll, GroundTy.isDataAll,
      isData_eval parameters naturals families data type indices written.1,
      isDataAll_evalAll parameters naturals families data rest indices written.2]
    rfl
termination_by structural types => types

end

mutual

/-- A written coin type, given which family parameters are coin types, is a coin type at
every instance whose families are at every argument where the parameter is said to be. A
bound is positive at every natural because it is positive by its form. -/
theorem isCoin_eval (coin : Key → Bool) (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (drawn : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.isCoin coin (families.getD position (fun _ => .tuple []) arguments) = true) :
    (type : Ty) → (indices : List Nat) → type.isCoin coin parameters = true →
      GroundTy.isCoin coin (type.eval naturals families indices) = true
  | .bool, _, _ => by simp only [Ty.eval, GroundTy.isCoin]
  | .bounded bound, indices, written => by
    rw [Ty.isCoin] at written
    rw [Ty.eval, GroundTy.isCoin, decide_eq_true_eq]
    exact Size.one_le_of_positive naturals indices written
  | .primitive _, _, written => by
    rw [Ty.isCoin] at written
    rw [Ty.eval, GroundTy.isCoin]
    exact written
  | .sequence item _, indices, written => by
    rw [Ty.isCoin] at written
    rw [Ty.eval, GroundTy.isCoin, everyPosition_eq_true]
    exact fun position =>
      isCoin_eval coin parameters naturals families drawn item
        (position.val :: _ :: indices) written
  | .tuple items, indices, written => by
    rw [Ty.isCoin] at written
    rw [Ty.eval, GroundTy.isCoin]
    exact isCoinAll_evalAll coin parameters naturals families drawn items indices written
  | .parameter position _, _, written => by
    rw [Ty.isCoin] at written
    rw [Ty.eval]
    exact drawn position written _
  | .nat, _, written | .bytes, _, written | .variant _, _, written
  | .handle _ _ _, _, written => by
    simp only [Ty.isCoin, Bool.false_eq_true] at written
termination_by structural type => type

/-- Written coin types, given which family parameters are coin types, are coin types at
every instance whose families are at every argument where the parameter is said to be. -/
theorem isCoinAll_evalAll (coin : Key → Bool) (parameters : Nat → Bool)
    (naturals : List Nat) (families : List (List Nat → GroundTy))
    (drawn : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.isCoin coin (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → Ty.isCoinAll coin parameters types = true →
      GroundTy.isCoinAll coin (Ty.evalAll naturals families indices types) = true
  | [], _, _ => by simp only [Ty.evalAll, GroundTy.isCoinAll]
  | type :: rest, indices, written => by
    rw [Ty.isCoinAll, Bool.and_eq_true] at written
    rw [Ty.evalAll, GroundTy.isCoinAll,
      isCoin_eval coin parameters naturals families drawn type indices written.1,
      isCoinAll_evalAll coin parameters naturals families drawn rest indices written.2]
    rfl
termination_by structural types => types

end

mutual

/-- A written type that has a value by its form, given which family parameters have one, has
a value at every instance whose families have one at every argument where the parameter is
said to. -/
theorem hasValue_eval (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (has : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.hasValue (families.getD position (fun _ => .tuple []) arguments) = true) :
    (type : Ty) → (indices : List Nat) → type.inhabited parameters = true →
      GroundTy.hasValue (type.eval naturals families indices) = true
  | .bool, _, _ | .nat, _, _ | .bytes, _, _ | .primitive _, _, _ | .handle _ _ _, _, _ => by
    simp only [Ty.eval, GroundTy.hasValue]
  | .bounded bound, indices, written => by
    rw [Ty.inhabited] at written
    rw [Ty.eval, GroundTy.hasValue, decide_eq_true_eq]
    exact Size.one_le_of_positive naturals indices written
  | .sequence item length, indices, written => by
    rw [Ty.inhabited, Bool.or_eq_true, beq_iff_eq] at written
    rw [Ty.eval, GroundTy.hasValue, everyPosition_eq_true]
    rcases written with uniform | rfl
    · exact fun position =>
        hasValue_eval parameters naturals families has item (position.val :: _ :: indices) uniform
    · exact fun position => Fin.elim0 position
  | .tuple items, indices, written => by
    rw [Ty.inhabited] at written
    rw [Ty.eval, GroundTy.hasValue]
    exact hasValueAll_evalAll parameters naturals families has items indices written
  | .variant cases, indices, written => by
    rw [Ty.inhabited] at written
    rw [Ty.eval, GroundTy.hasValue]
    exact hasValueAny_evalAll parameters naturals families has cases indices written
  | .parameter position _, _, written => by
    rw [Ty.inhabited] at written
    rw [Ty.eval]
    exact has position written _
termination_by structural type => type

/-- Written types that each have a value by their form have one at every instance. -/
theorem hasValueAll_evalAll (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (has : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.hasValue (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → Ty.inhabitedAll parameters types = true →
      GroundTy.hasValueAll (Ty.evalAll naturals families indices types) = true
  | [], _, _ => by simp only [Ty.evalAll, GroundTy.hasValueAll]
  | type :: rest, indices, written => by
    rw [Ty.inhabitedAll, Bool.and_eq_true] at written
    rw [Ty.evalAll, GroundTy.hasValueAll,
      hasValue_eval parameters naturals families has type indices written.1,
      hasValueAll_evalAll parameters naturals families has rest indices written.2]
    rfl
termination_by structural types => types

/-- Written types one of which has a value by its form have such a one at every instance. -/
theorem hasValueAny_evalAll (parameters : Nat → Bool) (naturals : List Nat)
    (families : List (List Nat → GroundTy))
    (has : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.hasValue (families.getD position (fun _ => .tuple []) arguments) = true) :
    (types : List Ty) → (indices : List Nat) → Ty.inhabitedAny parameters types = true →
      GroundTy.hasValueAny (Ty.evalAll naturals families indices types) = true
  | [], _, written => by simp only [Ty.inhabitedAny, Bool.false_eq_true] at written
  | type :: rest, indices, written => by
    rw [Ty.inhabitedAny, Bool.or_eq_true] at written
    rw [Ty.evalAll, GroundTy.hasValueAny, Bool.or_eq_true]
    rcases written with here | later
    · exact .inl (hasValue_eval parameters naturals families has type indices here)
    · exact .inr (hasValueAny_evalAll parameters naturals families has rest indices later)
termination_by structural types => types

end

/-! ## The facts of a class -/

/-- A ground type of a class has a value. -/
theorem hasValue_of_ofClass {coin : Key → Bool} {bound : TypeClass} {type : GroundTy}
    (ofClass : ofClass coin bound type = true) : GroundTy.hasValue type = true := by
  unfold Demonstrandum.ofClass at ofClass
  exact (Bool.and_eq_true_iff.mp ofClass).1

/-- A written type of a class is of the class at every instance whose families are of their
classes. -/
theorem ofClass_eval (coin : Key → Bool) (classes : Nat → Option TypeClass)
    (bound : TypeClass) (type : Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat)
    (admitted : bound.admitsWritten coin classes type = true)
    (known : ∀ position found, classes position = some found → ∀ arguments : List Nat,
      ofClass coin found (families.getD position (fun _ => .tuple []) arguments) = true) :
    ofClass coin bound (type.eval naturals families indices) = true := by
  unfold TypeClass.admitsWritten at admitted
  rw [Bool.and_eq_true] at admitted
  unfold ofClass
  rw [Bool.and_eq_true]
  refine ⟨hasValue_eval _ naturals families ?_ type indices admitted.1, ?_⟩
  · intro position said arguments
    cases found : classes position with
    | none => simp only [found, Option.isSome_none, Bool.false_eq_true] at said
    | some parameterClass =>
      exact hasValue_of_ofClass (known position parameterClass found arguments)
  · have written := admitted.2
    cases bound with
    | any => rfl
    | data =>
      refine isData_eval _ naturals families ?_ type indices written
      intro position said arguments
      cases found : classes position with
      | none => simp only [found, Option.map_none, Option.getD_none, Bool.false_eq_true] at said
      | some parameterClass =>
        have ofFound := known position parameterClass found arguments
        unfold ofClass at ofFound
        rw [Bool.and_eq_true] at ofFound
        cases parameterClass with
        | any =>
          simp only [found, Option.map_some, Option.getD_some, TypeClass.isData,
            Bool.false_eq_true] at said
        | data => exact ofFound.2
        | coin => exact isData_of_isCoin coin _ ofFound.2
    | coin =>
      refine isCoin_eval coin _ naturals families ?_ type indices written
      intro position said arguments
      have ofFound := known position .coin (beq_iff_eq.mp said) arguments
      unfold ofClass at ofFound
      rw [Bool.and_eq_true] at ofFound
      exact ofFound.2

/-! ## Values supplied by the context -/

section

variable (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat)

mutual

/-- A product can be projected and every case of a variant must supply the target. -/
theorem hasValue_of_providedBy (target input : Ty)
    (given : (input.eval naturals families indices).hasValue = true)
    (provides : target.providedBy input = true) :
    (target.eval naturals families indices).hasValue = true := by
  unfold Ty.providedBy at provides
  rw [Bool.or_eq_true, beq_iff_eq] at provides
  rcases provides with rfl | parts
  · exact given
  cases input with
  | tuple fields =>
    rw [Ty.eval, GroundTy.hasValue] at given
    exact hasValue_of_providedByAny target fields given parts
  | variant cases =>
    rw [Ty.eval, GroundTy.hasValue] at given
    exact hasValue_of_providedByAll target cases given parts
  | _ => contradiction
termination_by structural input

theorem hasValue_of_providedByAny (target : Ty) :
    (inputs : List Ty) →
    GroundTy.hasValueAll (Ty.evalAll naturals families indices inputs) = true →
    target.providedByAny inputs = true → (target.eval naturals families indices).hasValue = true
  | [], _, parts => by simp [Ty.providedByAny] at parts
  | input :: rest, given, parts => by
    rw [Ty.evalAll, GroundTy.hasValueAll, Bool.and_eq_true] at given
    rw [Ty.providedByAny, Bool.or_eq_true] at parts
    rcases parts with here | later
    · exact hasValue_of_providedBy target input given.1 here
    · exact hasValue_of_providedByAny target rest given.2 later
termination_by structural inputs => inputs

theorem hasValue_of_providedByAll (target : Ty) :
    (inputs : List Ty) →
    GroundTy.hasValueAny (Ty.evalAll naturals families indices inputs) = true →
    target.providedByAll inputs = true → (target.eval naturals families indices).hasValue = true
  | [], given, _ => by simp [Ty.evalAll, GroundTy.hasValueAny] at given
  | input :: rest, given, parts => by
    rw [Ty.evalAll, GroundTy.hasValueAny, Bool.or_eq_true] at given
    rw [Ty.providedByAll, Bool.and_eq_true] at parts
    rcases given with here | later
    · exact hasValue_of_providedBy target input here parts.1
    · exact hasValue_of_providedByAll target rest later parts.2
termination_by structural inputs => inputs

end

variable (parameters : Nat → Bool) (inputs : List Ty)

mutual

/-- The check with hypotheses holds at every instance that supplies the inputs. -/
theorem hasValue_of_inhabitedGiven
    (has : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.hasValue (families.getD position (fun _ => .tuple []) arguments) = true)
    (given : GroundTy.hasValueAll (Ty.evalAll naturals families indices inputs) = true)
    (target : Ty)
    (written : target.inhabitedGiven parameters inputs = true) :
    (target.eval naturals families indices).hasValue = true := by
  unfold Ty.inhabitedGiven at written
  rcases Bool.or_eq_true_iff.mp written with build | supplied
  · cases target with
    | tuple fields =>
      rw [Ty.eval, GroundTy.hasValue]
      exact hasValueAll_of_inhabitedGiven has given fields build
    | variant cases =>
      rw [Ty.eval, GroundTy.hasValue]
      exact hasValueAny_of_inhabitedGiven has given cases build
    | _ => exact hasValue_eval parameters naturals families has _ indices build
  · exact hasValue_of_providedByAny naturals families indices target inputs given supplied
termination_by structural target

theorem hasValueAll_of_inhabitedGiven
    (has : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.hasValue (families.getD position (fun _ => .tuple []) arguments) = true)
    (given : GroundTy.hasValueAll (Ty.evalAll naturals families indices inputs) = true) :
    (targets : List Ty) → Ty.inhabitedAllGiven parameters inputs targets = true →
      GroundTy.hasValueAll (Ty.evalAll naturals families indices targets) = true
  | [], _ => by simp [Ty.evalAll, GroundTy.hasValueAll]
  | target :: rest, written => by
    rw [Ty.inhabitedAllGiven, Bool.and_eq_true] at written
    rw [Ty.evalAll, GroundTy.hasValueAll, Bool.and_eq_true]
    exact ⟨hasValue_of_inhabitedGiven has given target written.1,
      hasValueAll_of_inhabitedGiven has given rest written.2⟩
termination_by structural targets => targets

theorem hasValueAny_of_inhabitedGiven
    (has : ∀ position, parameters position = true → ∀ arguments : List Nat,
      GroundTy.hasValue (families.getD position (fun _ => .tuple []) arguments) = true)
    (given : GroundTy.hasValueAll (Ty.evalAll naturals families indices inputs) = true) :
    (targets : List Ty) → Ty.inhabitedAnyGiven parameters inputs targets = true →
      GroundTy.hasValueAny (Ty.evalAll naturals families indices targets) = true
  | [], written => by simp [Ty.inhabitedAnyGiven] at written
  | target :: rest, written => by
    rw [Ty.inhabitedAnyGiven, Bool.or_eq_true] at written
    rw [Ty.evalAll, GroundTy.hasValueAny, Bool.or_eq_true]
    exact written.imp (hasValue_of_inhabitedGiven has given target)
      (hasValueAny_of_inhabitedGiven has given rest)
termination_by structural targets => targets

end

end

end

end Demonstrandum
