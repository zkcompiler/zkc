module

public import Demonstrandum.Semantics.Unsized.Code
public import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Value

/-!
# What the functions of the core give on values without lengths

A function of the core reads its arguments at types that its sizes give. Where they do not read, the
call ends with a fault, and else it gives a typed value. So on arguments that are values of shapes
each function that typed code names gives the value that typed code says (`Right`), or a fault:
nothing is asked of a length here.
-/

namespace Demonstrandum.Unsized

open Quod.Datum

public section

/-- An outcome that is a good value, or a fault. -/
@[expose] def Right {α : Type} (good : α → Prop) (outcome : Except Ending α) : Prop :=
  (∃ value, outcome = .ok value ∧ good value) ∨ outcome = .error .fault

variable {carrier : Carriers}

/-! ## Values of a sequence -/

theorem is_sequence {item : Shape} {length : Nat} {types : Fin length → GroundTy}
    {value : El carrier (.sequence length types)} {known : (Shape.sequence item).Value carrier}
    (is : (Shape.sequence item).Is (encode carrier (.sequence length types) value) known)
    (place : Fin length) :
    item.Is (encode carrier (types place) (value place)) (known place.val) := by
  obtain ⟨items, same, each⟩ := is
  obtain rfl := Val.sequence.inj same
  have here := each place.val (by rw [Array.size_ofFn]; exact place.isLt)
  rwa [Array.getElem_ofFn] at here

theorem is_ofFn {item : Shape} {length : Nat} {items : Fin length → Val carrier}
    {known : (Shape.sequence item).Value carrier}
    (each : ∀ place, item.Is (items place) (known place.val)) :
    (Shape.sequence item).Is (.sequence (Array.ofFn items)) known := by
  refine ⟨_, rfl, fun place below => ?_⟩
  rw [Array.getElem_ofFn]
  exact each ⟨place, by rwa [Array.size_ofFn] at below⟩

/-! ## A call of a function that has a value at every argument -/

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- A total function gives its value at typed arguments, or its arguments do not read. -/
theorem apply_total {key : Key} {declaration : FunctionDecl}
    {body : (inputs : DeclaredStatics declaration.statics) →
      Arguments I.carrier inputs.values declaration.parameters →
        Result I.carrier inputs.values declaration.result}
    (is : I.typed? key = some ⟨declaration, .total body⟩) (statics : Statics)
    (arguments : List (Val I.carrier)) :
    (∃ (fits : statics.fits declaration.statics = true)
      (typed : Arguments I.carrier (statics.declared declaration.statics fits).values
        declaration.parameters), arguments = encodeAll I.carrier _ typed ∧
        I.apply key statics arguments =
          .ok (encode I.carrier _ (body (statics.declared declaration.statics fits) typed))) ∨
      I.apply key statics arguments = .error .fault := by
  simp only [Interpretation.apply, is, FunctionMeaning.call]
  by_cases fits : statics.fits declaration.statics = true
  · rw [dite_eq_left fits]
    cases read : decodeAll I.carrier _ arguments with
    | none => exact .inr rfl
    | some typed =>
      exact .inl ⟨fits, typed, (encodeAll_of_decodeAll I.carrier _ _ _ read).symm, rfl⟩
  · exact .inr (dite_eq_right fits)

/-- A function that is declared with no static natural ends with a fault at one or more and at no
type. -/
theorem apply_sized {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration)
    (none : declaration.statics.naturals = 0) (size : Nat) (sizes : List Nat)
    (arguments : List (Val I.carrier)) :
    I.apply key ⟨size :: sizes, []⟩ arguments = .error .fault := by
  obtain ⟨meaning, typed⟩ := I.typed?_of_functionInScope? found
  simp only [Interpretation.apply, typed, FunctionMeaning.call]
  exact dite_eq_right (by simp [Statics.fits, none])

/-- A declared function that cannot stop gives a value at arguments of its types, where the type of
its result has one. -/
theorem apply_returns {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration)
    (total : declaration.guarded = false) (statics : Statics)
    (fits : statics.fits declaration.statics = true)
    (has : ((statics.declared declaration.statics fits).values.ground declaration.result).hasValue =
      true)
    (arguments : Arguments I.carrier (statics.declared declaration.statics fits).values
      declaration.parameters) (which : Ending) :
    I.apply key statics (encodeAll I.carrier _ arguments) ≠ .error which := by
  obtain ⟨meaning, typed⟩ := I.typed?_of_functionInScope? found
  obtain ⟨value, gives⟩ := Option.isSome_iff_exists.mp (meaning.defined _ arguments total has)
  rw [I.apply_encodeAll key declaration meaning typed statics fits arguments]
  simp [FunctionMeaning.finish, gives, inDomain, Except.map]

/-- **What a function that is declared with no static natural gives at values is right at any
naturals**: at none it is what the function gives, and at one or more a fault. -/
theorem right_of_apply {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration)
    (none : declaration.statics.naturals = 0) {arguments : List (Val I.carrier)}
    {value : Val I.carrier} (gives : I.apply key ⟨[], []⟩ arguments = .ok value)
    (sizes : List Nat) : Right (· = value) (I.apply key ⟨sizes, []⟩ arguments) :=
  match sizes with
  | [] => .inl ⟨value, gives, rfl⟩
  | _ :: _ => .inr (apply_sized I found none _ _ _)

/-- **And what is right of a declared function that cannot stop is what it gives**, at arguments of
its types, where the type of its result has a value. -/
theorem apply_of_right {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration)
    (total : declaration.guarded = false) {statics : Statics}
    (fits : statics.fits declaration.statics = true)
    (has : ((statics.declared declaration.statics fits).values.ground declaration.result).hasValue =
      true)
    (arguments : Arguments I.carrier (statics.declared declaration.statics fits).values
      declaration.parameters) {value : Val I.carrier}
    (right : Right (· = value) (I.apply key statics (encodeAll I.carrier _ arguments))) :
    I.apply key statics (encodeAll I.carrier _ arguments) = .ok value :=
  have ⟨_, gives, same⟩ :=
    right.resolve_right (apply_returns I found total statics fits has arguments _)
  gives.trans (congrArg _ same)

/-- Two typed values that are written the same are the same. -/
theorem encode_injective (type : GroundTy) {value other : El carrier type}
    (same : encode carrier type value = encode carrier type other) : value = other := by
  have read := congrArg (decode carrier type) same
  rw [decode_encode, decode_encode] at read
  exact Option.some.inj read

/-- The item at a position. -/
theorem apply_get {item : Shape} (before after : Nat) (family : List Nat → GroundTy)
    {found : List (Val I.carrier)} {known : (Shape.sequence item).Value I.carrier}
    (are : Shape.AllAre [.sequence item] found (known, ())) :
    Right (item.Is · (known before))
      (I.apply Core.sequenceGet.key ⟨[before, after], [family]⟩ found) := by
  rcases apply_total I (key := Core.sequenceGet.key) rfl ⟨[before, after], [family]⟩ found with
    ⟨fits, typed, rfl, gives⟩ | fault
  · obtain ⟨first, others, same, is, -⟩ := are
    obtain ⟨rfl, -⟩ := List.cons.inj same
    refine .inl ⟨_, gives, ?_⟩
    refine Eq.mpr (congrArg (item.Is · _) (encode_cast (sequenceGet_item _) _)) ?_
    exact is_sequence is ⟨before, sequenceGet_below [before, after]⟩
  · exact .inr fault

/-- Two sequences as one. -/
theorem apply_append {item : Shape} (length other : Nat) (family : List Nat → GroundTy)
    {found : List (Val I.carrier)} {first second : (Shape.sequence item).Value I.carrier}
    (are : Shape.AllAre [.sequence item, .sequence item] found (first, second, ())) :
    Right ((Shape.sequence item).Is · fun place =>
        if place < length then first place else second (place - length))
      (I.apply Core.sequenceAppend.key ⟨[length, other], [family]⟩ found) := by
  rcases apply_total I (key := Core.sequenceAppend.key) rfl ⟨[length, other], [family]⟩ found with
    ⟨fits, typed, rfl, gives⟩ | fault
  · obtain ⟨_, _, same, one, _, _, same', two, -⟩ := are
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    obtain ⟨rfl, -⟩ := List.cons.inj same'
    refine .inl ⟨_, gives, is_ofFn fun place => ?_⟩
    have size : (Size.parameter 0).eval [length, other] [] = length := by
      rw [← Size.tidy_eq]; rfl
    by_cases below : place.val < (Size.parameter 0).eval [length, other] []
    · have inside : place.val < length := Nat.lt_of_lt_of_eq below size
      rw [ite_eq_left inside]
      refine Eq.mpr (congrArg (item.Is · _) (congrArg (encode I.carrier _) (dite_eq_left below))) ?_
      exact is_sequence one ⟨place.val, below⟩
    · have outside : ¬ place.val < length :=
        fun inside => below (Nat.lt_of_lt_of_eq inside size.symm)
      rw [ite_eq_right outside]
      refine Eq.mpr (congrArg (item.Is · _)
        (congrArg (encode I.carrier _) (dite_eq_right below))) ?_
      have there := is_sequence two ⟨place.val - (Size.parameter 0).eval [length, other] [],
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt below)
          (Nat.lt_of_lt_of_eq place.isLt (sum_bound [length, other] []))⟩
      simp only [size] at there
      exact there
  · exact .inr fault

/-- A sequence as rows. -/
theorem apply_chunks {item : Shape} (rows width : Nat) (family : List Nat → GroundTy)
    {found : List (Val I.carrier)} {known : (Shape.sequence item).Value I.carrier}
    (are : Shape.AllAre [.sequence item] found (known, ())) :
    Right ((Shape.sequence (.sequence item)).Is · fun row place => known (row * width + place))
      (I.apply Core.sequenceChunks.key ⟨[rows, width], [family]⟩ found) := by
  rcases apply_total I (key := Core.sequenceChunks.key) rfl ⟨[rows, width], [family]⟩ found with
    ⟨fits, typed, rfl, gives⟩ | fault
  · obtain ⟨_, _, same, is, -⟩ := are
    obtain ⟨rfl, -⟩ := List.cons.inj same
    refine .inl ⟨_, gives, is_ofFn fun row => is_ofFn fun place => ?_⟩
    have size : (Size.parameter 1).eval [rows, width] [] = width := by
      rw [← Size.tidy_eq]; rfl
    have there := is_sequence is ⟨row.val * (Size.parameter 1).eval [rows, width] [] + place.val, by
      rw [product_bound]
      exact pair_below row.isLt place.isLt⟩
    simp only [size] at there
    exact there
  · exact .inr fault

/-! ## Equality -/

/-- Two values of a shape with no sequence are one where they are the same value of the shape. -/
theorem eq_iff_of_flat {shape : Shape} (flat : Flat shape) :
    {value other : Val carrier} → {known known' : shape.Value carrier} →
      shape.Is value known → shape.Is other known' → (value = other ↔ known = known') := by
  induction flat with
  | bool => rintro _ _ _ _ ⟨⟩ ⟨⟩; exact Val.bool.injEq _ _ ▸ Iff.rfl
  | nat => rintro _ _ _ _ ⟨⟩ ⟨⟩; exact Val.nat.injEq _ _ ▸ Iff.rfl
  | bytes => rintro _ _ _ _ ⟨⟩ ⟨⟩; exact Val.bytes.injEq _ _ ▸ Iff.rfl
  | primitive =>
    rintro _ _ _ _ ⟨⟩ ⟨⟩
    exact ⟨fun same => eq_of_heq (Val.primitive.inj same).2, fun same => congrArg _ same⟩
  | unit =>
    rintro _ _ _ _ ⟨_, rfl, are⟩ ⟨_, rfl, are'⟩
    cases are; cases are'
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | pair _ _ first others =>
    rintro _ _ _ _ ⟨_, rfl, _, _, rfl, is, are⟩ ⟨_, rfl, _, _, rfl, is', are'⟩
    rw [Val.tuple.injEq, List.cons.injEq, first is is', ← Val.tuple.injEq,
      others ⟨_, rfl, are⟩ ⟨_, rfl, are'⟩]
    exact Prod.ext_iff.symm

/-- Whether two values with no sequence are equal. -/
theorem apply_equal {shape : Shape} (flat : Flat shape) (family : List Nat → GroundTy)
    {found : List (Val I.carrier)} {first second : shape.Value I.carrier}
    (are : Shape.AllAre [shape, shape] found (first, second, ())) :
    Right (Shape.bool.Is ·
        (@decide (first = second) (flat.decEq I.equal _ _)))
      (I.apply Core.dataEq.key ⟨[], [family]⟩ found) := by
  rcases apply_total I (key := Core.dataEq.key) rfl ⟨[], [family]⟩ found with
    ⟨fits, typed, rfl, gives⟩ | fault
  · obtain ⟨_, _, same, one, _, _, same', two, -⟩ := are
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    obtain ⟨rfl, -⟩ := List.cons.inj same'
    refine .inl ⟨_, gives, ?_⟩
    refine congrArg Val.bool (decide_eq_decide.mpr ?_)
    refine Iff.trans ?_ (eq_iff_of_flat flat one two)
    exact ⟨fun same => congrArg (encode I.carrier _) same, encode_injective _⟩
  · exact .inr fault

end

end Demonstrandum.Unsized
