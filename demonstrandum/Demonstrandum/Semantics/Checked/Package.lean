module

import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.PackageStep
public import Demonstrandum.Semantics.Checked.HeldTypes
public import Demonstrandum.Semantics.Checked.Iteration
public import Demonstrandum.Semantics.Checked.Safe

/-!
# A checked package

A package answers each operation that it provides by a body. The check types that body once,
over the package's own static parameters followed by the operation's. So the handler of a
checked package answers an operation that it provides safely, within what the package uses,
from a state that reads at the package's state to one that does, with a reply of the
operation's reply type; and it passes every other operation on.

The body of an operation runs at a node of a process: at the package's naturals followed by
the node's, and at the package's families followed by the node's types. Two facts carry the
check of the body over to that run. A type of the operation's declaration, read in the body
(`Ty.inOperation`), evaluates there to the type at the node's static values; so the node's
arguments read at the types that the body was checked at, and the reply that the body gives
reads at the node's reply type.

Where the package holds the operation's kind, the body gives or is given a value held, at the type
that the package holds of the kind. That type evaluates in the body to one type for all the nodes
of one label, so the table is good where each value in it reads at that type at the value's own
label (`goodTable`): a value that a `receive` or a `send` gives is put there with the label of its
node, and a query takes a value at its own label alone.

And the environment fits the place of the body: the node's
types are of their classes because the node is admitted, and what the package's place owes
does not change when families are put after the package's own.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp Provenance

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The place of a package: what its bodies stand in, before an operation's own parameters.
It provides no kind; the place of the body of an operation of a kind does
(`Quod.Datum.Package.place`). -/
@[expose] def packagePlace (package : Package) (statement : Bool) : Place :=
  ⟨package.vocabulary, package.naturals, package.families, package.interfaces, package.slots,
    package.packages, statement, none⟩

/-! ## What the check of a package gives -/

/-- What `forM` passes in `Except`, it passes at each item. -/
private theorem forM_ok_of_mem {α ε : Type} (check : α → Except ε Unit) :
    (items : List α) → items.forM check = .ok () → ∀ item ∈ items, check item = .ok ()
  | [], _, _, member => nomatch member
  | first :: rest, passed, item, member => by
    simp only [List.forM] at passed
    obtain ⟨_, firstPassed, restPassed⟩ := ok_of_bind passed
    rcases List.mem_cons.mp member with here | later
    · rw [here, firstPassed]
    · exact forM_ok_of_mem check rest restPassed item later

/-- A checked package holds the rules of its header, and its signature is well formed in its
vocabulary. -/
theorem rules_of_packageCheck {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) :
    (∀ rule ∈ package.toHeader.rules, rule.1 = true) ∧
      package.signature.scoped package.vocabulary package.families
        package.interfaces = true := by
  obtain ⟨_, -, passed⟩ := ok_of_bind checked
  obtain ⟨_, rules, -⟩ := ok_of_bind passed
  have all := holds_of_firstRefused _ rules
  exact ⟨fun rule member => all rule (List.mem_append_left _ member),
    all _ (List.mem_append_right _ List.mem_cons_self)⟩

/-- The body of each operation of a checked package passes its check. -/
theorem checkOperation_of_check {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) :
    ∀ entry ∈ package.operations, package.checkOperation statement entry = .ok () := by
  obtain ⟨_, -, passed⟩ := ok_of_bind checked
  obtain ⟨_, -, passed⟩ := ok_of_bind passed
  exact forM_ok_of_mem _ _ passed

/-- The body of an operation that passes its check is one at the operation's declaration: at
the package's parameters, its state and the arguments of the body's shape, it gives the pair of
the state and the second part of the shape. -/
theorem checkBody_of_checkOperation {package : Package} {statement : Bool} {key : OperationKey}
    {body : Body} (checked : package.checkOperation statement (key, body) = .ok ()) :
    ∃ declaration, package.vocabulary.operationInScope? key = some declaration ∧
      (package.place declaration statement).checkBody package.uses 0
        (package.parameters ++ package.state :: (package.shape declaration).arguments).reverse
          body = .ok (.tuple [package.state, (package.shape declaration).second]) := by
  unfold Package.checkOperation at checked
  split at checked
  · cases checked
  · rename_i declaration inScope
    obtain ⟨result, bodyChecked, rule⟩ := ok_of_bind checked
    have same := holds_of_firstRefused _ rule _ List.mem_cons_self
    simp only [beq_iff_eq] at same
    exact ⟨declaration, inScope, same ▸ bodyChecked⟩

/-- A key that a package provides has a body, and the package lists the key with it. -/
theorem body?_of_provides {package : Package} {key : OperationKey}
    (provides : key ∈ package.operations.map (·.1)) :
    ∃ body, package.body? key = some body ∧ (key, body) ∈ package.operations := by
  obtain ⟨entry, member, keyIs⟩ := List.mem_map.mp provides
  unfold Package.body?
  cases found : package.operations.find? (·.1 = key) with
  | none =>
    rw [List.find?_eq_none] at found
    exact absurd (by simpa using keyIs) (found entry member)
  | some first =>
    obtain ⟨inList, same⟩ := find?_key (·.1) package.operations key first found
    exact ⟨first.2, rfl, by rw [← same]; exact inList⟩

/-- A key that a package does not provide has no body. -/
theorem body?_of_not_provides {package : Package} {key : OperationKey}
    (provides : key ∉ package.operations.map (·.1)) : package.body? key = none := by
  unfold Package.body?
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro entry member keyIs
  exact provides (List.mem_map.mpr ⟨entry, member, by simpa using keyIs⟩)

/-! ## A type of an operation, read in its body -/

/-- A type of an operation's declaration, read in the body of the operation (`Ty.inOperation`)
at the package's naturals followed by the node's and the package's families followed by the
node's types, is the declaration's type at the node's static values. -/
theorem eval_inOperation (type : Ty) (own : List Nat) (families : List (List Nat → GroundTy))
    (naturals : List Nat) (types : List GroundTy) :
    (Ty.inOperation own.length families.length type).eval (own ++ naturals)
        (families ++ (Statics.ofTypes naturals types).families) [] =
      (Statics.ofTypes naturals types).ground type :=
  Ty.eval_substitute (fun position => .parameter (position + own.length))
    (fun position => some (.parameter (position + families.length) []))
    (own ++ naturals) (families ++ (Statics.ofTypes naturals types).families) [] naturals
    (Statics.ofTypes naturals types).families
    (fun position => by
      rw [Size.eval_parameter, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel])
    (fun _ absent => nomatch absent)
    (fun position body present => by
      cases present
      funext arguments
      simp only [Ty.family, Ty.eval, List.map_nil, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
      simp only [Statics.ofTypes, List.getElem?_map]
      cases types[position]? <;> rfl)
    type []

/-! ## The place of the body of an operation -/

mutual

/-- A type that is well scoped over some arities is well scoped over arities that hold them. -/
theorem wellScoped_of_arities (naturalCount : Nat) (arities wider : List Nat)
    (holds : ∀ (position arity : Nat), arities[position]? = some arity →
      wider[position]? = some arity) :
    (type : Ty) → (indexCount : Nat) → type.wellScoped naturalCount arities indexCount = true →
      type.wellScoped naturalCount wider indexCount = true
  | .bool, _, _ | .nat, _, _ | .bytes, _, _ | .primitive _, _, _ => by simp only [Ty.wellScoped]
  | .bounded _, _, written => by simpa only [Ty.wellScoped] using written
  | .sequence item _, indexCount, written => by
    simp only [Ty.wellScoped, Bool.and_eq_true] at written ⊢
    exact ⟨wellScoped_of_arities naturalCount arities wider holds item (indexCount + 2)
      written.1, written.2⟩
  | .tuple items, indexCount, written => by
    simp only [Ty.wellScoped] at written ⊢
    exact wellScopedAll_of_arities naturalCount arities wider holds items indexCount written
  | .variant cases, indexCount, written => by
    simp only [Ty.wellScoped] at written ⊢
    exact wellScopedAll_of_arities naturalCount arities wider holds cases indexCount written
  | .handle _ _ types, indexCount, written => by
    simp only [Ty.wellScoped, Bool.and_eq_true] at written ⊢
    exact ⟨written.1,
      wellScopedAll_of_arities naturalCount arities wider holds types indexCount written.2⟩
  | .parameter position _, _, written => by
    simp only [Ty.wellScoped, Bool.and_eq_true, beq_iff_eq] at written ⊢
    exact ⟨holds position _ written.1, written.2⟩
termination_by structural type => type

/-- Types that are well scoped over some arities are well scoped over arities that hold them. -/
theorem wellScopedAll_of_arities (naturalCount : Nat) (arities wider : List Nat)
    (holds : ∀ (position arity : Nat), arities[position]? = some arity →
      wider[position]? = some arity) :
    (types : List Ty) → (indexCount : Nat) →
      Ty.wellScopedAll naturalCount arities indexCount types = true →
      Ty.wellScopedAll naturalCount wider indexCount types = true
  | [], _, _ => by simp only [Ty.wellScopedAll]
  | type :: rest, indexCount, written => by
    simp only [Ty.wellScopedAll, Bool.and_eq_true] at written ⊢
    exact ⟨wellScoped_of_arities naturalCount arities wider holds type indexCount written.1,
      wellScopedAll_of_arities naturalCount arities wider holds rest indexCount written.2⟩
termination_by structural types => types

end

/-- What fills a slot is safe at the slot's signature at families followed by others, where
it is at the families and the signature is written over them. -/
theorem slotSafe_append_families {bindings : List (List OperationKey)}
    {families extra : List (List Nat → GroundTy)} {arities : List Nat}
    (count : families.length = arities.length) {signature : Signature}
    (written : (signature.result :: signature.parameters).all
      (·.wellScoped signature.naturals arities 0) = true)
    {callee : Meaning I} (safe : SlotSafe I bindings families signature callee) :
    SlotSafe I bindings (families ++ extra) signature callee := by
  have same : ∀ sizes, ∀ type ∈ signature.result :: signature.parameters,
      type.eval sizes (families ++ extra) [] = type.eval sizes families [] :=
    fun sizes type inside => Ty.eval_append_families signature.naturals arities 0 sizes
      families extra [] count type (List.all_eq_true.mp written type inside)
  intro sizes values sized typed
  rw [groundAll, List.map_congr_left fun type inside =>
    same sizes type (List.mem_cons_of_mem _ inside)] at typed
  rw [same sizes _ List.mem_cons_self]
  exact safe sizes values sized typed

/-- What fills a package is safe at the package's signature at families followed by others,
where it is at the families and the signature is written over them. -/
theorem packageSafe_append_families {bindings : List (List OperationKey)}
    {families extra : List (List Nat → GroundTy)} {arities : List Nat}
    (count : families.length = arities.length) {signature : PackageSignature}
    (written : (signature.state :: signature.parameters).all
      (·.wellScoped signature.naturals arities 0) = true)
    {install : PackageMeaning I} (safe : PackageSafe I bindings families signature install) :
    PackageSafe I bindings (families ++ extra) signature install := by
  have same : ∀ sizes, ∀ type ∈ signature.state :: signature.parameters,
      type.eval sizes (families ++ extra) [] = type.eval sizes families [] :=
    fun sizes type inside => Ty.eval_append_families signature.naturals arities 0 sizes
      families extra [] count type (List.all_eq_true.mp written type inside)
  intro sizes values sized typed
  rw [groundAll, List.map_congr_left fun type inside =>
    same sizes type (List.mem_cons_of_mem _ inside)] at typed
  rw [same sizes _ List.mem_cons_self]
  exact safe sizes values sized typed

/-- An environment that fits the place of a package, with a node's types after the package's
families, fits the place of the body of the node's operation at the package's naturals
followed by the node's. -/
theorem fits_operation {package : Package} {statement : Bool}
    {bindings : List (List OperationKey)} {environment : Environment I} {sizes : List Nat}
    (fits : Fits I (packagePlace package statement) bindings environment sizes)
    (operation : Operation I) :
    Fits I (package.place operation.declaration statement) bindings
      { environment with families := environment.families ++ operation.statics.families }
      (sizes ++ operation.naturals) := by
  have admitted := operation.admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
  have familyCount : environment.families.length = package.families.length := fits.count
  have typeCount : operation.types.length = operation.declaration.statics.types.length :=
    length_of_admitsTypes _ _ admitted.1.2
  have count : environment.families.length = (packagePlace package statement).arities.length := by
    simp only [Place.arities, packagePlace, List.length_map, familyCount]
  have arities : ∀ (position arity : Nat),
      (packagePlace package statement).arities[position]? = some arity →
        (package.place operation.declaration statement).arities[position]? = some arity := by
    intro position arity present
    have below : position < (packagePlace package statement).arities.length :=
      (List.getElem?_eq_some_iff.mp present).1
    simp only [Place.arities, packagePlace, Package.place, List.map_append] at present below ⊢
    rw [List.getElem?_append_left below]
    exact present
  refine ⟨fits.holds, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (sizes ++ operation.naturals).length =
      package.naturals + operation.declaration.statics.naturals
    rw [List.length_append, admitted.1.1.2, fits.naturals]
    rfl
  · show (environment.families ++ operation.statics.families).length =
      (package.families ++ operation.declaration.statics.signature.families).length
    simp only [List.length_append, Operation.statics, Statics.ofTypes,
      OperationStatics.signature, List.length_map, familyCount, typeCount]
  · intro position signature found arguments
    show ofClass vocabulary.coinType signature.bound
      ((environment.families ++ operation.statics.families).getD position
        (fun _ => .tuple []) arguments) = true
    change (package.families ++ operation.declaration.statics.signature.families)[position]? =
      some signature at found
    rw [List.getD_eq_getElem?_getD]
    by_cases below : position < package.families.length
    · rw [List.getElem?_append_left below] at found
      rw [List.getElem?_append_left (familyCount ▸ below), ← List.getD_eq_getElem?_getD]
      exact fits.classes position signature found arguments
    · have above : package.families.length ≤ position := Nat.le_of_not_lt below
      rw [List.getElem?_append_right above] at found
      rw [List.getElem?_append_right (familyCount ▸ above), familyCount]
      simp only [OperationStatics.signature, List.getElem?_map, Option.map_eq_some_iff] at found
      obtain ⟨bound, boundIs, rfl⟩ := found
      have within : position - package.families.length < operation.types.length := by
        rw [typeCount]; exact (List.getElem?_eq_some_iff.mp boundIs).1
      simp only [Operation.statics, Statics.ofTypes, List.getElem?_map,
        List.getElem?_eq_getElem within, Option.map_some, Option.getD_some]
      exact ofClass_of_admitsTypes _ _ admitted.1.2 _ bound _ boundIs
        (List.getElem?_eq_getElem within)
  · intro signature member
    have written := fits.slotsScoped signature member
    rw [List.all_eq_true] at written ⊢
    exact fun type inside =>
      wellScoped_of_arities _ _ _ arities type 0 (written type inside)
  · intro signature member
    have written := fits.packagesScoped signature member
    rw [List.all_eq_true] at written ⊢
    exact fun type inside =>
      wellScoped_of_arities _ _ _ arities type 0 (written type inside)
  · exact ((List.forall₂_and_left _ _).mpr ⟨fits.slotsScoped, fits.slots⟩).imp
      fun _ _ both => slotSafe_append_families I count both.1 both.2
  · exact ((List.forall₂_and_left _ _).mpr ⟨fits.packagesScoped, fits.packages⟩).imp
      fun _ _ both => packageSafe_append_families I count both.1 both.2

/-! ## The law of a checked package -/

/-- The type of the value that a package holds of a handle of a label, at the package's naturals
and families; the type of no value for a kind that it does not hold. -/
def heldType (package : Package) (naturals : List Nat) (families : List (List Nat → GroundTy))
    (label : OracleLabel) : GroundTy :=
  match package.held? label.kind with
  | some held => held.eval (naturals ++ label.naturals) (families ++ label.statics.families) []
  | none => .variant []

/-- A table is good for a package where each value in it reads at the type that the package holds
at the value's label. -/
def goodTable (package : Package) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (table : HeldTable I) : Prop :=
  ∀ entry ∈ table, Reads I (heldType package naturals families entry.1) entry.2

/-- An empty table is good. -/
theorem goodTable_nil (package : Package) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) : goodTable I package naturals families [] := nofun

/-- A value taken from a good table at a label reads at the type held there. -/
private theorem reads_of_at? {package : Package} {naturals : List Nat}
    {families : List (List Nat → GroundTy)} {table : HeldTable I}
    (good : goodTable I package naturals families table) {label : OracleLabel} {name : Nat}
    {value : Val I.carrier} (found : table.at? label name = some value) :
    Reads I (heldType package naturals families label) value := by
  unfold HeldTable.at? at found
  split at found
  · rename_i other here at_
    split at found
    · rename_i same
      cases found
      exact same ▸ good _ (List.mem_of_getElem? at_)
    · cases found
  · cases found

/-- A value taken from a table is a value of an entry of it. -/
private theorem mem_of_at? {table : HeldTable I} {label : OracleLabel} {name : Nat}
    {value : Val I.carrier} (found : table.at? label name = some value) :
        (label, value) ∈ table := by
  unfold HeldTable.at? at found
  split at found
  · rename_i other here at_
    split at found
    · rename_i same
      cases found
      exact same ▸ List.mem_of_getElem? at_
    · cases found
  · cases found

/-- **The step of a checked package at an operation that it provides**, by a rule of processes and
for two predicates of permitted names, `P` at the package and `W` at the code under it: from a state
that reads at the package's state and a good table, both of permitted names at the package, the step
gives a reply of permitted names at the code under it, and such a state and table again. It is asked
that the names permitted at the package are permitted under it, and so are those of the handles that
the package makes; that the arguments of an operation of a kind that the package does not hold hold
permitted names at the package; and that the package's bodies give by the rule a value of their type
that holds permitted names at the package. -/
theorem evalPackage_step (rule : ProcessRule I)
    (stops : ∀ (α : Type) (good : α → Prop) (which : Ending), which ≠ .fault →
      rule.holds good (exit which))
    {P W : OracleLabel → Nat → Prop} (wide : ∀ label name, P label name → W label name)
    (package : Package) (statement : Bool)
    (checked : package.check statement = .ok ()) (bindings : List (List OperationKey))
    (environment : Environment I) (sizes : List Nat) (values : List (Val I.carrier))
    (placeFits : Fits I (packagePlace package statement) bindings environment sizes)
    (typed : ReadsAll I (groundAll sizes environment.families [] package.parameters) values)
    (known : Knows P values) (handler : PackageHandler I)
    (installed : evalPackage I environment package sizes values = .ok handler)
    (operation : Operation I) (member : operation.declaration.key ∈ package.operations.map (·.1))
    (made : ∀ kind, operation.declaration.key.kind? = some kind →
      (package.held? kind).isSome = true → ∀ label name, label.kind = kind → W label name)
    (given : (∀ kind, operation.declaration.key.kind? = some kind → package.held? kind = none) →
      Knows P (encodeAll I.carrier _ operation.arguments))
    (body : ∀ (body : Body) (scope : List (Val I.carrier)) (context : List Ty) (found : Ty),
      (operation.declaration.key, body) ∈ package.operations →
      (package.place operation.declaration statement).checkBody package.uses 0 context body =
        .ok found →
      ReadsAll I (groundAll (sizes ++ operation.naturals)
        (environment.families ++ operation.statics.families) [] context) scope →
      Knows P scope →
      rule.holds (fun value => Reads I (found.eval (sizes ++ operation.naturals)
          (environment.families ++ operation.statics.families) []) value ∧ Known P value)
        (evalBody I { environment with
            families := environment.families ++ operation.statics.families }
          (sizes ++ operation.naturals) body [] scope))
    (state : PackageState I)
    (stateReads : Reads I (package.state.eval sizes environment.families []) state.1)
    (stateKnown : Known P state.1)
    (tableGood : goodTable I package sizes environment.families state.2)
    (tableKnown : ∀ entry ∈ state.2, Known P entry.2) :
    rule.holds (fun result : El I.carrier operation.reply × PackageState I =>
        Known W (encode I.carrier operation.reply result.1) ∧
        (Reads I (package.state.eval sizes environment.families []) result.2.1 ∧
          Known P result.2.1) ∧
        goodTable I package sizes environment.families result.2.2 ∧
        ∀ entry ∈ result.2.2, Known P entry.2)
      ((handler operation).run state) := by
  have held : vocabulary.holds package.vocabulary = true := placeFits.holds
  have sized : sizes.length = package.naturals := placeFits.naturals
  obtain ⟨code, found, entry⟩ := body?_of_provides member
  obtain ⟨declaration, inScope, bodyChecked⟩ :=
    checkBody_of_checkOperation (checkOperation_of_check checked _ entry)
  have same : declaration = operation.declaration := by
    have admitted := operation.admitted
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
    have inWhole := Vocabulary.operationInScope?_of_holds held inScope
    rw [admitted.1.1.1] at inWhole
    exact (Option.some.inj inWhole).symm
  subst same
  have familyCount : environment.families.length = package.families.length :=
    placeFits.count
  have count : environment.families.length = (package.families.map (·.arity)).length := by
    rw [List.length_map]; exact familyCount
  have signatureScoped := (rules_of_packageCheck checked).2
  simp only [PackageSignature.scoped, Package.signature, Bool.and_eq_true,
    List.all_eq_true] at signatureScoped
  have own : ∀ type ∈ package.state :: package.parameters,
      type.eval (sizes ++ operation.naturals)
          (environment.families ++ operation.statics.families) [] =
        type.eval sizes environment.families [] := by
    intro type member
    have written := Vocabulary.wellScoped_of_forms (signatureScoped.1 type member)
    rw [← sized] at written
    rw [Ty.eval_append_naturals _ 0 sizes operation.naturals _ [] type written,
      Ty.eval_append_families sizes.length _ 0 sizes environment.families _ [] count type
        written]
  have read : ∀ type, (Ty.inOperation package.naturals package.families.length type).eval
      (sizes ++ operation.naturals) (environment.families ++ operation.statics.families) [] =
        operation.statics.ground type := by
    intro type
    have law := eval_inOperation type sizes environment.families operation.naturals
      operation.types
    rwa [sized, familyCount] at law
  have readAll : ∀ types : List Ty, groundAll (sizes ++ operation.naturals)
      (environment.families ++ operation.statics.families) []
      (types.map (Ty.inOperation package.naturals package.families.length)) =
        types.map operation.statics.ground := by
    intro types
    simp only [groundAll, List.map_map]
    exact List.map_congr_left fun type _ => read type
  -- The body, at values that read at its shape, gives a pair that reads at its shape.
  have ran : ∀ (start : Val I.carrier) (scope : List (Val I.carrier)),
      Reads I (package.state.eval sizes environment.families []) start → Known P start →
      ReadsAll I (groundAll (sizes ++ operation.naturals)
        (environment.families ++ operation.statics.families) []
        (package.shape operation.declaration).arguments) scope → Knows P scope →
      rule.holds
        (fun value => ∃ next second, value = .tuple [next, second] ∧
          Reads I (package.state.eval sizes environment.families []) next ∧ Known P next ∧
          Reads I ((package.shape operation.declaration).second.eval
            (sizes ++ operation.naturals)
            (environment.families ++ operation.statics.families) []) second ∧ Known P second)
        (operationBody I environment sizes values operation code (start :: scope)) := by
    intro start scope startReads startKnown scopeReads scopeKnown
    have contextReads : ReadsAll I
        (groundAll (sizes ++ operation.naturals)
          (environment.families ++ operation.statics.families) []
          (package.parameters ++ package.state ::
            (package.shape operation.declaration).arguments).reverse)
        (values ++ start :: scope).reverse := by
      simp only [groundAll, List.map_reverse]
      apply ReadsAll.reverse
      rw [List.map_append, List.map_cons]
      apply readsAll_append
      · rwa [List.map_congr_left (fun type member =>
          own type (List.mem_cons_of_mem _ member))]
      · rw [readsAll_cons, own _ List.mem_cons_self]
        exact ⟨startReads, scopeReads⟩
    unfold operationBody
    rw [← bind_pure (evalBody I _ _ code _ _)]
    refine rule.bind (body code _ _ _ entry bodyChecked contextReads
      (known.both (show Knows P (start :: scope) from ⟨startKnown, scopeKnown⟩)).mirror) ?_
    rintro value ⟨reads, isKnown⟩
    refine rule.pure ?_
    simp only [Ty.eval, Ty.evalAll] at reads
    rw [own _ List.mem_cons_self] at reads
    obtain ⟨items, rfl, itemsRead⟩ := (reads_tuple I).mp reads
    have length := itemsRead.length_eq
    rcases items with _ | ⟨next, _ | ⟨second, _ | ⟨extra, rest⟩⟩⟩
    · simp at length
    · simp at length
    · rw [readsAll_cons, readsAll_cons] at itemsRead
      exact ⟨next, second, rfl, itemsRead.1, isKnown.1, itemsRead.2.1, isKnown.2.1⟩
    · simp at length
  -- A reply that reads at the operation's reply type is given.
  have replied : ∀ (reply : Val I.carrier) (kept : PackageState I),
      Reads I operation.reply reply → Known W reply →
      ((Reads I (package.state.eval sizes environment.families []) kept.1 ∧ Known P kept.1) ∧
        goodTable I package sizes environment.families kept.2 ∧
        ∀ entry ∈ kept.2, Known P entry.2) →
      rule.holds
        (fun result : El I.carrier operation.reply × PackageState I =>
          Known W (encode I.carrier operation.reply result.1) ∧
          (Reads I (package.state.eval sizes environment.families []) result.2.1 ∧
            Known P result.2.1) ∧
          goodTable I package sizes environment.families result.2.2 ∧
          ∀ entry ∈ result.2.2, Known P entry.2)
        ((·, kept) <$> orEnd (Demonstrandum.inScope
          (decode I.carrier operation.reply reply))) := by
    intro reply kept reads permitted good
    obtain ⟨typedReply, decoded⟩ := Option.isSome_iff_exists.mp reads
    rw [decoded]
    refine rule.map (rule.pure (p := (· = typedReply)) rfl) ?_
    rintro _ rfl
    exact ⟨by rwa [reencode _ _ _ decoded], good⟩
  have argumentsRead : ReadsAll I (operation.declaration.parameters.map
      operation.statics.ground) (encodeAll I.carrier _ operation.arguments) := by
    have law := readsAll_encodeAll I _ operation.arguments
    generalize encodeAll I.carrier _ operation.arguments = arguments at law ⊢
    rwa [Ty.evalAll_eq_map] at law
  rw [(evalPackage_run installed).2, found]
  by_cases unheld : ∀ kind, operation.declaration.key.kind? = some kind →
      package.held? kind = none
  · rw [tableStep_unheld fun kind here => by rw [unheld kind here]; rfl]
    rw [Package.shape_unheld unheld] at ran
    simp only [readAll, read] at ran
    simp only [stateStep, map_bind]
    refine rule.bind (ran _ _ stateReads stateKnown argumentsRead (given unheld)) ?_
    rintro _ ⟨next, reply, rfl, nextReads, nextKnown, replyReads, replyKnown⟩
    rw [Functor.map_map]
    exact replied reply (next, state.2) replyReads (replyKnown.wider wide)
      ⟨⟨nextReads, nextKnown⟩, tableGood, tableKnown⟩
  · simp only [not_forall] at unheld
    obtain ⟨kind, ofKind, isHeld⟩ := unheld
    obtain ⟨type, here⟩ := Option.ne_none_iff_exists'.mp isHeld
    obtain ⟨action, key⟩ : ∃ action, operation.declaration.key = .ofKind kind action := by
      cases key : operation.declaration.key with
      | declared _ => rw [key] at ofKind; cases ofKind
      | ofKind other action => rw [key] at ofKind; cases ofKind; exact ⟨action, rfl⟩
    have atLabel : heldType package sizes environment.families (operation.label kind) =
        type.eval (sizes ++ operation.naturals)
          (environment.families ++ operation.statics.families) [] := by
      simp only [heldType, here]
    rw [tableStep_held key (by rw [here]; rfl)]
    unfold heldStep
    dsimp only
    by_cases query : action = .query
    · subst query
      obtain ⟨-, name, index, encoded⟩ := operation.query_shape key
      obtain ⟨declared, -, isQuery⟩ := operation.declared_kind key
      rw [encoded] at argumentsRead
      rw [Package.shape_query key here] at ran
      have indexRead : ReadsAll I ((operation.declaration.parameters.drop 1).map
          operation.statics.ground) [encode I.carrier _ index] := by
        rw [isQuery] at argumentsRead ⊢
        exact ((readsAll_cons I).mp argumentsRead).2
      simp only [encoded]
      split
      · exact stops _ _ _ nofun
      · rename_i value at_
        have valueReads := reads_of_at? I tableGood at_
        have valueKnown := tableKnown _ (mem_of_at? I at_)
        rw [atLabel] at valueReads
        refine rule.bind (ran _ [value, encode I.carrier _ index] stateReads stateKnown ?_
          ⟨valueKnown, Operation.index_known P operation key index, trivial⟩) ?_
        · simp only [groundAll, List.map_cons]
          refine (readsAll_cons I).mpr ⟨valueReads, ?_⟩
          have rest := readAll (operation.declaration.parameters.drop 1)
          rw [groundAll] at rest
          rwa [rest]
        · rintro _ ⟨next, reply, rfl, nextReads, nextKnown, replyReads, replyKnown⟩
          rw [read] at replyReads
          exact replied reply (next, state.2) replyReads (replyKnown.wider wide)
            ⟨⟨nextReads, nextKnown⟩, tableGood, tableKnown⟩
    · rw [Package.shape_maker key query here] at ran
      simp only [readAll] at ran
      have maker : operation.reply = .handle kind operation.naturals operation.types := by
        cases action with
        | query => exact absurd rfl query
        | send => exact (operation.send_shape key).1
        | receive => exact operation.receive_shape key
      split
      · exact absurd rfl query
      · refine rule.bind (ran _ _ stateReads stateKnown argumentsRead
          (Operation.maker_known P operation key query)) ?_
        rintro _ ⟨next, value, rfl, nextReads, nextKnown, valueReads, valueKnown⟩
        refine replied _ (next, state.2 ++ [(operation.label kind, value)]) ?_
          (made kind ofKind (by rw [here]; rfl) _ _ rfl) ⟨⟨nextReads, nextKnown⟩, ?_, ?_⟩
        · exact (congrArg (Reads I · _) maker).mpr ((reads_handle I).mpr ⟨_, rfl⟩)
        · intro entry member
          rcases List.mem_append.mp member with before | last
          · exact tableGood entry before
          · cases List.mem_singleton.mp last
            rw [atLabel]
            exact valueReads
        · intro entry member
          rcases List.mem_append.mp member with before | last
          · exact tableKnown entry before
          · cases List.mem_singleton.mp last
            exact valueKnown

/-- A checked package, in an environment that fits its place at every naturals, is safe at
its own signature, whatever it holds. -/
theorem evalPackage_safe (package : Package) (statement : Bool)
    (checked : package.check statement = .ok ()) (bindings : List (List OperationKey))
    (environment : Environment I)
    (fits : ∀ naturals, naturals.length = package.naturals →
      Fits I (packagePlace package statement) bindings environment naturals) :
    PackageSafe I bindings environment.families package.signature
      (evalPackage I environment package) := by
  intro sizes values sized typed
  dsimp only [Package.signature] at sized typed ⊢
  have placeFits := fits sizes sized
  have held : vocabulary.holds package.vocabulary = true := placeFits.holds
  have counted : values.length = package.parameters.length := by
    simpa [groundAll] using typed.length_eq
  refine ⟨fun which ended => ?_, fun handler installed =>
    ⟨goodTable I package sizes environment.families, nofun, ?_⟩⟩
  · obtain ⟨handler, installed⟩ := evalPackage_installed environment held sized counted
    rw [installed] at ended
    cases ended
  · intro operation
    refine ⟨fun member state goodState => ?_, fun member state => ?_⟩
    · refine safe_mono I (evalPackage_step I (safetyRule I
          (keyed I (package.uses.at bindings).keys))
        (fun α good _ noFault => safe_exit (α := α) (good := good)
          (allowed := keyed I (package.uses.at bindings).keys) I noFault)
        (P := fun _ _ => True) (W := fun _ _ => True) (fun _ _ => id) package statement checked
        bindings environment sizes values placeFits typed (knows_all (fun _ _ => trivial) _) handler
        installed operation member (fun _ _ _ _ _ _ => trivial)
        (fun _ => knows_all (fun _ _ => trivial) _)
        (fun body scope context found _ passes reads _ =>
          safe_mono I (checkBody_safe I _ bindings _ _ (fits_operation I placeFits operation) body
            package.uses [] context scope found passes reads) (fun _ allowed => allowed)
            fun value reads => ⟨reads, known_all (fun _ _ => trivial) value⟩)
        state goodState.1 (known_all (fun _ _ => trivial) _) goodState.2
        fun _ _ => known_all (fun _ _ => trivial) _) (fun _ allowed => allowed) ?_
      exact fun _ kept => ⟨kept.2.1.1, kept.2.2.1⟩
    · rw [(evalPackage_run installed).2, body?_of_not_provides member, tableStep_absent]

end

end Demonstrandum
