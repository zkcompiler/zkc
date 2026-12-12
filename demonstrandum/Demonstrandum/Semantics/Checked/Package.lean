module

import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Instantiate
import Demonstrandum.Semantics.Checked.Class
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Types.Size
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
reads at the node's reply type. And the environment fits the place of the body: the node's
types are of their classes because the node is admitted, and what the package's place owes
does not change when families are put after the package's own.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The place of a package: what its bodies stand in, before an operation's own parameters. -/
@[expose] def packagePlace (package : Package) (statement : Bool) : Place :=
  ⟨package.vocabulary, package.naturals, package.families, package.slots, package.packages,
    statement⟩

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

/-- A checked package holds the rules of its header, and its signature is in scope. -/
theorem rules_of_packageCheck {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) :
    (∀ rule ∈ package.toHeader.rules, rule.1 = true) ∧
      package.signature.scoped (package.families.map (·.arity))
        package.interfaces.length = true := by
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
the package's parameters, its state and the operation's arguments, it gives the pair of the
state and the reply. -/
theorem checkBody_of_checkOperation {package : Package} {statement : Bool} {key : OperationKey}
    {body : Body} (checked : package.checkOperation statement (key, body) = .ok ()) :
    ∃ declaration, package.vocabulary.operationInScope? key = some declaration ∧
      (package.place declaration statement).checkBody package.uses 0
        (package.parameters ++ package.state :: declaration.parameters.map
          (Ty.inOperation package.naturals package.families.length)).reverse body =
        .ok (.tuple [package.state,
          Ty.inOperation package.naturals package.families.length declaration.reply]) := by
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

/-- Ground types that are admitted as the type parameters of an operation are as many as the
operation declares. -/
theorem length_of_admitsTypes {coin : Key → Bool} :
    (bounds : List TypeClass) → (types : List GroundTy) → admitsTypes coin bounds types = true →
      types.length = bounds.length
  | [], [], _ => rfl
  | _ :: bounds, _ :: types, admitted => by
    simp only [admitsTypes, Bool.and_eq_true] at admitted
    simp only [List.length_cons, length_of_admitsTypes bounds types admitted.2]
  | [], _ :: _, admitted => by simp [admitsTypes] at admitted
  | _ :: _, [], admitted => by simp [admitsTypes] at admitted

/-- Ground types that are admitted as the type parameters of an operation are each of the
class that is asked for. -/
theorem ofClass_of_admitsTypes {coin : Key → Bool} :
    (bounds : List TypeClass) → (types : List GroundTy) → admitsTypes coin bounds types = true →
      ∀ (position : Nat) (bound : TypeClass) (type : GroundTy), bounds[position]? = some bound →
        types[position]? = some type →
        ofClass coin bound type = true
  | [], _, _, _, _, _, absent, _ => by simp at absent
  | _ :: _, [], _, _, _, _, _, absent => by simp at absent
  | _ :: _, _ :: _, admitted, 0, _, _, boundIs, typeIs => by
    simp only [admitsTypes, Bool.and_eq_true] at admitted
    simp only [List.getElem?_cons_zero, Option.some.injEq] at boundIs typeIs
    subst boundIs typeIs
    exact admitted.1
  | _ :: bounds, _ :: types, admitted, position + 1, bound, type, boundIs, typeIs => by
    simp only [admitsTypes, Bool.and_eq_true] at admitted
    simp only [List.getElem?_cons_succ] at boundIs typeIs
    exact ofClass_of_admitsTypes bounds types admitted.2 position bound type boundIs typeIs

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
    show ofClassForm vocabulary.coinType signature.bound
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
      exact ofClassForm_of_ofClass _ _ _ (ofClass_of_admitsTypes _ _ admitted.1.2 _ bound _
        boundIs (List.getElem?_eq_getElem within))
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

/-- A checked package, in an environment that fits its place at every naturals, is safe at
its own signature. -/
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
  have condition : (vocabulary.holds package.vocabulary && sizes.length == package.naturals &&
      values.length == package.parameters.length) = true := by
    simp [held, sized, counted]
  refine ⟨fun which ended => ?_, fun handler installed => ?_⟩
  · simp [evalPackage, condition] at ended
  · simp only [evalPackage, condition, ite_true, Except.ok.injEq] at installed
    subst installed
    intro operation
    refine ⟨fun member state goodState => ?_, fun member state => ?_⟩
    · obtain ⟨body, found, entry⟩ := body?_of_provides member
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
        have written := signatureScoped.1 type member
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
      have contextReads : ReadsAll I
          (groundAll (sizes ++ operation.naturals)
            (environment.families ++ operation.statics.families) []
            (package.parameters ++ package.state :: operation.declaration.parameters.map
              (Ty.inOperation package.naturals package.families.length)).reverse)
          (values ++ state :: encodeAll I.carrier _ operation.arguments).reverse := by
        simp only [groundAll, List.map_reverse]
        apply ReadsAll.reverse
        rw [List.map_append, List.map_cons]
        apply readsAll_append
        · rwa [List.map_congr_left (fun type member => own type (List.mem_cons_of_mem _ member))]
        · rw [readsAll_cons, own _ List.mem_cons_self, List.map_map, Function.comp_def]
          simp only [read]
          rw [← Ty.evalAll_eq_map]
          exact ⟨goodState, readsAll_encodeAll I _ operation.arguments⟩
      dsimp only [StateT.run_mk]
      rw [found]
      refine safe_bind I (checkBody_safe I _ bindings _ _ (fits_operation I placeFits operation)
        body package.uses [] _ _ _ bodyChecked contextReads) fun value reads => ?_
      simp only [Ty.eval, Ty.evalAll] at reads
      rw [own _ List.mem_cons_self, read] at reads
      obtain ⟨items, rfl, itemsRead⟩ := (reads_tuple I).mp reads
      have length := itemsRead.length_eq
      rcases items with _ | ⟨next, _ | ⟨reply, _ | ⟨extra, rest⟩⟩⟩
      · simp at length
      · simp at length
      · rw [readsAll_cons, readsAll_cons] at itemsRead
        obtain ⟨nextRead, replyRead, -⟩ := itemsRead
        obtain ⟨typedReply, decoded⟩ := Option.isSome_iff_exists.mp replyRead
        dsimp only
        rw [decoded]
        exact safe_map I (mid := fun _ => True)
          (safe_orEnd I (fun which ended => by simp [Demonstrandum.inScope] at ended)
            (fun _ _ => trivial))
          (fun _ _ => nextRead)
      · simp at length
    · dsimp only [StateT.run_mk]
      rw [body?_of_not_provides member]
      rfl

end

end Demonstrandum
