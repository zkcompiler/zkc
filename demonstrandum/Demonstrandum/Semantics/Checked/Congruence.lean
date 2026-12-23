module

public import Demonstrandum.Semantics.Steps
public import Quod.Datum.Check.Code
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Package
import Demonstrandum.Semantics.PackageStep
import Demonstrandum.Semantics.Types.Instantiate

/-!
# Changing the representation of a family in checked code

A loop, a helper and a package can supply the same type with different closures.
Two environments agree when the slots and packages have the same meanings and
the families agree on exactly the argument lists the header specifies. Under this
hypothesis the entire processes agree, even at values where evaluation fails.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- The information in an environment that a header makes visible. -/
structure Environment.Agree (parameters : List FamilySignature)
    (left right : Environment I) : Prop where
  slots : left.slots = right.slots
  packages : left.packages = right.packages
  countLeft : left.families.length = parameters.length
  countRight : right.families.length = parameters.length
  families : ∀ position arity, (parameters.map (·.arity))[position]? = some arity →
    ∀ xs : List Nat, xs.length = arity →
      left.families.getD position (fun _ => .tuple []) xs =
        right.families.getD position (fun _ => .tuple []) xs

variable {left right : Environment I} {place : Place}

private theorem Environment.Agree.static {signature : StaticSignature} {indices : Nat}
    {types : List Ty} (agree : Environment.Agree place.families left right)
    (checked : (signature.families.zip types).all (fun entry =>
      place.scopes (indices + entry.1.arity) entry.2 &&
        entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2) = true)
    (count : types.length = signature.families.length)
    (naturals localIndices givenSizes : List Nat) :
    Statics.Agree signature ⟨givenSizes, types.map (Ty.family naturals left.families localIndices)⟩
      ⟨givenSizes, types.map (Ty.family naturals right.families localIndices)⟩ :=
  Statics.agree_application (place := place) agree.families checked count naturals localIndices givenSizes

/-- Equality of evaluations includes wrong counts, missing values and stops. -/
theorem Environment.Agree.expression (agree : Environment.Agree place.families left right)
    (held : vocabulary.holds place.vocabulary = true)
    {indices : Nat} {context : List Ty} {type : Ty} {expression : Expression}
    (checked : place.checkExpression indices context type expression = .ok ())
    (naturals localIndices : List Nat) (values : List (Val I.carrier)) :
    evalExpression I left naturals localIndices values expression =
      evalExpression I right naturals localIndices values expression := by
  cases expression with
  | function key statics arguments =>
    simp only [Place.checkExpression] at checked
    split at checked
    · cases checked
    rename_i declaration found
    have rules := holds_of_firstRefused _ checked
    have count : statics.families.length = declaration.statics.families.length := by
      simpa using rules (statics.families.length == declaration.statics.families.length,
        .scope "static families") (by simp [Place.staticRules])
    have families := rules ((declaration.statics.families.zip statics.families).all (fun entry =>
      place.scopes (indices + entry.1.arity) entry.2 &&
        entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2),
      .type "static family") (by simp [Place.staticRules])
    have step (sizes : List Nat) (args : List (Val I.carrier)) :
        I.apply key ⟨sizes, statics.families.map (Ty.family naturals left.families localIndices)⟩
          args =
        I.apply key ⟨sizes, statics.families.map (Ty.family naturals right.families localIndices)⟩
          args := by
      have inScope := Vocabulary.functionInScope?_of_holds held found
      by_cases fits : sizes.length = declaration.statics.naturals
      · exact I.apply_congr inScope (by simp [Statics.fits, count, fits])
          (by simp [Statics.fits, count, fits])
          (agree.static families count naturals localIndices sizes) args
      · obtain ⟨meaning, typed⟩ := I.typed?_of_functionInScope? inScope
        simp [Interpretation.apply, typed, FunctionMeaning.call, Statics.fits, fits]
    simp only [evalExpression, step]
  | namedHandle kind statics name =>
    simp only [Place.checkExpression] at checked
    have formed := Vocabulary.wellScoped_of_forms (holds_of_firstRefused _ checked
      (place.scopes indices (.handle kind statics.naturals statics.families), .scope "handle")
      (by simp))
    simp only [Ty.wellScoped, Bool.and_eq_true] at formed
    have same := Ty.evalAll_congr_families place.naturals place.arities indices naturals
      left.families right.families localIndices
      (fun position arity found => agree.families position arity found) statics.families
      formed.2
    rw [Ty.evalAll_eq_map, Ty.evalAll_eq_map] at same
    simp only [evalExpression, same]
  | _ => rfl

/-- Operation nodes see the same types, so they also ask for exactly the same replies. -/
theorem Environment.Agree.operation (agree : Environment.Agree place.families left right)
    {allowed : Interface} {indices : Nat} {context : List Ty} {type : Ty}
    {key : OperationKey} {statics : StaticArgs} {arguments : List Nat}
    (checked : place.checkStatement allowed indices context
      (.op type key statics arguments) = .ok ())
    (naturals localIndices : List Nat) (values : List (Val I.carrier)) :
    evalOperation I left naturals localIndices values key statics arguments =
      evalOperation I right naturals localIndices values key statics arguments := by
  simp only [Place.checkStatement] at checked
  split at checked
  · cases checked
  rename_i declaration found
  have rules := holds_of_firstRefused _ checked
  let signature := declaration.statics.signature
  have count : statics.families.length = signature.families.length := by
    simpa using rules (statics.families.length == signature.families.length,
      .scope "static families") (by simp [Place.staticRules, signature])
  have families := rules ((signature.families.zip statics.families).all (fun entry =>
    place.scopes (indices + entry.1.arity) entry.2 &&
      entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2),
    .type "static family") (by simp [Place.staticRules, signature])
  have same : statics.families.map (·.eval naturals left.families localIndices) =
      statics.families.map (·.eval naturals right.families localIndices) := by
    apply List.ext_getElem
    · simp
    intro i below _
    rw [List.getElem_map, List.getElem_map]
    have within : i < statics.families.length := by simpa using below
    have atType : i < declaration.statics.types.length := by
      rw [count] at within
      simpa [signature, OperationStatics.signature] using within
    have atZero : (signature.families.map (·.arity))[i]? = some 0 := by
      simp [signature, OperationStatics.signature, List.getElem?_eq_getElem atType]
    have pair := (agree.static (signature := signature) families count naturals localIndices []).2
      i 0 atZero [] rfl
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem within,
      Option.map_some, Option.getD_some, Ty.family, List.reverse_nil, List.nil_append] using pair
  simp only [evalOperation, same]

namespace Environment.Agree

mutual

theorem statement (agree : Environment.Agree place.families left right)
    (held : vocabulary.holds place.vocabulary = true) (naturals : List Nat) :
    (code : Statement) → {allowed : Interface} → {indices : Nat} →
    {context : List Ty} → place.checkStatement allowed indices context code = .ok () →
    ∀ localIndices values, evalStatement I left naturals code localIndices values =
      evalStatement I right naturals code localIndices values
  | .compute type expression, _, _, _, checked, localIndices, values => by
    rw [evalStatement_compute, evalStatement_compute]
    exact congrArg orEnd (agree.expression held (type := type) (expression := expression)
      checked naturals localIndices values)
  | .call .., _, _, _, _, _, _ => by
    rw [evalStatement_call, evalStatement_call]
    simp only [callMeaning, agree.slots]
  | .op .., _, _, _, checked, localIndices, values => by
    rw [evalStatement_op, evalStatement_op]
    exact agree.operation checked naturals localIndices values
  | .exit .., _, _, _, _, _, _ => by rw [evalStatement_exit, evalStatement_exit]
  | .branch _ _ _ arms, _, _, _, checked, _, _ => by
    simp only [Place.checkStatement] at checked
    split at checked
    · cases checked
    rw [evalStatement_branch, evalStatement_branch]
    congr 1
    funext position values
    exact arm agree held naturals arms _ checked position _ values
  | .loop _ _ _ _ _ _ inner, _, _, _, checked, _, _ => by
    simp only [Place.checkStatement] at checked
    obtain ⟨⟨⟩, _, checked⟩ := ok_of_bind checked
    split at checked
    · cases checked
    obtain ⟨_, checked, _⟩ := ok_of_bind checked
    rw [evalStatement_loop, evalStatement_loop]
    congr 1
    funext done after carried items
    exact body agree held naturals inner checked _ _
  | .search _ _ _ _ _ _ inner, _, _, _, checked, _, _ => by
    simp only [Place.checkStatement] at checked
    obtain ⟨⟨⟩, _, checked⟩ := ok_of_bind checked
    split at checked
    · cases checked
    obtain ⟨_, checked, _⟩ := ok_of_bind checked
    rw [evalStatement_search, evalStatement_search]
    congr 1
    funext done after carried items
    exact body agree held naturals inner checked _ _
  | .run _ inner _ _ _ _, _, _, _, checked, _, _ => by
    simp only [Place.checkStatement] at checked
    split at checked
    · cases checked
    obtain ⟨⟨⟩, _, checked⟩ := ok_of_bind checked
    obtain ⟨_, checked, _⟩ := ok_of_bind checked
    rw [evalStatement_run, evalStatement_run, body agree held naturals inner checked]
    simp only [runMeaning, agree.packages]
termination_by structural code => code

theorem body (agree : Environment.Agree place.families left right)
    (held : vocabulary.holds place.vocabulary = true) (naturals : List Nat) :
    (code : Body) → {allowed : Interface} → {indices : Nat} →
    {context : List Ty} → {result : Ty} → place.checkBody allowed indices context code = .ok result →
    ∀ localIndices values, evalBody I left naturals code localIndices values =
      evalBody I right naturals code localIndices values
  | .mk code target, _, _, _, _, checked, _, _ => by
    simp only [Place.checkBody] at checked
    rw [evalBody_mk, evalBody_mk]
    exact statements agree held naturals code target checked _ _
termination_by structural code => code

theorem statements (agree : Environment.Agree place.families left right)
    (held : vocabulary.holds place.vocabulary = true) (naturals : List Nat) :
    (code : List Statement) → (target : Nat) → {allowed : Interface} →
    {indices : Nat} → {context : List Ty} → {result : Ty} →
    place.checkStatements allowed indices context code target = .ok result →
    ∀ localIndices values, evalStatements I left naturals code target localIndices values =
      evalStatements I right naturals code target localIndices values
  | [], _, _, _, _, _, _, _, _ => by rw [evalStatements_nil, evalStatements_nil]
  | first :: rest, target, _, _, _, _, checked, _, _ => by
    simp only [Place.checkStatements] at checked
    obtain ⟨⟨⟩, _, checked⟩ := ok_of_bind checked
    obtain ⟨⟨⟩, head, tail⟩ := ok_of_bind checked
    rw [evalStatements_cons, evalStatements_cons, statement agree held naturals first head]
    congr 1
    funext value
    exact statements agree held naturals rest target tail _ _
termination_by structural code => code

theorem arm (agree : Environment.Agree place.families left right)
    (held : vocabulary.holds place.vocabulary = true) (naturals : List Nat) :
    (arms : List Body) → (payloads : List (Option Ty)) → {allowed : Interface} →
    {indices : Nat} → {context : List Ty} → {type : Ty} →
    place.checkArms allowed indices context type arms payloads = .ok () →
    ∀ position localIndices values, evalArm I left naturals arms position localIndices values =
      evalArm I right naturals arms position localIndices values
  | [], _, _, _, _, _, _, _, _, _ => by rw [evalArm_nil, evalArm_nil]
  | _ :: _, [], _, _, _, _, checked, _, _, _ => by simp [Place.checkArms] at checked
  | first :: rest, _ :: payloads, _, _, _, _, checked, position, _, _ => by
    simp only [Place.checkArms] at checked
    obtain ⟨_, head, checked⟩ := ok_of_bind checked
    obtain ⟨⟨⟩, _, tail⟩ := ok_of_bind checked
    cases position with
    | zero =>
      rw [evalArm_zero, evalArm_zero]
      exact body agree held naturals first head _ _
    | succ position =>
      rw [evalArm_succ, evalArm_succ]
      exact arm agree held naturals rest payloads tail position _ _
termination_by structural arms => arms

end

end Environment.Agree

/-- A checked definition has the same meaning on all inputs, including those refused
at the entry point. -/
theorem eval_congr {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ())
    (agree : Environment.Agree definition.families left right) :
    eval I left definition = eval I right definition := by
  funext sizes values
  unfold eval
  split
  · rename_i passed
    have held := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).1
    obtain ⟨_, _, checked⟩ := ok_of_bind checked
    obtain ⟨_, _, checked⟩ := ok_of_bind checked
    obtain ⟨_, bodyChecked, _⟩ := ok_of_bind checked
    exact Environment.Agree.body (place := definition.place statement) agree held sizes _
      bodyChecked _ _
  · rfl

/-- Appending the types of a node preserves agreement at the existing positions.
The new positions receive identical families. -/
theorem Environment.Agree.append {parameters : List FamilySignature}
    (agree : Environment.Agree parameters left right) (extra : List FamilySignature)
    (arguments : List (List Nat → GroundTy)) (count : arguments.length = extra.length) :
    Environment.Agree (parameters ++ extra)
      { left with families := left.families ++ arguments }
      { right with families := right.families ++ arguments } := by
  refine ⟨agree.slots, agree.packages, by simp [agree.countLeft, count],
    by simp [agree.countRight, count], ?_⟩
  intro position arity here xs length
  by_cases before : position < parameters.length
  · have inLeft : position < left.families.length := by rwa [agree.countLeft]
    have inRight : position < right.families.length := by rwa [agree.countRight]
    rw [List.map_append, List.getElem?_append_left (by simpa using before)] at here
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left inLeft,
      List.getElem?_append_left inRight] using agree.families position arity here xs length
  · have afterLeft : left.families.length ≤ position := by
      rw [agree.countLeft]
      exact Nat.le_of_not_gt before
    have afterRight : right.families.length ≤ position := by
      rw [agree.countRight]
      exact Nat.le_of_not_gt before
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right afterLeft,
      List.getElem?_append_right afterRight, agree.countLeft, agree.countRight]

/-- Agreement also preserves every installed handler, through all subsequent operations
and states, including the operations the package passes on. -/
theorem evalPackage_congr {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ())
    (agree : Environment.Agree package.families left right) :
    evalPackage I left package = evalPackage I right package := by
  funext sizes values
  unfold evalPackage
  split
  · rename_i passed
    have held := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).1
    congr 2
    funext operation state
    have run := tableStep_map (I := I) (holds := fun kind => (package.held? kind).isSome)
      (body? := package.body? operation.declaration.key) id
      (run := operationBody I right sizes values operation)
      (changed := operationBody I left sizes values operation) (fun body found => ?_)
      operation state
    · rw [Option.map_id] at run
      exact run
    · have provides : operation.declaration.key ∈ package.operations.map (·.1) := by
        by_contra absent
        exact nomatch found.symm.trans (body?_of_not_provides absent)
      obtain ⟨other, here, entry⟩ := body?_of_provides provides
      cases Option.some.inj (here.symm.trans found)
      obtain ⟨declaration, declared, bodyChecked⟩ :=
        checkBody_of_checkOperation (checkOperation_of_check checked _ entry)
      have admitted := operation.admitted
      simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
      have same : declaration = operation.declaration := by
        have inWhole := Vocabulary.operationInScope?_of_holds held declared
        rw [admitted.1.1.1] at inWhole
        exact (Option.some.inj inWhole).symm
      subst declaration
      have counted : operation.statics.families.length =
          operation.declaration.statics.signature.families.length := by
        simpa [Operation.statics, Statics.ofTypes, OperationStatics.signature] using
          length_of_admitsTypes _ _ admitted.1.2
      have extended := agree.append _ _ counted
      have equal := Environment.Agree.body (place := package.place operation.declaration statement)
        extended held (sizes ++ operation.naturals) body bodyChecked
      funext scope
      exact equal [] _
  · rfl

/-! ## Substitution of fillings in code in hand -/

/-- Replace the fillers and the leading sizes of each slot independently.
Agreement is in order, before the caller supplies the remaining naturals. -/
theorem meanings_congr (I : Interpretation vocabulary) (own : List Nat)
    {first second : List (Resolved × List Size)}
    (same : List.Forall₂ (fun x y => meaning I x.1 = meaning I y.1 ∧
      x.2.mapM (sized own []) = y.2.mapM (sized own [])) first second) :
    meanings I own first = meanings I own second := by
  induction same with
  | nil => rfl
  | @cons x y _ _ pair _ rest =>
    obtain ⟨code, leading⟩ := x
    obtain ⟨other, sizes⟩ := y
    obtain ⟨equal, same⟩ := pair
    dsimp only at equal same
    simp only [meanings_cons, equal, same, rest]

/-- The corresponding replacement for packages, including failed installations. -/
theorem packageMeanings_congr (I : Interpretation vocabulary) (own : List Nat)
    {first second : List (ResolvedPackage × List Size)}
    (same : List.Forall₂ (fun x y => packageMeaning I x.1 = packageMeaning I y.1 ∧
      x.2.mapM (sized own []) = y.2.mapM (sized own [])) first second) :
    packageMeanings I own first = packageMeanings I own second := by
  induction same with
  | nil => rfl
  | @cons x y _ _ pair _ rest =>
    obtain ⟨code, leading⟩ := x
    obtain ⟨other, sizes⟩ := y
    obtain ⟨equal, same⟩ := pair
    dsimp only at equal same
    simp only [packageMeanings_cons, equal, same, rest]

variable {own : Nat} {families others : List Ty}
  {bindings otherBindings : List (List OperationKey)}
  {slots otherSlots : List (Resolved × List Size)}
  {packages otherPackages : List (ResolvedPackage × List Size)}

/-- When the families stay in place, a replacement can be justified slot by slot.
The sizes on each edge need only agree at the caller's leading naturals. -/
theorem Environment.Agree.of_fillings {parameters : List FamilySignature} {ns : List Nat}
    (count : families.length = parameters.length)
    (definitions : List.Forall₂ (fun x y => meaning I x.1 = meaning I y.1 ∧
      x.2.mapM (sized ns []) = y.2.mapM (sized ns [])) slots otherSlots)
    (handlers : List.Forall₂ (fun x y => packageMeaning I x.1 = packageMeaning I y.1 ∧
      x.2.mapM (sized ns []) = y.2.mapM (sized ns [])) packages otherPackages) :
    Environment.Agree (I := I) parameters
      ⟨families.map (Ty.family ns [] []), meanings I ns slots, packageMeanings I ns packages⟩
      ⟨families.map (Ty.family ns [] []), meanings I ns otherSlots,
        packageMeanings I ns otherPackages⟩ :=
  ⟨meanings_congr I ns definitions, packageMeanings_congr I ns handlers,
    (List.length_map _).trans count, (List.length_map _).trans count, fun _ _ _ _ _ => rfl⟩

/-- A checked definition gives the same process under agreeing fillings.
The premise only concerns the instance's own naturals. Interface permissions
are separate checks on each instance. -/
theorem meaning_congr (I : Interpretation vocabulary) {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ())
    (agree : ∀ ns : List Nat, ns.length = own → Environment.Agree (I := I) definition.families
      ⟨families.map (Ty.family ns [] []), meanings I ns slots, packageMeanings I ns packages⟩
      ⟨others.map (Ty.family ns [] []), meanings I ns otherSlots,
        packageMeanings I ns otherPackages⟩) :
    meaning I (.mk definition own families bindings slots packages) =
      meaning I (.mk definition own others otherBindings otherSlots otherPackages) := by
  funext givenSizes arguments
  rw [meaning_mk, meaning_mk]
  split
  · rename_i enough
    rw [eval_congr checked (agree _ (by rw [List.length_take, Nat.min_eq_left enough]))]
  · rfl

/-- A checked package gives the same handler under agreeing fillings. -/
theorem packageMeaning_congr (I : Interpretation vocabulary) {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ())
    (agree : ∀ ns : List Nat, ns.length = own → Environment.Agree (I := I) package.families
      ⟨families.map (Ty.family ns [] []), meanings I ns slots, packageMeanings I ns packages⟩
      ⟨others.map (Ty.family ns [] []), meanings I ns otherSlots,
        packageMeanings I ns otherPackages⟩) :
    packageMeaning I (.mk package own families bindings slots packages) =
      packageMeaning I (.mk package own others otherBindings otherSlots otherPackages) := by
  funext givenSizes arguments
  rw [packageMeaning_mk, packageMeaning_mk]
  split
  · rename_i enough
    rw [evalPackage_congr checked (agree _ (by rw [List.length_take, Nat.min_eq_left enough]))]
  · rfl

end

end Demonstrandum
