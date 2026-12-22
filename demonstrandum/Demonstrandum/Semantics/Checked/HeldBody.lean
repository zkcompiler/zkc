module

public import Demonstrandum.Semantics.Checked.HeldProcesses
public import Demonstrandum.Semantics.Checked.HeldApart
import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Steps

/-!
# Checked code keeps to permitted names

For every predicate of permitted names that permits those of the kinds beyond some, checked code
that serves none of these without holding it asks and gives permitted names only (`keepsBody`), and
so do a checked definition and a checked package in an environment that does (`keepsDef`,
`keepsPackage`).

The induction goes with the one of safety, since it is the types that say that a result of a run
holds no handle of a held kind. Under a package that holds a kind the predicate is wider by the
names of the kind, and at each way out of the run a rule of the check says that no handle of the
kind goes with the value: at an operation, that it passes the package
(`Quod.Datum.Vocabulary.passes`); at the result, its type (`Quod.Datum.Place.keepsHandles`).
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## A run -/

section

variable {I} {place : Place} {bindings : List (List OperationKey)} {environment : Environment I}
  {naturals : List Nat} (fits : Fits I place bindings environment naturals)

include fits

theorem wellBound_of_fits : WellBound place environment := ⟨fits.holds, fits.count, fits.classes⟩

/-- A family of a place that is data is data at every list of arguments. -/
theorem dataFamilies_of_fits (position : Nat)
    (isData : ((place.classes position).map (·.isData)).getD false = true) (arguments : List Nat) :
    GroundTy.isData (environment.families.getD position (fun _ => .tuple []) arguments) = true := by
  cases found : place.families[position]? with
  | none => simp [Place.classes, found] at isData
  | some signature =>
    simp only [Place.classes, found, Option.map_some, Option.getD_some] at isData
    exact boundData isData (fits.classes position signature found arguments)

/-- Where a run keeps the handles of the held kinds, no value in scope holds one, and no value of
the result's type does. -/
theorem outside_of_keepsHandles {holds : List Key} {indices : List Nat} {context : List Ty}
    {result : Ty} (keeps : place.keepsHandles holds context result = true) :
    (∀ values, ReadsAll I (groundAll naturals environment.families indices context) values →
      Knows (outside holds) values) ∧
    ∀ value, Reads I (result.eval naturals environment.families indices) value →
      Known (outside holds) value := by
  simp only [Place.keepsHandles, Bool.or_eq_true, List.isEmpty_iff, List.all_cons,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at keeps
  rcases keeps with rfl | ⟨resultFree, contextFree⟩
  · exact ⟨fun values _ => knows_all (fun _ _ => List.not_mem_nil) values,
      fun value _ => known_all (fun _ _ => List.not_mem_nil) value⟩
  · refine ⟨fun values reads => ?_, fun value reads =>
      known_of_type holds _ naturals environment.families (dataFamilies_of_fits fits) result indices
        value resultFree reads⟩
    refine knows_of_types holds _ naturals environment.families (dataFamilies_of_fits fits) context
      indices values ?_ (by rwa [Ty.evalAll_eq_map])
    clear reads
    induction context with
    | nil => rfl
    | cons type rest after =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
        at contextFree
      rw [Ty.mayHoldAny, Bool.or_eq_false_iff]
      exact ⟨contextFree.1, after contextFree.2⟩

end

/-! ## The induction over the code -/

section

variable {I} {kinds : List Key} {place : Place} {bindings : List (List OperationKey)}
  {environment : Environment I} {naturals : List Nat}
  (fits : Fits I place bindings environment naturals)
  (keeping : Keeping I kinds place bindings environment)

include fits keeping

/-- An expression gives permitted names only: a handle that it makes is of the kind that the place
provides, which is none of the kinds. -/
theorem keepsExpression {P : OracleLabel → Nat → Prop} (free : OpenBeyond kinds P)
    {indices : List Nat} {context : List Ty} {values : List (Val I.carrier)} {type : Ty}
    {expression : Expression} {value : Val I.carrier}
    (checked : place.checkExpression indices.length context type expression = .ok ())
    (known : Knows P values)
    (ran : evalExpression I environment naturals indices values expression = .ok value) :
    Known P value := by
  by_cases makes : expression.makesHandle = true
  · cases expression with
    | namedHandle kind statics name =>
      simp only [Place.checkExpression] at checked
      have provided := holds_of_firstRefused _ checked _ List.mem_cons_self
      simp only [beq_iff_eq] at provided
      rw [evalExpression] at ran
      obtain ⟨sizes, -, ran⟩ := ok_of_bind ran
      split at ran
      · cases ran
        exact free _ _ (keeping.provides kind provided)
      · cases ran
    | _ => cases makes
  · exact Demonstrandum.Provenance.expression (wellBound_of_fits fits) checked
      (Bool.eq_false_iff.mpr makes) known ran

/-- A run keeps to permitted names where its body keeps to the names permitted beside those of the
kinds that the package holds. -/
theorem keepsRun {P : OracleLabel → Nat → Prop} (free : OpenBeyond kinds P) {allowed : Interface}
    {indices : List Nat} {context : List Ty} {values : List (Val I.carrier)} {type : Ty}
    {body : Body} {package : Nat} {sizes : List Size} {arguments : List Nat} {state : Nat}
    (checked : place.checkStatement allowed indices.length context
      (.run type body package sizes arguments state) = .ok ())
    (apart : (place.packages[package]?).all (·.servesApart kinds) = true)
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (known : Knows P values)
    (inner : ∀ P, OpenBeyond kinds P → ∀ within result,
      place.checkBody within indices.length context body = .ok result → Knows P values →
        Complies P (Known P) (evalBody I environment naturals body indices values)) :
    Complies P (Known P)
      (evalStatement I environment naturals (.run type body package sizes arguments state)
        indices values) := by
  obtain ⟨signature, install, found, start, result, signatureAt, installAt, -, count, foundAt,
    parametersRead, startAt, startReads, bodyChecked, keeps, -, -, meant⟩ := run_at I place bindings
      environment naturals fits allowed indices context values type body package sizes arguments
      state checked typed
  obtain ⟨other, otherAt, installSafe⟩ := forall₂_getElem? fits.packages signatureAt
  cases Option.some.inj (otherAt.symm.trans installAt)
  obtain ⟨other, otherAt, installKeeps⟩ := forall₂_getElem? keeping.packages signatureAt
  cases Option.some.inj (otherAt.symm.trans installAt)
  rw [signatureAt] at apart
  obtain ⟨queried, installKeeps⟩ := installKeeps apart
  rw [meant]
  cases installed : install (sizes.map (·.eval naturals indices)) found with
  | error which => exact .exit
  | ok handler =>
    obtain ⟨_, _, answers⟩ := (installSafe _ found count parametersRead).2 handler installed
    obtain ⟨goodTable, empty, kept⟩ := installKeeps P free _ found count parametersRead
      (known.atPositions foundAt) handler installed
    have safe := checkBody_safe I place bindings environment naturals fits body _ indices context
      values result bodyChecked typed
    have complies := (inner _ (free.beside signature.holds) _ result bodyChecked
      (known.wider fun _ _ => Or.inr)).with_safe safe
    refine (complies.underHolder (P := P) fits.holds kept
      (fun operation => (answers operation).2)
      (fun key member past => passes_of_under keeping.honors queried member past) safe
      (start, []) ⟨startReads, known.part startAt, empty⟩).map ?_
    rintro ⟨value, last⟩ ⟨⟨reads, held⟩, -, lastKnown, -⟩
    exact ⟨held.of_beside ((outside_of_keepsHandles fits keeps).2 value reads), lastKnown, trivial⟩

end

section

variable {I} {kinds : List Key} {place : Place} {bindings : List (List OperationKey)}
  {environment : Environment I} {naturals : List Nat}

mutual

/-- A checked statement keeps to permitted names, for every predicate that permits the names of the
kinds beyond `kinds`, where every package that it runs a body under holds those of `kinds` that it
serves. -/
theorem keepsStatement (fits : Fits I place bindings environment naturals)
    (keeping : Keeping I kinds place bindings environment) : (statement : Statement) → ∀ P,
        OpenBeyond kinds P →
    ∀ (allowed : Interface) (indices : List Nat) (context : List Ty)
        (values : List (Val I.carrier)),
    place.checkStatement allowed indices.length context statement = .ok () →
    statement.servesApart place.packages kinds = true →
    ReadsAll I (groundAll naturals environment.families indices context) values → Knows P values →
    Complies P (Known P) (evalStatement I environment naturals statement indices values)
  | .compute _ value, _, free, _, _, _, _, checked, _, _, known => by
    rw [evalStatement_compute]
    exact .orEnd fun _ ran => keepsExpression fits keeping free
      (by simpa only [Place.checkStatement] using checked) known ran
  | .call type slot sizes arguments, P, free, allowed, indices, context, values, checked, _, typed,
      known => by
    obtain ⟨signature, callee, found, present, filled, -, count, foundAt, reads, -, meant⟩ :=
      call_at I place bindings environment naturals fits allowed indices context values type slot
        sizes arguments checked typed
    obtain ⟨other, otherAt, keeps⟩ := forall₂_getElem? keeping.slots present
    cases Option.some.inj (otherAt.symm.trans filled)
    rw [meant]
    exact keeps P free _ found count reads (known.atPositions foundAt)
  | .op .., _, _, _, _, _, _, _, _, _, known => by
    rw [evalStatement_op]
    exact Demonstrandum.Provenance.operation known
  | .exit _, _, _, _, _, _, _, _, _, _, _ => by
    rw [evalStatement_exit]
    exact .exit
  | .branch type form subject arms, P, free, allowed, indices, context, values, checked, apart,
      typed, known =>
    (branch_holds I (names I P) place environment naturals allowed indices context values type form
      subject arms checked typed known fun payloads position payload held present values reads
          known =>
        (keepsArms fits keeping arms P free allowed indices context type payloads position payload
            held
          (by simpa only [Statement.servesApart] using apart) present values reads known).with_safe
          (checkArms_safe I place bindings environment naturals fits arms allowed indices context
            type payloads position payload held present values reads)).mono fun _ good => good.2
  | .loop type bound state initial over item body, P, free, allowed, indices, context, values,
      checked, apart, typed, known =>
    (loop_holds I (names I P) place bindings environment naturals fits allowed indices context
      values type bound state initial over item body checked typed known
      fun items _ done after carried itemValues found held reads known =>
        (keepsBody fits keeping body P free allowed (done :: after :: indices) _ _ found held
          (by simpa only [Statement.servesApart] using apart) reads known).with_safe
          (checkBody_safe I place bindings environment naturals fits body allowed
            (done :: after :: indices) _ _ found held reads)).mono fun _ good => good.2
  | .search type bound state initial over result body, P, free, allowed, indices, context, values,
      checked, apart, typed, known =>
    (search_holds I (names I P) place bindings environment naturals fits allowed indices context
      values type bound state initial over result body checked typed known
      fun items _ done after carried itemValues found held reads known =>
        (keepsBody fits keeping body P free allowed (done :: after :: indices) _ _ found held
          (by simpa only [Statement.servesApart] using apart) reads known).with_safe
          (checkBody_safe I place bindings environment naturals fits body allowed
            (done :: after :: indices) _ _ found held reads)).mono fun _ good => good.2
  | .run type body package sizes arguments state, P, free, allowed, indices, context, values,
      checked, apart, typed, known => by
    rw [Statement.servesApart, Bool.and_eq_true] at apart
    exact keepsRun fits keeping free checked apart.1 typed known
      fun P free within result held known =>
        keepsBody fits keeping body P free within indices context values result held apart.2 typed
            known
termination_by structural statement => statement

/-- A checked body keeps to permitted names, as `keepsStatement` says of a statement. -/
theorem keepsBody (fits : Fits I place bindings environment naturals)
    (keeping : Keeping I kinds place bindings environment) : (body : Body) → ∀ P,
        OpenBeyond kinds P →
    ∀ (allowed : Interface) (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
      (found : Ty),
    place.checkBody allowed indices.length context body = .ok found →
    body.servesApart place.packages kinds = true →
    ReadsAll I (groundAll naturals environment.families indices context) values → Knows P values →
    Complies P (Known P) (evalBody I environment naturals body indices values)
  | .mk statements result, P, free, allowed, indices, context, values, found, checked, apart, typed,
      known => by
    rw [evalBody_mk]
    exact keepsStatements fits keeping statements result P free allowed indices context values found
      (by simpa only [Place.checkBody] using checked) (by simpa only [Body.servesApart] using apart)
      typed known
termination_by structural body => body

/-- Checked statements in order keep to permitted names. -/
theorem keepsStatements (fits : Fits I place bindings environment naturals)
    (keeping : Keeping I kinds place bindings environment) : (statements : List Statement) →
        (result : Nat) → ∀ P,
    OpenBeyond kinds P →
    ∀ (allowed : Interface) (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
      (found : Ty),
    place.checkStatements allowed indices.length context statements result = .ok found →
    Statement.servesApartAll place.packages kinds statements = true →
    ReadsAll I (groundAll naturals environment.families indices context) values → Knows P values →
    Complies P (Known P) (evalStatements I environment naturals statements result indices values)
  | [], _, _, _, _, _, _, _, _, _, _, _, known => by
    rw [evalStatements_nil]
    exact .orEnd fun _ found => known.part (some_of_inScope found)
  | statement :: rest, result, P, free, allowed, indices, context, values, found, checked, apart,
      typed, known => by
    have others := fun (value : Val I.carrier) held reads valueKnown =>
      keepsStatements fits keeping rest result P free allowed indices (statement.type :: context)
        (value :: values) found held (Bool.and_eq_true_iff.mp
          (by simpa only [Statement.servesApartAll] using apart)).2 reads valueKnown
    have first := fun held => keepsStatement fits keeping statement P free allowed indices context
        values held
      (Bool.and_eq_true_iff.mp (by simpa only [Statement.servesApartAll] using apart)).1 typed known
    simp only [Place.checkStatements] at checked
    obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
    obtain ⟨⟨⟩, statementChecked, restChecked⟩ := ok_of_bind checked
    rw [evalStatements_cons]
    exact ((first statementChecked).with_safe (checkStatement_safe I place bindings environment
      naturals fits statement allowed indices context values statementChecked typed)).bind
        fun value good => others value restChecked ((readsAll_cons I).mpr ⟨good.1, typed⟩)
          ⟨good.2, known⟩
termination_by structural statements => statements

/-- The checked arms of a branch keep to permitted names. -/
theorem keepsArms (fits : Fits I place bindings environment naturals)
    (keeping : Keeping I kinds place bindings environment) : (arms : List Body) → ∀ P,
        OpenBeyond kinds P →
    ∀ (allowed : Interface) (indices : List Nat) (context : List Ty) (type : Ty)
      (payloads : List (Option Ty)) (position : Nat) (payload : Option Ty),
    place.checkArms allowed indices.length context type arms payloads = .ok () →
    Body.servesApartAll place.packages kinds arms = true →
    payloads[position]? = some payload → ∀ values : List (Val I.carrier),
    ReadsAll I (groundAll naturals environment.families indices (payload.toList ++ context))
      values → Knows P values →
    Complies P (Known P) (evalArm I environment naturals arms position indices values)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    rw [evalArm_nil]
    exact .exit
  | arm :: rest, P, free, allowed, indices, context, type, payloads, position, payload, checked,
      apart, present, values, typed, known => by
    have here := fun found held => keepsBody fits keeping arm P free allowed indices
      (payload.toList ++ context) values found held
      (Bool.and_eq_true_iff.mp (by simpa only [Body.servesApartAll] using apart)).1 typed known
    have later := fun tail position held present =>
      keepsArms fits keeping rest P free allowed indices context type tail position payload held
        (Bool.and_eq_true_iff.mp (by simpa only [Body.servesApartAll] using apart)).2 present values
        typed known
    cases payloads with
    | nil => simp at present
    | cons first others =>
      simp only [Place.checkArms] at checked
      obtain ⟨found, bodyChecked, checked⟩ := ok_of_bind checked
      obtain ⟨⟨⟩, -, restChecked⟩ := ok_of_bind checked
      cases position with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at present
        subst present
        rw [evalArm_zero]
        exact here _ bodyChecked
      | succ position =>
        rw [evalArm_succ]
        exact later others position restChecked (by simpa using present)
termination_by structural arms => arms

end

/-- **The meaning of a checked definition keeps to permitted names**, in an environment that keeps
to them, where every package of the definition holds those of the kinds that it serves. -/
theorem keepsDef {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ())
    (fits : Fits I (definition.place statement) bindings environment naturals)
    (keeping : Keeping I kinds (definition.place statement) bindings environment)
    (apart : ∀ signature ∈ definition.packages, signature.servesApart kinds = true)
    {P : OracleLabel → Nat → Prop} (free : OpenBeyond kinds P) {values : List (Val I.carrier)}
    (typed : ReadsAll I
      (groundAll naturals environment.families [] definition.signature.parameters) values)
    (known : Knows P values) :
    Complies P (Known P) (eval I environment definition naturals values) := by
  obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
  obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
  obtain ⟨result, bodyChecked, -⟩ := ok_of_bind checked
  unfold eval
  split
  · exact keepsBody (place := definition.place statement) fits keeping definition.body P free
        definition.signature.interface [] _
      values.reverse result bodyChecked (body_servesApart apart _)
      (by simpa [groundAll, List.map_reverse] using typed.reverse I) known.mirror
  · exact .exit

end

/-! ## A package -/

section

variable {I} {kinds : List Key}

/-- What keeps to permitted names at a slot's signature written over some families does so at the
families followed by others. -/
theorem keepsSlot_append_families {families extra : List (List Nat → GroundTy)} {arities : List Nat}
    (count : families.length = arities.length) {signature : Signature}
    (written : (signature.result :: signature.parameters).all
      (·.wellScoped signature.naturals arities 0) = true)
    {callee : Meaning I} (keeps : KeepsSlot I kinds families signature callee) :
    KeepsSlot I kinds (families ++ extra) signature callee := by
  intro P free sizes values sized typed
  rw [groundAll, List.map_congr_left fun type inside =>
    Ty.eval_append_families signature.naturals arities 0 sizes families extra [] count type
      (List.all_eq_true.mp written type (List.mem_cons_of_mem _ inside))] at typed
  exact keeps P free sizes values sized typed

/-- `keepsSlot_append_families`, of a package's signature. -/
theorem keepsPackage_append_families {families extra : List (List Nat → GroundTy)}
    {arities : List Nat} (count : families.length = arities.length) {signature : PackageSignature}
    (written : (signature.state :: signature.parameters).all
      (·.wellScoped signature.naturals arities 0) = true)
    {install : PackageMeaning I} (keeps : KeepsPackage I kinds families signature install) :
    KeepsPackage I kinds (families ++ extra) signature install := by
  have same : ∀ sizes, ∀ type ∈ signature.state :: signature.parameters,
      type.eval sizes (families ++ extra) [] = type.eval sizes families [] :=
    fun sizes type inside => Ty.eval_append_families signature.naturals arities 0 sizes
      families extra [] count type (List.all_eq_true.mp written type inside)
  refine ⟨keeps.1, fun P free sizes values sized typed => ?_⟩
  rw [groundAll, List.map_congr_left fun type inside =>
    same sizes type (List.mem_cons_of_mem _ inside)] at typed
  rw [same sizes _ List.mem_cons_self]
  exact keeps.2 P free sizes values sized typed

/-- An environment that keeps to permitted names for the place of a package does so for the place of
the body of an operation, whatever kind the place is said to provide that is none of `kinds`. -/
theorem keeping_operation {package : Package} {statement : Bool}
    {bindings : List (List OperationKey)} {environment : Environment I} {sizes : List Nat}
    (fits : Fits I (packagePlace package statement) bindings environment sizes)
    (keeping : Keeping I kinds (packagePlace package statement) bindings environment)
    (operation : Operation I) (provides : Option Key)
    (provided : ∀ kind, provides = some kind → kind ∉ kinds) :
    Keeping I kinds { package.place operation.declaration statement with provides := provides }
      bindings
      { environment with families := environment.families ++ operation.statics.families } := by
  have count : environment.families.length = (packagePlace package statement).arities.length := by
    simp only [Place.arities, List.length_map]
    exact fits.count
  exact ⟨provided, keeping.honors,
    ((List.forall₂_and_left _ _).mpr ⟨fits.slotsScoped, keeping.slots⟩).imp
      fun _ _ both => keepsSlot_append_families count both.1 both.2,
    ((List.forall₂_and_left _ _).mpr ⟨fits.packagesScoped, keeping.packages⟩).imp
      fun _ _ both apart => keepsPackage_append_families count both.1 (both.2 apart)⟩

/-- A kind is held by a package exactly where its signature says so. -/
theorem held?_isSome {package : Package} {kind : Key} :
    (package.held? kind).isSome = true ↔ kind ∈ package.signature.holds := by
  simp only [Package.held?, Option.isSome_map, List.find?_isSome, Package.signature, List.mem_map,
    decide_eq_true_eq]

/-- A checked package that holds a kind has a body for the query of each kind that it holds, and
provides no operation that takes a handle of one but at a query. -/
theorem heldRules_of_check {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) :
    (∀ kind ∈ package.signature.holds, .ofKind kind .query ∈ package.signature.provides) ∧
      (package.holds ≠ [] → ∀ key ∈ package.signature.provides,
        package.vocabulary.takesNone package.signature.holds key = true) := by
  have rules : ∀ rule ∈ package.heldRules, rule.1 = true := by
    obtain ⟨_, -, passed⟩ := ok_of_bind checked
    obtain ⟨_, rules, -⟩ := ok_of_bind passed
    exact fun rule member => holds_of_firstRefused _ rules rule
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))
  unfold Package.heldRules at rules
  constructor
  · intro kind member
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    have some : package.holds ≠ [] := fun none => by rw [none] at inside; cases inside
    simp only [List.isEmpty_iff, some, ↓reduceIte] at rules
    exact List.contains_iff_mem.mp
      (List.all_eq_true.mp (rules _ (List.mem_append_left _ (.tail _ (.head _)))) entry inside)
  · intro some key member
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    simp only [List.isEmpty_iff, some, ↓reduceIte] at rules
    exact List.all_eq_true.mp (rules _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))) entry
        inside

/-- **A checked package keeps to permitted names**, in an environment that keeps to them, where it
and every package of its header hold those of the kinds that they serve. -/
theorem keepsPackage {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) {bindings : List (List OperationKey)}
    {environment : Environment I}
    (fits : ∀ naturals, naturals.length = package.naturals →
      Fits I (packagePlace package statement) bindings environment naturals)
    (keeping : Keeping I kinds (packagePlace package statement) bindings environment)
    (own : package.signature.servesApart kinds = true)
    (apart : ∀ signature ∈ package.packages, signature.servesApart kinds = true) :
    KeepsPackage I kinds environment.families package.signature
      (evalPackage I environment package) := by
  refine ⟨(heldRules_of_check checked).1, fun P free sizes values sized typed known handler
    installed => ⟨fun table => goodTable I package sizes environment.families table ∧
      ∀ entry ∈ table, Known P entry.2, ⟨goodTable_nil I package sizes _,
        fun _ absent => (nomatch absent)⟩, fun operation member arguments state good => ?_⟩⟩
  have placeFits := fits sizes sized
  have provided : ∀ kind, (package.shape operation.declaration).provides = some kind →
      kind ∉ kinds := by
    intro kind shaped inside
    by_cases unheld : ∀ kind, operation.declaration.key.kind? = some kind →
        package.held? kind = none
    · rw [Package.shape_unheld unheld] at shaped
      have here := List.all_eq_true.mp own _ member
      cases key : operation.declaration.key with
      | declared => rw [key] at shaped; cases shaped
      | ofKind other action =>
        have same : other = kind := by rw [key] at shaped; exact Option.some.inj shaped
        subst same
        rw [key] at here
        have held := held?_isSome.mpr (by simpa [inside] using here)
        rw [unheld other (by rw [key]; rfl)] at held
        cases held
    · simp only [not_forall] at unheld
      obtain ⟨other, ofKind, isHeld⟩ := unheld
      obtain ⟨type, here⟩ := Option.ne_none_iff_exists'.mp isHeld
      cases key : operation.declaration.key with
      | declared => rw [key] at ofKind; cases ofKind
      | ofKind found action =>
        have same : found = other := by rw [key] at ofKind; exact Option.some.inj ofKind
        subst same
        by_cases query : action = .query
        · subst query; rw [Package.shape_query key here] at shaped; cases shaped
        · rw [Package.shape_maker key query here] at shaped; cases shaped
  refine (evalPackage_step I (names I P) (fun α good which _ =>
      Complies.exit (I := I) (P := P) (α := α) (post := good) (e := which))
    (P := P) (W := beside package.signature.holds P) (fun _ _ => Or.inr) package statement checked
    bindings environment sizes values placeFits typed known handler installed operation member
    (fun kind _ held label name same => Or.inl (same ▸ held?_isSome.mp held)) ?_ ?_ state good.1
    good.2.1 good.2.2.1 good.2.2.2).mono fun _ kept => ⟨kept.1, kept.2.1.1, kept.2.1.2, kept.2.2⟩
  · intro unheld
    by_cases none : package.holds = []
    · rw [Package.signature, none] at arguments
      exact arguments.of_beside_nil
    · refine arguments.of_beside (Operation.arguments_apart operation placeFits.holds ?_)
      have takes := (heldRules_of_check checked).2 none _ member
      simp only [Vocabulary.passes, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
      refine ⟨?_, takes⟩
      cases ofKind : operation.declaration.key.kind? with
      | none => rfl
      | some kind =>
        simp only [Option.any_some, List.contains_eq_mem, decide_eq_false_iff_not]
        intro inside
        have held := held?_isSome.mpr inside
        rw [unheld kind ofKind] at held
        cases held
  · intro body scope context found _ passes reads known
    have opFits := fits_operation I placeFits operation
    exact (keepsBody opFits (keeping_operation placeFits keeping operation _ provided) body P free
      package.uses [] context scope found passes (body_servesApart apart _) reads known).with_safe
      (checkBody_safe I _ bindings _ _ opFits body package.uses [] context scope found passes reads)

end

end

end Demonstrandum.Provenance
