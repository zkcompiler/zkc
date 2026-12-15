module

import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Checked.HandleProcesses
public import Demonstrandum.Semantics.Checked.Package

/-!
# Handle provenance for checked code

Checked code cannot invent a handle. The predicate may describe a fixed
interval of a message table. It need not describe all well-typed values.
The proof covers arbitrary arguments satisfying the predicate, including
unsuccessful executions.

Only the body of a package's operation of a kind may make a handle of that kind from a name.
A place that provides no kind refuses the expression by the check, so a body checked there
makes none (`checkBody_makesNoHandle`), and a checked package that provides no operation of a
kind makes none (`makesNoHandle_of_check`). Checked code in hand holds no package that makes
one (`Quod.Datum.ResolvedPackage.checked`), so the law below needs no hypothesis beyond the
check. What a package that makes handles owes, for the code under it to comply, is
`Provenance.Owes`.
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/- A place that provides no kind refuses the expression that makes a handle, so a body checked
there makes none. -/
section

variable {place : Place}

theorem checkExpression_makesNoHandle (providesNone : place.provides = none) {n : Nat}
    {ctx : List Ty} {t : Ty} {e : Expression} (check : place.checkExpression n ctx t e = .ok ()) :
    e.makesHandle = false := by
  cases e with
  | namedHandle kind statics name =>
    simp only [Place.checkExpression, providesNone] at check
    have refused := holds_of_firstRefused _ check _ List.mem_cons_self
    simp at refused
  | _ => rfl

mutual
theorem checkStatement_makesNoHandle (providesNone : place.provides = none) {allow : Interface}
    {n : Nat} {ctx : List Ty} : (a : Statement) → place.checkStatement allow n ctx a = .ok () →
      a.makesNoHandle = true
  | .compute _ e, check => by
    rw [Place.checkStatement] at check
    simp only [Statement.makesNoHandle, checkExpression_makesNoHandle providesNone check,
      Bool.not_false]
  | .call .., _ | .op .., _ | .exit _, _ => by simp only [Statement.makesNoHandle]
  | .branch _ _ _ arms, check => by
    rw [Place.checkStatement] at check
    split at check
    · cases check
    rw [Statement.makesNoHandle]
    exact checkArms_makesNoHandle providesNone arms check
  | .loop _ _ _ _ _ _ body, check => by
    rw [Place.checkStatement] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    split at check
    · cases check
    obtain ⟨_, part, _⟩ := ok_of_bind check
    rw [Statement.makesNoHandle]
    exact checkBody_makesNoHandle providesNone body part
  | .search _ _ _ _ _ _ body, check => by
    rw [Place.checkStatement] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    split at check
    · cases check
    obtain ⟨_, part, _⟩ := ok_of_bind check
    rw [Statement.makesNoHandle]
    exact checkBody_makesNoHandle providesNone body part
  | .run _ body .., check => by
    rw [Place.checkStatement] at check
    split at check
    · cases check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    obtain ⟨_, part, _⟩ := ok_of_bind check
    rw [Statement.makesNoHandle]
    exact checkBody_makesNoHandle providesNone body part
termination_by structural a => a

theorem checkBody_makesNoHandle (providesNone : place.provides = none) {allow : Interface}
    {n : Nat} {ctx : List Ty} {t : Ty} : (b : Body) → place.checkBody allow n ctx b = .ok t →
      b.makesNoHandle = true
  | .mk xs j, check => by
    rw [Place.checkBody] at check
    rw [Body.makesNoHandle]
    exact checkStatements_makesNoHandle providesNone xs j check
termination_by structural b => b

theorem checkStatements_makesNoHandle (providesNone : place.provides = none) {allow : Interface}
    {n : Nat} {ctx : List Ty} {t : Ty} : (xs : List Statement) → (j : Nat) →
      place.checkStatements allow n ctx xs j = .ok t → Statement.makesNoHandleAll xs = true
  | [], _, _ => rfl
  | a :: xs, j, check => by
    rw [Place.checkStatements] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    obtain ⟨_, head, tail⟩ := ok_of_bind check
    rw [Statement.makesNoHandleAll, Bool.and_eq_true]
    exact ⟨checkStatement_makesNoHandle providesNone a head,
      checkStatements_makesNoHandle providesNone xs j tail⟩
termination_by structural xs => xs

theorem checkArms_makesNoHandle (providesNone : place.provides = none) {allow : Interface}
    {n : Nat} {ctx : List Ty} {t : Ty} : (xs : List Body) → {ps : List (Option Ty)} →
      place.checkArms allow n ctx t xs ps = .ok () → Body.makesNoHandleAll xs = true
  | [], _, _ => rfl
  | _ :: _, [], check => by cases check
  | b :: xs, _ :: _, check => by
    rw [Place.checkArms] at check
    obtain ⟨_, head, check⟩ := ok_of_bind check
    obtain ⟨_, _, tail⟩ := ok_of_bind check
    rw [Body.makesNoHandleAll, Bool.and_eq_true]
    exact ⟨checkBody_makesNoHandle providesNone b head,
      checkArms_makesNoHandle providesNone xs tail⟩
termination_by structural xs => xs
end

/-- **A package that provides no operation of a kind makes no handle**, where it passes its
check: the body of each of its operations stands where no kind is provided. So every package
in hand whose operations are all declared ones holds the condition that checked code in hand
asks of a package. -/
theorem makesNoHandle_of_check {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ())
    (declaredOnly : package.operations.all (·.1.kind?.isNone) = true) :
    package.makesNoHandle = true := by
  rw [Package.makesNoHandle, List.all_eq_true]
  rintro ⟨key, body⟩ member
  obtain ⟨declaration, found, bodyChecked⟩ :=
    checkBody_of_checkOperation (checkOperation_of_check checked _ member)
  refine checkBody_makesNoHandle ?_ body bodyChecked
  show declaration.key.kind? = none
  rw [Vocabulary.operationInScope?_key found]
  simpa using List.all_eq_true.mp declaredOnly _ member

end

/- All checked bodies using prepared bindings preserve permitted names. -/
section

variable {P : OracleLabel → Nat → Prop} {v : Vocabulary} {I : Interpretation v}
variable {whereAt : Place} {env : Environment I} {ns : List Nat}

mutual
theorem checkedStatement (prep : Prepared P whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (a : Statement)
    (check : whereAt.checkStatement allow n ctx a = .ok ()) (plain : a.makesNoHandle = true)
    (ok : Knows P vs) :
    Complies P (Known P) (evalStatement I env ns a is vs) := by
  cases a with
  | compute =>
    rw [evalStatement_compute]
    rw [Place.checkStatement] at check
    simp only [Statement.makesNoHandle, Bool.not_eq_eq_eq_not, Bool.not_true] at plain
    exact .orEnd fun _ h => expression prep.toWellBound check plain ok h
  | exit => rw [evalStatement_exit]; exact .exit
  | call => rw [evalStatement_call]; exact invoke prep ok
  | op => rw [evalStatement_op]; exact operation ok
  | branch _ _ _ arms =>
    rw [Place.checkStatement] at check
    rw [evalStatement_branch]
    rw [Statement.makesNoHandle] at plain
    split at check
    · cases check
    exact branch ok (fun _ _ => checkedArms prep arms check plain _)
  | loop _ _ _ _ _ _ body =>
    rw [Place.checkStatement] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    rw [evalStatement_loop]
    rw [Statement.makesNoHandle] at plain
    split at check
    · cases check
    obtain ⟨_, part, _⟩ := ok_of_bind check
    exact loop ok (fun _ _ _ _ h hs => checkedBody prep body part plain
      ⟨h, hs.mirror.both ok⟩)
  | search _ _ _ _ _ _ body =>
    rw [Place.checkStatement] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    rw [evalStatement_search]
    rw [Statement.makesNoHandle] at plain
    split at check
    · cases check
    obtain ⟨_, part, _⟩ := ok_of_bind check
    exact seek ok (fun _ _ _ _ h hs => checkedBody prep body part plain
      ⟨h, hs.mirror.both ok⟩)
  | run _ body =>
    rw [Place.checkStatement] at check
    rw [evalStatement_run]
    rw [Statement.makesNoHandle] at plain
    split at check
    · cases check
    next =>
      obtain ⟨_, _, check⟩ := ok_of_bind check
      obtain ⟨_, part, _⟩ := ok_of_bind check
      exact running prep ok (checkedBody prep body part plain ok)
termination_by structural a

theorem checkedBody (prep : Prepared P whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty} {t : Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (b : Body)
    (check : whereAt.checkBody allow n ctx b = .ok t) (plain : b.makesNoHandle = true)
    (ok : Knows P vs) :
    Complies P (Known P) (evalBody I env ns b is vs) := by
  cases b with
  | mk xs j =>
    rw [Place.checkBody] at check
    rw [Body.makesNoHandle] at plain
    rw [evalBody_mk]
    exact checkedMany prep xs j check plain ok
termination_by structural b

theorem checkedMany (prep : Prepared P whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty} {t : Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (xs : List Statement) (j : Nat)
    (check : whereAt.checkStatements allow n ctx xs j = .ok t)
    (plain : Statement.makesNoHandleAll xs = true) (ok : Knows P vs) :
    Complies P (Known P) (evalStatements I env ns xs j is vs) := by
  cases xs with
  | nil => rw [evalStatements_nil]; exact .orEnd (fun _ h => ok.part (some_of_inScope h))
  | cons a xs =>
    rw [Place.checkStatements] at check
    rw [Statement.makesNoHandleAll, Bool.and_eq_true] at plain
    obtain ⟨_, _, check⟩ := ok_of_bind check
    obtain ⟨_, head, tail⟩ := ok_of_bind check
    rw [evalStatements_cons]
    exact (checkedStatement prep a head plain.1 ok).bind
      (fun _ h => checkedMany prep xs j tail plain.2 ⟨h, ok⟩)
termination_by structural xs

theorem checkedArms (prep : Prepared P whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty} {t : Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (xs : List Body) {ps : List (Option Ty)}
    (check : whereAt.checkArms allow n ctx t xs ps = .ok ())
    (plain : Body.makesNoHandleAll xs = true) (j : Nat) (ok : Knows P vs) :
    Complies P (Known P) (evalArm I env ns xs j is vs) := by
  cases xs with
  | nil => rw [evalArm_nil]; exact .exit
  | cons b xs =>
    cases ps with
    | nil => cases check
    | cons a ps =>
      rw [Place.checkArms] at check
      rw [Body.makesNoHandleAll, Bool.and_eq_true] at plain
      obtain ⟨_, head, check⟩ := ok_of_bind check
      obtain ⟨_, _, tail⟩ := ok_of_bind check
      cases j with
      | zero => rw [evalArm_zero]; exact checkedBody prep b head plain.1 ok
      | succ j => rw [evalArm_succ]; exact checkedArms prep xs tail plain.2 j ok
termination_by structural xs
end

end

/- Extend the static environment of a package by the operation parameters. -/
section

variable {P : OracleLabel → Nat → Prop} {v : Vocabulary} {I : Interpretation v}
variable {env : Environment I} {code : Def} {pack : Package} {statement : Bool}

theorem extend {package : Package} {environment : Environment I}
    (fits : Prepared P (packagePlace package statement) environment)
    (operation : Operation I) :
    Prepared P (package.place operation.declaration statement)
      {environment with families := environment.families ++ operation.statics.families} := by
  have admitted := operation.admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
  have familyCount : environment.families.length = package.families.length := fits.count
  have typeCount : operation.types.length = operation.declaration.statics.types.length :=
    length_of_admitsTypes _ _ admitted.1.2
  refine ⟨⟨fits.holds, ?_, ?_⟩, fits.slots, fits.packages⟩
  · show (environment.families ++ operation.statics.families).length =
      (package.families ++ operation.declaration.statics.signature.families).length
    simp only [List.length_append, Operation.statics, Statics.ofTypes,
      OperationStatics.signature, List.length_map, familyCount, typeCount]
  · intro position signature found arguments
    show ofClass v.coinType signature.bound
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

theorem evaluates
    (ok : Prepared P (code.place statement) env)
    (check : code.check statement = .ok ()) :
    Keeps P (eval I env code) := by
  obtain ⟨_, _, check⟩ := ok_of_bind check
  obtain ⟨_, _, check⟩ := ok_of_bind check
  obtain ⟨_, body, _⟩ := ok_of_bind check
  intro ns vs good
  unfold eval
  split
  · exact checkedBody ok _ body (checkBody_makesNoHandle rfl _ body) good.mirror
  · exact .exit

theorem typedReply {x : Val I.carrier} {k : GroundTy}
    (ok : Known P x) {reply : El I.carrier k}
    (found : inScope (decode _ k x) = .ok reply) :
    Known P (encode I.carrier k reply) := by rwa [reencode k x reply (some_of_inScope found)]

theorem handler
    (ok : Prepared P (packagePlace pack statement) env)
    (check : pack.check statement = .ok ()) (plain : pack.makesNoHandle = true) :
    Serves P (evalPackage I env pack) := by
  intro ns vs h inputs ready a params s state
  unfold evalPackage at ready
  split at ready
  case isFalse => cases ready
  cases ready
  by_cases prov : a.declaration.key ∈ pack.operations.map (·.1)
  · obtain ⟨b, found, mem⟩ := body?_of_provides prov
    obtain ⟨d, seen, body⟩ := checkBody_of_checkOperation (checkOperation_of_check check _ mem)
    have selected := Vocabulary.operationInScope?_of_holds ok.holds seen
    have admitted := a.admitted
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
    rw [admitted.1.1.1] at selected
    cases Option.some.inj selected
    simp only [StateT.run, found]
    refine (checkedBody (extend ok a) _ body
      (List.all_eq_true.mp plain _ mem)
      (inputs.both (show Knows P (s :: _) from ⟨state, params⟩)).mirror).bind ?_
    intro result hr
    split
    · refine Complies.map (post := fun y => Known P (encode I.carrier a.reply y)) ?_
        (fun _ keep => ⟨keep, hr.1⟩)
      exact .orEnd (fun _ read => typedReply hr.2.1 read)
    · exact .exit
  · simp only [StateT.run, body?_of_not_provides prov]
    exact (Complies.request params).map (fun _ hx => ⟨hx, state⟩)

end

/- Instantiation at checked family arguments with arbitrary leading naturals. -/
section

variable {n : Nat} {P : OracleLabel → Nat → Prop} {v : Vocabulary} {I : Interpretation v}
variable {α β : Type} {f : α → Process I β} {statement : Bool}
variable {rs : List (Resolved × List Size)} {qs : List (ResolvedPackage × List Size)}
variable {bs : List (List OperationKey)} {own : List Nat}

theorem prepareSlots (available : ∀ r ∈ rs, Keeps P (meaning I r.1)) :
    ∀ f ∈ meanings I own rs, Keeps P f := by
  induction rs with
  | nil => simp [meanings_nil]
  | cons r rs ih =>
    obtain ⟨r, lead⟩ := r
    rw [meanings_cons]
    intro f whereF
    rcases List.mem_cons.mp whereF with rfl | member
    · intro ns vs known
      split
      · exact available _ (.head _) _ _ known
      · exact .exit
    · exact ih (fun r h => available _ (.tail _ h)) f member

theorem prepareHandlers (available : ∀ q ∈ qs, Serves P (packageMeaning I q.1)) :
    ∀ f ∈ packageMeanings I own qs, Serves P f := by
  induction qs with
  | nil => simp [packageMeanings_nil]
  | cons r rs ih =>
    obtain ⟨r, lead⟩ := r
    rw [packageMeanings_cons]
    intro f whereF
    rcases List.mem_cons.mp whereF with rfl | member
    · intro ns vs h known installed
      obtain ⟨_, _, made⟩ := ok_of_bind installed
      exact available _ (.head _) _ _ _ known made
    · exact ih (fun r h => available _ (.tail _ h)) f member

theorem prepare {header : Header} {count : Nat} {families : List Ty}
    (held : v.holds header.vocabulary = true)
    (fit : header.fits v n families bs rs qs = true)
    (slots : ∀ r ∈ rs, Keeps P (meaning I r.1))
    (packs : ∀ q ∈ qs, Serves P (packageMeaning I q.1)) :
    Prepared P ⟨header.vocabulary, count, header.families, header.slots, header.packages, statement,
      none⟩
      (I := I) ⟨families.map (Ty.family own [] []), meanings I own rs, packageMeanings I own qs⟩ := by
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨size, classes⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := fit
  refine ⟨⟨held, by simpa using size, ?_⟩, prepareSlots slots, prepareHandlers packs⟩
  intro i sig found args
  have below : i < families.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp found).1
  have entry : (sig, families[i]) ∈ header.families.zip families :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨found, List.getElem?_eq_getElem below⟩)
  have rule := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp classes _ entry)).2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem below,
    Option.map_some, Option.getD_some, Ty.family]
  exact ofClass_eval _ _ _ _ _ _ _ rule (fun _ _ absent => nomatch absent)

mutual
theorem of_checked (I : Interpretation v) (statement : Bool) (r : Resolved)
    (valid : r.checked v statement = true) : Keeps P (meaning I r) := by
  cases r with
  | mk code count fs bs rs qs =>
    simp only [Resolved.checked, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨held, checked⟩, fit⟩, d⟩, p⟩ := valid
    intro ns vs good
    simp only [meaning_mk]
    split
    · refine evaluates ?_ (ok_of_passed checked) _ _ good
      exact prepare (own := ns.take count) held fit
        (allBound I statement rs d) (allHandled I statement qs p)
    · exact .exit
termination_by structural r

theorem handled (I : Interpretation v) (statement : Bool) (r : ResolvedPackage)
    (valid : r.checked v statement = true) : Serves P (packageMeaning I r) := by
  cases r with
  | mk code count fs bs rs qs =>
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨⟨held, checked⟩, plain⟩, fit⟩, d⟩, p⟩ := valid
    intro ns vs h good install
    simp only [packageMeaning_mk] at install
    split at install
    · refine handler ?_ (ok_of_passed checked) plain _ _ _ good install
      exact prepare (own := ns.take count) held fit
        (allBound I statement rs d) (allHandled I statement qs p)
    · cases install
termination_by structural r

theorem allBound (I : Interpretation v) (statement : Bool) (rs : List (Resolved × List Size))
    (valid : checkedAll v statement rs = true) : ∀ r ∈ rs, Keeps P (meaning I r.1) := by
  cases rs with
  | nil => simp
  | cons r rs =>
    obtain ⟨r, arg⟩ := r
    rw [checkedAll, Bool.and_eq_true] at valid
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact of_checked I statement r valid.1
    · exact allBound I statement rs valid.2 x m
termination_by structural rs

theorem allHandled (I : Interpretation v) (statement : Bool) (qs : List (ResolvedPackage × List Size))
    (valid : checkedPackages v statement qs = true) : ∀ r ∈ qs, Serves P (packageMeaning I r.1) := by
  cases qs with
  | nil => simp
  | cons r qs =>
    obtain ⟨r, arg⟩ := r
    rw [checkedPackages, Bool.and_eq_true] at valid
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact handled I statement r valid.1
    · exact allHandled I statement qs valid.2 x m
termination_by structural qs
end

end

end

end Demonstrandum.Provenance
