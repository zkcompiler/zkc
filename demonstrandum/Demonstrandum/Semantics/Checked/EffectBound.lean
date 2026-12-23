module

import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.PackageStep
public import Demonstrandum.Semantics.Checked.Effects
public import Demonstrandum.Semantics.Checked.Operation
public import Demonstrandum.Semantics.Checked.Package

/-!
# Operation bounds for checked code

Each slot contributes only keys from its declared interface at the current
bindings. Instantiate this invariant at each actual call and installation,
including those made under a local handler.
-/

namespace Demonstrandum.Effects

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/- A separate effect judgment that tolerates faults, including in a package or in a loop. -/
section

variable {v : Vocabulary} {I : Interpretation v} {env : Environment I} {ns : List Nat}
variable {pos : Nat} {given : List Size} {bs : List (List OperationKey)} {s : Signature}
variable {whereAt : Place} {allow : Interface} {n : Nat} {ctx : List Ty}

structure Supports (bs : List (List OperationKey)) (p : Place) (env : Environment I) : Prop where
  slots : List.Forall₂ (Restricts bs) p.slots env.slots
  packages : List.Forall₂ (Regulates bs) p.packages env.packages

variable (ok : Supports bs whereAt env)

theorem slot {args : List Nat} {t : Ty}
    (check : whereAt.checkStatement allow n ctx (.call t pos given args) = .ok ()) :
    ∃ s, whereAt.slots[pos]? = some s ∧ s.interface.inside allow = true := by
  rw [Place.checkStatement] at check
  split at check
  · cases check
  next sig present =>
    exact ⟨_, present, holds_of_firstRefused _ check
      (sig.interface.inside allow, .role "interface") (by simp)⟩

include ok in
theorem boundedSlot {args : List Nat} {t : Ty}
    (check : whereAt.checkStatement allow n ctx (.call t pos given args) = .ok ()) :
    ∃ f, env.slots[pos]? = some f ∧ ∀ ns vs, Only (allow.at bs).keys (f ns vs) := by
  obtain ⟨sig, present, inc⟩ := slot check
  obtain ⟨f, hit, limit⟩ := forall₂_getElem? ok.slots present
  exact ⟨_, hit, fun ns vs => (limit ns vs).mono fun _ hk => at_keys_of_inside inc hk⟩

mutual
theorem checkedStatement (ok : Supports bs whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (a : Statement)
    (check : whereAt.checkStatement allow n ctx a = .ok ()) :
    Only (allow.at bs).keys (evalStatement I env ns a is vs) := by
  cases a with
  | compute => rw [evalStatement_compute]; exact .orEnd
  | exit => rw [evalStatement_exit]; exact .exit
  | call =>
    obtain ⟨_, found, limit⟩ := boundedSlot ok check
    rw [evalStatement_call]
    exact .call found limit
  | op _ k =>
    simp only [Place.checkStatement] at check
    rw [evalStatement_op]
    split at check
    · cases check
    have seen : allow.keys.contains k = true :=
      holds_of_firstRefused _ check (allow.keys.contains k, .role "operation") (by simp)
    exact .operation (mem_at_keys (List.contains_iff_mem.mp seen))
  | branch _ _ _ arms =>
    rw [Place.checkStatement] at check
    rw [evalStatement_branch]
    split at check
    · cases check
    exact Only.branch (fun _ _ => checkedArms ok arms check _)
  | loop _ _ _ _ _ _ body =>
    rw [Place.checkStatement] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    rw [evalStatement_loop]
    split at check
    · cases check
    obtain ⟨_, part, _⟩ := ok_of_bind check
    exact .loop (fun _ _ _ _ => checkedBody ok body part)
  | search _ _ _ _ _ _ body =>
    rw [Place.checkStatement] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    rw [evalStatement_search]
    split at check
    · cases check
    obtain ⟨_, part, _⟩ := ok_of_bind check
    exact .atSearch (fun _ _ _ _ => checkedBody ok body part)
  | run _ body =>
    rw [Place.checkStatement] at check
    rw [evalStatement_run]
    split at check
    · cases check
    next pkg present =>
      obtain ⟨_, rules, check⟩ := ok_of_bind check
      obtain ⟨_, part, _⟩ := ok_of_bind check
      have uses : pkg.uses.inside allow = true :=
        holds_of_firstRefused _ rules (pkg.uses.inside allow, .role "interface") (by simp)
      obtain ⟨f, found, limit⟩ := forall₂_getElem? ok.packages present
      exact .running found limit (fun _ hk => at_keys_of_inside uses hk)
        ((checkedBody ok body part).mono fun _ hk => List.mem_append.mpr (mem_at_keys_under hk))
termination_by structural a

theorem checkedBody (ok : Supports bs whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty} {t : Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (b : Body) (check : whereAt.checkBody allow n ctx b = .ok t) :
    Only (allow.at bs).keys (evalBody I env ns b is vs) := by
  cases b with
  | mk xs j =>
    rw [Place.checkBody] at check
    rw [evalBody_mk]
    exact checkedMany ok xs j check
termination_by structural b

theorem checkedMany (ok : Supports bs whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty} {t : Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (xs : List Statement) (j : Nat)
    (check : whereAt.checkStatements allow n ctx xs j = .ok t) :
    Only (allow.at bs).keys (evalStatements I env ns xs j is vs) := by
  cases xs with
  | nil => rw [evalStatements_nil]; exact .orEnd
  | cons a xs =>
    rw [Place.checkStatements] at check
    obtain ⟨_, _, check⟩ := ok_of_bind check
    obtain ⟨_, head, tail⟩ := ok_of_bind check
    rw [evalStatements_cons]
    exact (checkedStatement ok a head).bind (fun _ => checkedMany ok xs j tail)
termination_by structural xs

theorem checkedArms (ok : Supports bs whereAt env) {allow : Interface} {n : Nat} {ctx : List Ty} {t : Ty}
    {is : List Nat} {vs : List (Val I.carrier)} (xs : List Body) {ps : List (Option Ty)}
    (check : whereAt.checkArms allow n ctx t xs ps = .ok ()) (j : Nat) :
    Only (allow.at bs).keys (evalArm I env ns xs j is vs) := by
  cases xs with
  | nil => rw [evalArm_nil]; exact .exit
  | cons b xs =>
    cases ps with
    | nil => cases check
    | cons a ps =>
      rw [Place.checkArms] at check
      obtain ⟨_, head, check⟩ := ok_of_bind check
      obtain ⟨_, _, tail⟩ := ok_of_bind check
      cases j with
      | zero => rw [evalArm_zero]; exact checkedBody ok b head
      | succ j => rw [evalArm_succ]; exact checkedArms ok xs tail j
termination_by structural xs
end

end

/- Definitions and packages at arbitrary input shapes. -/
section

variable {v : Vocabulary} {I : Interpretation v} {keys more : List OperationKey}
variable {env : Environment I} {ns : List Nat} {vs : List (Val I.carrier)}
variable {bs : List (List OperationKey)} {s : Signature} {pkg : PackageSignature} {n : Nat}
variable {code : Def} {package : Package} {statement : Bool}

theorem evaluates
    (ok : Supports bs (code.place statement) env)
    (check : code.check statement = .ok ()) :
    Restricts bs code.signature (eval I env code) := by
  obtain ⟨_, _, check⟩ := ok_of_bind check
  obtain ⟨_, _, check⟩ := ok_of_bind check
  obtain ⟨_, body, _⟩ := ok_of_bind check
  intro ns vs
  unfold eval
  split
  · exact checkedBody ok _ body
  · exact .exit

theorem installed
    (ok : Supports bs (packagePlace package statement) env)
    (check : package.check statement = .ok ()) :
    Regulates bs package.signature (evalPackage I env package) := by
  intro ns vs h ready a
  by_cases prov : a.declaration.key ∈ package.operations.map (·.1)
  · obtain ⟨b, found, mem⟩ := body?_of_provides prov
    obtain ⟨d, _, body⟩ := checkBody_of_checkOperation (checkOperation_of_check check _ mem)
    let localEnv : Environment I := { env with families := env.families ++ a.statics.families }
    have ok' : Supports bs (package.place d statement) localEnv := ⟨ok.slots, ok.packages⟩
    left
    intro s
    rw [evalPackage_tableStep ready]
    refine packageTableStep_cases (motive := Only (package.signature.uses.at bs).keys)
      (fun absent => nomatch found.symm.trans absent) .exit
      fun other scope _ here _ => ?_
    cases Option.some.inj (found.symm.trans here)
    exact (checkedBody ok' _ body).bind fun _ => .orEnd
  · right
    refine ⟨prov, fun s => ?_⟩
    rw [evalPackage_tableStep ready, packageTableStep_absent (body?_of_not_provides prov)]

/-- The signature bounds the actual operations, even at malformed arguments. -/
def BoundMeaning (I : Interpretation v) (r : Resolved) :=
  ∀ ns vs, Only r.signature.interface.keys (meaning I r ns vs)

def BoundHandler (I : Interpretation v) (r : ResolvedPackage) :=
  ∀ ns vs h, packageMeaning I r ns vs = .ok h →
    HandlerBound r.signature.uses.keys r.signature.provides h

theorem ofWithin {a b : Interface} (h : a.within b = true) : a.keys ⊆ b.keys :=
  fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ m)

theorem HandlerBound.mono {h : PackageHandler I} {p q : List OperationKey} (ok : HandlerBound keys p h)
    (use : keys ⊆ more) (provided : q ⊆ p) : HandlerBound more q h := by
  intro a
  rcases ok a with yes | ⟨no, same⟩
  · exact .inl (fun s => (yes s).mono use)
  · exact .inr ⟨fun t => no (provided t), same⟩

variable {own : List Nat} {fs : List Ty}

theorem packageLift {r : ResolvedPackage} {arg : List Size}
    (ok : BoundHandler I r) (fits :
      (r.signature.atLeading n arg).fills (pkg.atInstance n fs bs) = true) :
    Regulates bs pkg (fun ns vs =>
      (arg.mapM (sized own [])).bind fun vals => packageMeaning I r (vals ++ ns) vs) := by
  simp only [PackageSignature.fills, Bool.and_eq_true_iff] at fits
  intro ns vs h ready
  obtain ⟨vals, _, ready⟩ := ok_of_bind ready
  exact (ok _ _ _ ready).mono (ofWithin fits.1.2)
    (fun _ hk => List.contains_iff_mem.mp (List.all_eq_true.mp fits.1.1.2 _ hk))

theorem slotLift {r : Resolved} {arg : List Size}
    (ok : BoundMeaning I r) (fits :
      (r.signature.atLeading n arg).fills (s.atInstance n fs bs) = true) :
    Restricts bs s (fun ns vs => match arg.mapM (sized own []) with
      | .ok vals => meaning I r (vals ++ ns) vs
      | .error e => exit e) := by
  intro ns vs
  split
  · exact (ok _ _).mono (ofWithin (Bool.and_eq_true_iff.mp fits).2)
  · exact .exit

end

/- Transport the operation bound through application of a checked header. -/
section

variable {v : Vocabulary} {I : Interpretation v} {env : Environment I} {ns : List Nat}
variable {bs : List (List OperationKey)} {whereAt : Place} {n : Nat} {ds : List Signature}
variable {ps : List PackageSignature} {rs : List (Resolved × List Size)}
variable {qs : List (ResolvedPackage × List Size)} {fs : List Ty} {h : Header}

theorem slotList
    (ready : ∀ r ∈ rs, BoundMeaning I r.1)
    (count : rs.length = ds.length)
    (yes : ∀ d ∈ ds.zip rs,
      (d.2.1.signature.atLeading n d.2.2).fills (d.1.atInstance n fs bs) = true) :
    List.Forall₂ (Restricts bs) ds (meanings I ns rs) := by
  induction rs generalizing ds with
  | nil => cases ds <;> first | exact .nil | simp at count
  | cons r rs ih =>
    obtain ⟨r, leading⟩ := r
    cases ds with
    | nil => simp at count
    | cons d ds =>
      exact .cons (slotLift (own := ns) (arg := leading) (fs := fs) (n := n) (r := r)
        (ready _ (.head _)) (yes _ (.head _)))
        (ih (fun _ h => ready _ (.tail _ h)) (Nat.succ.inj count)
          (fun _ h => yes _ (.tail _ h)))

theorem packageList
    (ready : ∀ r ∈ qs, BoundHandler I r.1)
    (count : qs.length = ps.length)
    (yes : ∀ d ∈ ps.zip qs,
      (d.2.1.signature.atLeading n d.2.2).fills (d.1.atInstance n fs bs) = true) :
    List.Forall₂ (Regulates bs) ps (packageMeanings I ns qs) := by
  induction qs generalizing ps with
  | nil => cases ps <;> first | exact .nil | simp at count
  | cons r qs ih =>
    obtain ⟨r, leading⟩ := r
    cases ps with
    | nil => simp at count
    | cons p ps =>
      exact .cons (packageLift (own := ns) (arg := leading) (fs := fs) (n := n) (r := r)
        (ready _ (.head _)) (yes _ (.head _)))
        (ih (fun _ h => ready _ (.tail _ h)) (Nat.succ.inj count)
          (fun _ h => yes _ (.tail _ h)))

theorem supports (fitted : h.fits v n fs bs rs qs = true)
    (slots : ∀ r ∈ rs, BoundMeaning I r.1) (handlers : ∀ q ∈ qs, BoundHandler I q.1)
    (sp : whereAt.slots = h.slots) (pp : whereAt.packages = h.packages)
    (se : env.slots = meanings I ns rs)
    (pe : env.packages = packageMeanings I ns qs) : Supports bs whereAt env := by
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  obtain ⟨⟨⟨⟨_, count⟩, fits⟩, size⟩, pack⟩ := fitted
  constructor
  · rw [sp, se]
    exact slotList (fs := fs) (n := n) slots count
      (fun _ m => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits _ m)).2)
  · rw [pp, pe]
    exact packageList (fs := fs) (n := n) handlers size
      (fun _ m => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pack _ m)).2)

mutual
theorem of_checked (I : Interpretation v) (statement : Bool) (r : Resolved)
    (valid : r.checked v statement = true) : BoundMeaning I r := by
  cases r with
  | mk code count fs bs rs qs =>
    simp only [Resolved.checked, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨_, checked⟩, fit⟩, d⟩, p⟩ := valid
    intro ns vs
    simp only [meaning_mk]
    split
    · refine evaluates (bs := bs) ?_ (ok_of_passed checked) _ _
      exact supports (ns := ns.take count) fit
        (allBound I statement rs d) (allHandled I statement qs p) rfl rfl rfl rfl
    · exact .exit
termination_by structural r

theorem handled (I : Interpretation v) (statement : Bool) (r : ResolvedPackage)
    (valid : r.checked v statement = true) : BoundHandler I r := by
  cases r with
  | mk code count fs bs rs qs =>
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨_, checked⟩, fit⟩, d⟩, p⟩ := valid
    intro ns vs h install
    simp only [packageMeaning_mk] at install
    split at install
    · refine installed (bs := bs) ?_ (ok_of_passed checked) _ _ _ install
      exact supports (ns := ns.take count) fit
        (allBound I statement rs d) (allHandled I statement qs p) rfl rfl rfl rfl
    · cases install
termination_by structural r

theorem allBound (I : Interpretation v) (statement : Bool) (rs : List (Resolved × List Size))
    (valid : checkedAll v statement rs = true) : ∀ r ∈ rs, BoundMeaning I r.1 := by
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
    (valid : checkedPackages v statement qs = true) : ∀ r ∈ qs, BoundHandler I r.1 := by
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

end Demonstrandum.Effects
