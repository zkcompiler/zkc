module

public import Quod.Datum.Resolved
public import Quod.Datum.Check.Code

/-!
# Which packages serve a kind that another holds

A body under a package that holds a kind is to meet no other maker of a handle of the kind, so the
check asks that every package that it runs a body under holds those of the held kinds that it serves
(`Quod.Datum.PackageSignature.servesApart`), and linking asks it of what the fillers of the slots
reach. Here are the facts of that condition that the law of held handles reads: it goes over to
fewer kinds, and where every package in scope satisfies it, so does every package that code runs a
body under.
-/

namespace Demonstrandum.Provenance

open Quod.Datum

public section

/-! ## Which packages serve a kind that is held -/

/-- A package that holds those of some kinds that it serves holds those of fewer. -/
theorem servesApart_of_subset {kinds fewer : List Key} (subset : fewer ⊆ kinds)
    {signature : PackageSignature} (apart : signature.servesApart kinds = true) :
    signature.servesApart fewer = true := by
  unfold PackageSignature.servesApart at apart ⊢
  refine List.all_eq_true.mpr fun key member => ?_
  have here := List.all_eq_true.mp apart key member
  cases key with
  | declared => rfl
  | ofKind kind action =>
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
      decide_eq_false_iff_not, decide_eq_true_eq] at here ⊢
    exact here.imp_left fun absent member => absent (subset member)

/-- A package holds every kind that it holds of those that it serves. -/
theorem servesApart_holds (signature : PackageSignature) :
    signature.servesApart signature.holds = true := by
  unfold PackageSignature.servesApart
  refine List.all_eq_true.mpr fun key _ => ?_
  cases key with
  | declared => rfl
  | ofKind kind action => exact Bool.not_or_self _

mutual

theorem codeApart_of_subset {kinds fewer : List Key} (subset : fewer ⊆ kinds) :
    (code : Resolved) → code.servesApart kinds = true → code.servesApart fewer = true
  | .mk _ _ _ _ slots packages, apart => by
    simp only [Resolved.servesApart, Bool.and_eq_true] at apart ⊢
    exact ⟨slotsApart_of_subset subset slots apart.1,
      packagesApart_of_subset subset packages apart.2⟩
termination_by structural code => code

theorem packageApart_of_subset {kinds fewer : List Key} (subset : fewer ⊆ kinds) :
    (code : ResolvedPackage) → code.servesApart kinds = true → code.servesApart fewer = true
  | .mk _ _ _ _ slots packages, apart => by
    simp only [ResolvedPackage.servesApart, Bool.and_eq_true] at apart ⊢
    exact ⟨servesApart_of_subset subset apart.1, slotsApart_of_subset subset slots apart.2.1,
      packagesApart_of_subset subset packages apart.2.2⟩
termination_by structural code => code

theorem slotsApart_of_subset {kinds fewer : List Key} (subset : fewer ⊆ kinds) :
    (slots : List (Resolved × List Size)) → fillersServeApart kinds slots = true →
      fillersServeApart fewer slots = true
  | [], _ => rfl
  | (filler, _) :: rest, apart => by
    simp only [fillersServeApart, Bool.and_eq_true] at apart ⊢
    exact ⟨codeApart_of_subset subset filler apart.1, slotsApart_of_subset subset rest apart.2⟩
termination_by structural slots => slots

theorem packagesApart_of_subset {kinds fewer : List Key} (subset : fewer ⊆ kinds) :
    (packages : List (ResolvedPackage × List Size)) → packagesServeApart kinds packages = true →
      packagesServeApart fewer packages = true
  | [], _ => rfl
  | (filler, _) :: rest, apart => by
    simp only [packagesServeApart, Bool.and_eq_true] at apart ⊢
    exact ⟨packageApart_of_subset subset filler apart.1,
      packagesApart_of_subset subset rest apart.2⟩
termination_by structural packages => packages

end

section

variable {packages : List PackageSignature} {kinds : List Key}

mutual

/-- Where every package in scope holds those of some kinds that it serves, so does every package
that a statement runs a body under. -/
theorem statement_servesApart (apart : ∀ signature ∈ packages,
    signature.servesApart kinds = true) : (statement : Statement) →
    statement.servesApart packages kinds = true
  | .compute .. | .call .. | .op .. | .exit _ => by simp only [Statement.servesApart]
  | .branch _ _ _ arms => by
    rw [Statement.servesApart]
    exact arms_serveApart apart arms
  | .loop _ _ _ _ _ _ body | .search _ _ _ _ _ _ body => by
    rw [Statement.servesApart]
    exact body_servesApart apart body
  | .run _ body package _ _ _ => by
    rw [Statement.servesApart, Bool.and_eq_true]
    refine ⟨?_, body_servesApart apart body⟩
    cases found : packages[package]? with
    | none => rfl
    | some signature => exact apart signature (List.mem_of_getElem? found)
termination_by structural statement => statement

theorem body_servesApart (apart : ∀ signature ∈ packages,
    signature.servesApart kinds = true) : (body : Body) → body.servesApart packages kinds = true
  | .mk statements _ => by
    rw [Body.servesApart]
    exact statements_serveApart apart statements
termination_by structural body => body

theorem statements_serveApart (apart : ∀ signature ∈ packages,
    signature.servesApart kinds = true) : (statements : List Statement) →
    Statement.servesApartAll packages kinds statements = true
  | [] => rfl
  | statement :: rest => by
    rw [Statement.servesApartAll, Bool.and_eq_true]
    exact ⟨statement_servesApart apart statement, statements_serveApart apart rest⟩
termination_by structural statements => statements

theorem arms_serveApart (apart : ∀ signature ∈ packages,
    signature.servesApart kinds = true) : (arms : List Body) → Body.servesApartAll packages kinds
        arms = true
  | [] => rfl
  | arm :: rest => by
    rw [Body.servesApartAll, Bool.and_eq_true]
    exact ⟨body_servesApart apart arm, arms_serveApart apart rest⟩
termination_by structural arms => arms

end

end

/-- A package in hand that holds those of some kinds that it serves, in its reach too, shows a
signature that does. -/
theorem signature_apart {kinds : List Key} : {code : ResolvedPackage} →
    code.servesApart kinds = true → code.signature.servesApart kinds = true
  | .mk _ _ _ _ _ _, apart => by
    simp only [ResolvedPackage.servesApart, Bool.and_eq_true] at apart
    exact apart.1

theorem packageApart_of_member {kinds : List Key} :
    {packages : List (ResolvedPackage × List Size)} →
    packagesServeApart kinds packages = true → ∀ {entry}, entry ∈ packages →
      entry.1.servesApart kinds = true
  | [], _, _, member => nomatch member
  | (filler, _) :: rest, apart, entry, member => by
    simp only [packagesServeApart, Bool.and_eq_true] at apart
    rcases List.mem_cons.mp member with rfl | inside
    · exact apart.1
    · exact packageApart_of_member apart.2 inside

theorem reachApart_of_subset {kinds fewer : List Key} (subset : fewer ⊆ kinds) :
    {code : ResolvedPackage} → code.reachServesApart kinds = true →
      code.reachServesApart fewer = true
  | .mk _ _ _ _ slots packages, apart => by
    simp only [ResolvedPackage.reachServesApart, Bool.and_eq_true] at apart ⊢
    exact ⟨slotsApart_of_subset subset slots apart.1,
      packagesApart_of_subset subset packages apart.2⟩

/-- A package in hand holds those of some kinds that it serves, in its reach too, where its
signature and the reach of its fillers do. -/
theorem packageApart_of_reach {kinds : List Key} : {code : ResolvedPackage} →
    code.reachServesApart kinds = true → code.signature.servesApart kinds = true →
      code.servesApart kinds = true
  | .mk _ _ _ _ _ _, reach, own => by
    simp only [ResolvedPackage.reachServesApart] at reach
    simp only [ResolvedPackage.servesApart, Bool.and_eq_true]
    exact ⟨own, by simpa only [Bool.and_eq_true] using reach⟩

end

end Demonstrandum.Provenance
