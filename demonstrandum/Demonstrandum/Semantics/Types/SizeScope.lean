module

public import Demonstrandum.Semantics.Types.Size

/-!
# Scope of the sizes that the operations build

The sum and the product of two sizes in scope, and two to a size in scope, are in scope
(`Size.wellScoped_add`, `Size.wellScoped_mul`, `Size.wellScoped_two`): the operations name no
natural and no index that their arguments do not name. So a size computed from the sizes of a
declaration is in scope wherever those are, with no computation at the declaration.

SKELETON: real.
-/

namespace Quod.Datum

public section

/-- Atoms in scope with one more in scope, inserted. -/
theorem Atom.wellScopedAll_insert {naturals indices : Nat} (atom : Atom)
    (inScope : atom.wellScoped naturals indices = true) : (atoms : List Atom) →
    Atom.wellScopedAll naturals indices atoms = true →
      Atom.wellScopedAll naturals indices (Atom.insert atom atoms) = true
  | [], _ => by simp [Atom.insert, Atom.wellScopedAll, inScope]
  | other :: atoms, all => by
    rw [Atom.wellScopedAll, Bool.and_eq_true] at all
    unfold Atom.insert
    split
    · rw [Atom.wellScopedAll, all.1, Atom.wellScopedAll_insert atom inScope atoms all.2]
      rfl
    · rw [Atom.wellScopedAll, inScope, Atom.wellScopedAll, all.1, all.2]
      rfl

/-- Two lists of atoms in scope, one inserted into the other. -/
theorem Atom.wellScopedAll_insertAll {naturals indices : Nat} (into : List Atom)
    (inScope : Atom.wellScopedAll naturals indices into = true) : (atoms : List Atom) →
    Atom.wellScopedAll naturals indices atoms = true →
      Atom.wellScopedAll naturals indices (Atom.insertAll into atoms) = true
  | [], _ => inScope
  | atom :: atoms, all => by
    rw [Atom.wellScopedAll, Bool.and_eq_true] at all
    exact Atom.wellScopedAll_insert atom all.1 _
      (Atom.wellScopedAll_insertAll into inScope atoms all.2)

/-- A term is in scope exactly where its atoms and its exponent are. -/
theorem Term.wellScoped_iff {naturals indices : Nat} (term : Term) :
    term.wellScoped naturals indices = true ↔
      Atom.wellScopedAll naturals indices term.atoms = true ∧
        term.exponent.wellScoped naturals indices = true := by
  cases term
  rw [Term.wellScoped, Bool.and_eq_true]
  rfl

/-- A size is in scope exactly where its terms are. -/
theorem Size.wellScoped_iff {naturals indices : Nat} (size : Size) :
    size.wellScoped naturals indices = true ↔
      Term.wellScopedAll naturals indices size.terms = true := by
  cases size
  rw [Size.wellScoped]
  rfl

/-- Terms in scope with one more in scope, inserted. -/
theorem Term.wellScopedAll_insert {naturals indices : Nat} (term : Term)
    (inScope : term.wellScoped naturals indices = true) : (terms : List Term) →
    Term.wellScopedAll naturals indices terms = true →
      Term.wellScopedAll naturals indices (Term.insert term terms) = true
  | [], _ => by unfold Term.insert; split <;> simp [Term.wellScopedAll, inScope]
  | other :: terms, all => by
    have whole := all
    rw [Term.wellScopedAll, Bool.and_eq_true] at all
    unfold Term.insert
    split
    · exact whole
    split
    · rw [Term.wellScopedAll, all.2, Bool.and_true]
      exact (Term.wellScoped_iff _).mpr ((Term.wellScoped_iff other).mp all.1)
    split
    · rw [Term.wellScopedAll, all.1, Term.wellScopedAll_insert term inScope terms all.2]
      rfl
    · rw [Term.wellScopedAll, inScope, whole]
      rfl

/-- Two lists of terms in scope, one inserted into the other. -/
theorem Term.wellScopedAll_insertAll {naturals indices : Nat} (into : List Term)
    (inScope : Term.wellScopedAll naturals indices into = true) : (terms : List Term) →
    Term.wellScopedAll naturals indices terms = true →
      Term.wellScopedAll naturals indices (Term.insertAll into terms) = true
  | [], _ => inScope
  | term :: terms, all => by
    rw [Term.wellScopedAll, Bool.and_eq_true] at all
    exact Term.wellScopedAll_insert term all.1 _
      (Term.wellScopedAll_insertAll into inScope terms all.2)

/-- **The sum of two sizes in scope is in scope.** -/
theorem Size.wellScoped_add {naturals indices : Nat} (first second : Size)
    (one : first.wellScoped naturals indices = true)
    (two : second.wellScoped naturals indices = true) :
    (first.add second).wellScoped naturals indices = true := by
  unfold Size.add
  rw [Size.wellScoped]
  exact Term.wellScopedAll_insertAll _ ((Size.wellScoped_iff first).mp one) _
    ((Size.wellScoped_iff second).mp two)

/-- The product of two terms in scope is in scope. -/
theorem Term.wellScoped_mul {naturals indices : Nat} (first second : Term)
    (one : first.wellScoped naturals indices = true)
    (two : second.wellScoped naturals indices = true) :
    (first.mul second).wellScoped naturals indices = true := by
  have left := (Term.wellScoped_iff first).mp one
  have right := (Term.wellScoped_iff second).mp two
  exact (Term.wellScoped_iff _).mpr ⟨Atom.wellScopedAll_insertAll _ left.1 _ right.1,
    Size.wellScoped_add _ _ left.2 right.2⟩

/-- The products of a term in scope with terms in scope, inserted among terms in scope. -/
theorem Term.wellScopedAll_mulAll {naturals indices : Nat} (term : Term)
    (inScope : term.wellScoped naturals indices = true) : (terms among : List Term) →
    Term.wellScopedAll naturals indices terms = true →
    Term.wellScopedAll naturals indices among = true →
      Term.wellScopedAll naturals indices (Term.mulAll term terms among) = true
  | [], _, _, rest => rest
  | other :: terms, among, all, rest => by
    rw [Term.wellScopedAll, Bool.and_eq_true] at all
    exact Term.wellScopedAll_insert _ (Term.wellScoped_mul term other inScope all.1) _
      (Term.wellScopedAll_mulAll term inScope terms among all.2 rest)

/-- The products of two lists of terms in scope are in scope. -/
theorem Term.wellScopedAll_products {naturals indices : Nat} (second : List Term)
    (inScope : Term.wellScopedAll naturals indices second = true) : (first : List Term) →
    Term.wellScopedAll naturals indices first = true →
      Term.wellScopedAll naturals indices (Term.products second first) = true
  | [], _ => by rw [Term.products, Term.wellScopedAll]
  | term :: first, all => by
    rw [Term.wellScopedAll, Bool.and_eq_true] at all
    exact Term.wellScopedAll_mulAll term all.1 _ _ inScope
      (Term.wellScopedAll_products second inScope first all.2)

/-- **The product of two sizes in scope is in scope.** -/
theorem Size.wellScoped_mul {naturals indices : Nat} (first second : Size)
    (one : first.wellScoped naturals indices = true)
    (two : second.wellScoped naturals indices = true) :
    (first.mul second).wellScoped naturals indices = true := by
  unfold Size.mul
  rw [Size.wellScoped]
  exact Term.wellScopedAll_products _ ((Size.wellScoped_iff second).mp two) _
    ((Size.wellScoped_iff first).mp one)

/-- The terms of a size in scope, apart from its literal, are in scope. -/
theorem Term.wellScopedAll_split {naturals indices : Nat} : (terms : List Term) →
    Term.wellScopedAll naturals indices terms = true →
      Term.wellScopedAll naturals indices (Term.split terms).2 = true
  | [], all => all
  | term :: terms, all => by
    rw [Term.wellScopedAll, Bool.and_eq_true] at all
    unfold Term.split
    dsimp only
    split
    · exact Term.wellScopedAll_split terms all.2
    · rw [Term.wellScopedAll, all.1, Term.wellScopedAll_split terms all.2]
      rfl

/-- **Two to a size in scope is in scope.** -/
theorem Size.wellScoped_two {naturals indices : Nat} (exponent : Size)
    (inScope : exponent.wellScoped naturals indices = true) :
    (Size.two exponent).wellScoped naturals indices = true := by
  unfold Size.two Size.split
  dsimp only
  rw [Size.wellScoped, Term.wellScopedAll, Term.wellScoped, Atom.wellScopedAll, Size.wellScoped,
    Term.wellScopedAll_split _ ((Size.wellScoped_iff exponent).mp inScope), Term.wellScopedAll]
  rfl

end

end Quod.Datum
