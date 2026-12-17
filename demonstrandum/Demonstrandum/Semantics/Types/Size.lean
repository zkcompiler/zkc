module

public import Quod.Datum.Size

/-!
# Laws of sizes

The datum holds definitions and no theorem; a law about one of its functions is stated on
this side.

A size is data in normal form, and each operation that builds one has the value of what it
builds: the sum has the sum of the values, the product the product, two to a size two to the
value, a read of a table the entry at the value of the position. So the form in which a size
is kept is no part of what a statement says: a value is all that the meaning of code reads.

Lifting moves public naturals out, and the lifted size read with naturals inserted there is
the size read without them. A replacement gives the size read at the values of what replaces;
it is stated once for any replacement (`Size.eval_subst`) and once under the binders of a
type (`Size.eval_replace`). A well-scoped size reads its naturals and its public naturals
within its scope only: at lists that agree there, it has one value. A size that is positive by
its form is at least one at every value of its naturals.

SKELETON: real. Every law here is proved.
-/

namespace Quod.Datum

public section

/-! ## Values of the parts -/

theorem Size.eval_mk (naturals indices : List Nat) (terms : List Term) :
    (Size.mk terms).eval naturals indices = Term.evalAll naturals indices terms := by
  rw [Size.eval]

theorem Size.eval_terms (naturals indices : List Nat) (size : Size) :
    Term.evalAll naturals indices size.terms = size.eval naturals indices := by
  cases size
  rw [Size.eval_mk, Size.terms]

theorem Term.eval_parts (naturals indices : List Nat) (term : Term) :
    term.eval naturals indices =
      term.coefficient * Atom.evalAll naturals indices term.atoms *
        2 ^ term.exponent.eval naturals indices := by
  cases term
  rw [Term.eval, Term.coefficient, Term.atoms, Term.exponent]

theorem Size.eval_zero (naturals indices : List Nat) : Size.zero.eval naturals indices = 0 := by
  rw [Size.zero, Size.eval_mk, Term.evalAll]

/-! ## The operations -/

/-- A term put among terms adds its value. -/
theorem Term.evalAll_insert (naturals indices : List Nat) (term : Term) :
    (terms : List Term) →
      Term.evalAll naturals indices (Term.insert term terms) =
        term.eval naturals indices + Term.evalAll naturals indices terms
  | [] => by
    unfold Term.insert
    by_cases zero : term.coefficient = 0
    · simp [zero, Term.evalAll, Term.eval_parts]
    · simp [zero, Term.evalAll]
  | other :: rest => by
    unfold Term.insert
    by_cases zero : term.coefficient = 0
    · simp [zero, Term.eval_parts]
    · simp only [zero, ↓reduceIte]
      by_cases body : other.sameBody term = true
      · simp only [body, ↓reduceIte, Term.evalAll]
        simp only [Term.sameBody, Bool.and_eq_true, decide_eq_true_eq] at body
        rw [Term.eval, Term.eval_parts naturals indices other,
          Term.eval_parts naturals indices term, ← body.1, ← body.2]
        grind
      · simp only [body, Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [Term.evalAll, Term.evalAll_insert naturals indices term rest]
          omega
        · simp only [Term.evalAll]

/-- Terms put among terms add their values. -/
theorem Term.evalAll_insertAll (naturals indices : List Nat) (terms : List Term) :
    (others : List Term) →
      Term.evalAll naturals indices (Term.insertAll terms others) =
        Term.evalAll naturals indices terms + Term.evalAll naturals indices others
  | [] => by simp [Term.insertAll, Term.evalAll]
  | term :: rest => by
    simp only [Term.insertAll, Term.evalAll_insert, Term.evalAll,
      Term.evalAll_insertAll naturals indices terms rest]
    omega

/-- The sum of two sizes has the sum of their values. -/
theorem Size.eval_add (naturals indices : List Nat) (first second : Size) :
    (first.add second).eval naturals indices =
      first.eval naturals indices + second.eval naturals indices := by
  rw [Size.add, Size.eval_mk, Term.evalAll_insertAll, Size.eval_terms, Size.eval_terms]

/-- An atom put among atoms multiplies by its value. -/
theorem Atom.evalAll_insert (naturals indices : List Nat) (atom : Atom) :
    (atoms : List Atom) →
      Atom.evalAll naturals indices (Atom.insert atom atoms) =
        atom.eval naturals indices * Atom.evalAll naturals indices atoms
  | [] => by simp [Atom.insert, Atom.evalAll]
  | other :: rest => by
    unfold Atom.insert
    split
    · simp only [Atom.evalAll, Atom.evalAll_insert naturals indices atom rest]
      grind
    · simp only [Atom.evalAll]

/-- Atoms put among atoms multiply their values. -/
theorem Atom.evalAll_insertAll (naturals indices : List Nat) (atoms : List Atom) :
    (others : List Atom) →
      Atom.evalAll naturals indices (Atom.insertAll atoms others) =
        Atom.evalAll naturals indices atoms * Atom.evalAll naturals indices others
  | [] => by simp [Atom.insertAll, Atom.evalAll]
  | atom :: rest => by
    simp only [Atom.insertAll, Atom.evalAll_insert, Atom.evalAll,
      Atom.evalAll_insertAll naturals indices atoms rest]
    grind

/-- The product of two terms has the product of their values. -/
theorem Term.eval_mul (naturals indices : List Nat) (first second : Term) :
    (first.mul second).eval naturals indices =
      first.eval naturals indices * second.eval naturals indices := by
  rw [Term.mul, Term.eval, Atom.evalAll_insertAll, Size.eval_add,
    Term.eval_parts naturals indices first, Term.eval_parts naturals indices second, Nat.pow_add]
  grind

/-- Each of some terms times one term, put among terms, adds the products. -/
theorem Term.evalAll_mulAll (naturals indices : List Nat) (term : Term) :
    (others among : List Term) →
      Term.evalAll naturals indices (Term.mulAll term others among) =
        term.eval naturals indices * Term.evalAll naturals indices others +
          Term.evalAll naturals indices among
  | [], among => by simp [Term.mulAll, Term.evalAll]
  | other :: rest, among => by
    simp only [Term.mulAll, Term.evalAll_insert, Term.eval_mul, Term.evalAll,
      Term.evalAll_mulAll naturals indices term rest among]
    grind

/-- The products of the terms of two lists add up to the product of the two sums. -/
theorem Term.evalAll_products (naturals indices : List Nat) (second : List Term) :
    (first : List Term) →
      Term.evalAll naturals indices (Term.products second first) =
        Term.evalAll naturals indices first * Term.evalAll naturals indices second
  | [] => by simp [Term.products, Term.evalAll]
  | term :: rest => by
    simp only [Term.products, Term.evalAll_mulAll, Term.evalAll,
      Term.evalAll_products naturals indices second rest]
    grind

/-- The product of two sizes has the product of their values. -/
theorem Size.eval_mul (naturals indices : List Nat) (first second : Size) :
    (first.mul second).eval naturals indices =
      first.eval naturals indices * second.eval naturals indices := by
  rw [Size.mul, Size.eval_mk, Term.evalAll_products, Size.eval_terms, Size.eval_terms]

/-- A number as a size has the number as its value. -/
theorem Size.eval_literal (naturals indices : List Nat) (value : Nat) :
    (Size.literal value).eval naturals indices = value := by
  rw [Size.literal, Size.eval_mk, Term.evalAll_insert, Term.evalAll, Term.eval, Atom.evalAll,
    Size.eval_zero]
  simp

/-- An atom as a size has the atom's value. -/
theorem Size.eval_atom (naturals indices : List Nat) (atom : Atom) :
    (Size.atom atom).eval naturals indices = atom.eval naturals indices := by
  rw [Size.atom, Size.eval_mk, Term.evalAll, Term.evalAll, Term.eval, Atom.evalAll, Atom.evalAll,
    Size.eval_zero]
  simp

theorem Size.eval_parameter (naturals indices : List Nat) (position : Nat) :
    (Size.parameter position).eval naturals indices = naturals.getD position 0 := by
  rw [Size.parameter, Size.eval_atom, Atom.eval]

theorem Size.eval_index (naturals indices : List Nat) (depth : Nat) :
    (Size.index depth).eval naturals indices = indices.getD depth 0 := by
  rw [Size.index, Size.eval_atom, Atom.eval]

/-- A term that is a number has its coefficient as its value. -/
theorem Term.eval_of_isNumber (naturals indices : List Nat) {term : Term}
    (number : term.isNumber = true) : term.eval naturals indices = term.coefficient := by
  unfold Term.isNumber at number
  split at number
  · rw [Term.eval, Atom.evalAll, Term.coefficient, Size.eval_mk, Term.evalAll]
    simp
  · cases number

/-- The number among terms and the other terms add up to the terms. -/
theorem Term.evalAll_split (naturals indices : List Nat) :
    (terms : List Term) →
      Term.evalAll naturals indices terms =
        (Term.split terms).1 + Term.evalAll naturals indices (Term.split terms).2
  | [] => by simp [Term.split, Term.evalAll]
  | term :: rest => by
    have others := Term.evalAll_split naturals indices rest
    simp only [Term.split]
    by_cases number : term.isNumber = true
    · simp only [number, ↓reduceIte, Term.evalAll, Term.eval_of_isNumber naturals indices number]
      omega
    · simp only [number, Bool.false_eq_true, ↓reduceIte, Term.evalAll]
      omega

/-- The number that a size adds and the rest of the size add up to the size. -/
theorem Size.eval_split (naturals indices : List Nat) (size : Size) :
    size.eval naturals indices = size.split.1 + size.split.2.eval naturals indices := by
  rw [Size.split, Size.eval_mk, ← Size.eval_terms]
  exact Term.evalAll_split naturals indices size.terms

/-- Two to a size has two to the size's value. -/
theorem Size.eval_two (naturals indices : List Nat) (exponent : Size) :
    (Size.two exponent).eval naturals indices = 2 ^ exponent.eval naturals indices := by
  rw [Size.two, Size.eval_mk, Term.evalAll, Term.evalAll, Term.eval, Atom.evalAll,
    Size.eval_split naturals indices exponent, Nat.pow_add]
  simp

/-- A size that is a number has that number as its value. -/
theorem Size.eval_of_literal? (naturals indices : List Nat) {size : Size} {value : Nat}
    (number : size.literal? = some value) : size.eval naturals indices = value := by
  unfold Size.literal? at number
  split at number
  · cases number
    rw [Size.eval_mk, Term.evalAll]
  · cases number
    rw [Size.eval_mk, Term.evalAll, Term.evalAll, Term.eval, Atom.evalAll, Size.eval_mk,
      Term.evalAll]
    simp
  · cases number

/-- A read of a table has the entry at the value of the position. -/
theorem Size.eval_select (naturals indices : List Nat) (values : List Nat) (position : Size) :
    (Size.select values position).eval naturals indices =
      values.getD (position.eval naturals indices) 0 := by
  unfold Size.select
  split
  · rename_i place number
    rw [Size.eval_literal, Size.eval_of_literal? naturals indices number]
  · rw [Size.eval_atom, Atom.eval]

/-- The sum of sizes over the numbers below a count has the sum of their values. -/
theorem Size.eval_sumOver (naturals indices : List Nat) (summand : Nat → Size) :
    (count : Nat) →
      (Size.sumOver count summand).eval naturals indices =
        sumBelow count fun place => (summand place).eval naturals indices
  | 0 => by rw [Size.sumOver, sumBelow, Size.eval_zero]
  | count + 1 => by
    rw [Size.sumOver, sumBelow, Size.eval_add, Size.eval_sumOver naturals indices summand count]

/-! ## Sums of numbers -/

/-- Two functions that agree below a count have one sum below it. -/
theorem sumBelow_congr {first second : Nat → Nat} :
    (count : Nat) → (∀ place, place < count → first place = second place) →
      sumBelow count first = sumBelow count second
  | 0, _ => rfl
  | count + 1, agree => by
    rw [sumBelow, sumBelow, sumBelow_congr count fun place below => agree place (by omega),
      agree count (by omega)]

/-- A sum below a count that adds a number is the sum below the count and the summands that
follow. -/
theorem sumBelow_add (summand : Nat → Nat) (count : Nat) :
    (more : Nat) →
      sumBelow (more + count) summand =
        sumBelow more (fun place => summand (count + place)) + sumBelow count summand
  | 0 => by simp [sumBelow]
  | more + 1 => by
    have step : more + 1 + count = (more + count) + 1 := by omega
    rw [step, sumBelow, sumBelow, sumBelow_add summand count more, Nat.add_comm count more]
    omega

/-! ## Lifting -/

/-- The entry at a position that is moved past what is inserted is the entry without it. -/
theorem getD_lifted (before inserted after : List Nat) (depth : Nat) :
    (before ++ inserted ++ after).getD
        (if depth < before.length then depth else depth + inserted.length) 0 =
      (before ++ after).getD depth 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases below : depth < before.length
  · simp only [below, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left below, List.getElem?_append_left below]
  · have above : before.length ≤ depth := Nat.le_of_not_lt below
    simp only [below, ↓reduceIte]
    rw [List.getElem?_append_right above,
      List.getElem?_append_right (by rw [List.length_append]; omega)]
    congr 2
    rw [List.length_append]
    omega

mutual

/-- A size with its public naturals from the length of `before` moved out, read where as many
naturals are inserted there, is the size read without them. -/
theorem Size.eval_liftAt (naturals : List Nat) :
    (size : Size) → (before inserted after : List Nat) →
      (size.lift inserted.length before.length).eval naturals (before ++ inserted ++ after) =
        size.eval naturals (before ++ after)
  | .mk terms, before, inserted, after => by
    rw [Size.lift, Size.eval_mk, Size.eval_mk]
    exact Term.evalAll_liftAt naturals terms before inserted after
termination_by structural size => size

theorem Term.evalAll_liftAt (naturals : List Nat) :
    (terms : List Term) → (before inserted after : List Nat) →
      Term.evalAll naturals (before ++ inserted ++ after)
          (Term.liftAll inserted.length before.length terms) =
        Term.evalAll naturals (before ++ after) terms
  | [], _, _, _ => by rw [Term.liftAll, Term.evalAll, Term.evalAll]
  | term :: rest, before, inserted, after => by
    rw [Term.liftAll, Term.evalAll, Term.evalAll, Term.eval_liftAt naturals term,
      Term.evalAll_liftAt naturals rest]
termination_by structural terms => terms

theorem Term.eval_liftAt (naturals : List Nat) :
    (term : Term) → (before inserted after : List Nat) →
      (term.lift inserted.length before.length).eval naturals (before ++ inserted ++ after) =
        term.eval naturals (before ++ after)
  | .mk coefficient atoms exponent, before, inserted, after => by
    rw [Term.lift, Term.eval, Term.eval, Atom.evalAll_liftAt naturals atoms,
      Size.eval_liftAt naturals exponent]
termination_by structural term => term

theorem Atom.evalAll_liftAt (naturals : List Nat) :
    (atoms : List Atom) → (before inserted after : List Nat) →
      Atom.evalAll naturals (before ++ inserted ++ after)
          (Atom.liftAll inserted.length before.length atoms) =
        Atom.evalAll naturals (before ++ after) atoms
  | [], _, _, _ => by rw [Atom.liftAll, Atom.evalAll, Atom.evalAll]
  | atom :: rest, before, inserted, after => by
    rw [Atom.liftAll, Atom.evalAll, Atom.evalAll, Atom.eval_liftAt naturals atom,
      Atom.evalAll_liftAt naturals rest]
termination_by structural atoms => atoms

theorem Atom.eval_liftAt (naturals : List Nat) :
    (atom : Atom) → (before inserted after : List Nat) →
      (atom.lift inserted.length before.length).eval naturals (before ++ inserted ++ after) =
        atom.eval naturals (before ++ after)
  | .parameter _, _, _, _ => by rw [Atom.lift, Atom.eval, Atom.eval]
  | .index depth, before, inserted, after => by
    rw [Atom.lift, Atom.eval, Atom.eval]
    exact getD_lifted before inserted after depth
  | .select values position, before, inserted, after => by
    rw [Atom.lift, Atom.eval, Atom.eval, Size.eval_liftAt naturals position]
  | .sum body count, before, inserted, after => by
    rw [Atom.lift, Atom.eval, Atom.eval, Size.eval_liftAt naturals count]
    refine sumBelow_congr _ fun place _ => ?_
    exact Size.eval_liftAt naturals body (place :: before) inserted after
termination_by structural atom => atom

end

/-- A size with its public naturals from `cutoff` moved `amount` out, read where `amount`
naturals are inserted at `cutoff`, is the size read without them. -/
theorem Size.eval_lift (naturals : List Nat) (amount cutoff : Nat)
    (before inserted after : List Nat) (cutoffIs : before.length = cutoff)
    (amountIs : inserted.length = amount) (size : Size) :
    (size.lift amount cutoff).eval naturals (before ++ inserted ++ after) =
      size.eval naturals (before ++ after) := by
  subst cutoffIs amountIs
  exact Size.eval_liftAt naturals size before inserted after

/-! ## Replacement -/

/-- What replaces public naturals under one more binder has, where the binder's natural is
read first, the values of what replaced them. -/
theorem Size.eval_under (naturals indices indexValues : List Nat) (index : Nat → Size)
    (indicesAgree : ∀ depth, (index depth).eval naturals indices = indexValues.getD depth 0)
    (place : Nat) (depth : Nat) :
    (Size.under index depth).eval naturals (place :: indices) =
      (place :: indexValues).getD depth 0 := by
  cases depth with
  | zero => rw [Size.under, Size.eval_index]; rfl
  | succ depth =>
    rw [Size.under]
    have lifted := Size.eval_lift naturals 1 0 [] [place] indices rfl rfl (index depth)
    simp only [List.nil_append, List.singleton_append] at lifted
    rw [lifted, indicesAgree depth]
    rfl

mutual

/-- A size with its natural parameters and its public naturals replaced has the value of the
size at the values of what replaces them. -/
theorem Size.eval_subst (naturals : List Nat) :
    (size : Size) → (parameter index : Nat → Size) → (indices values indexValues : List Nat) →
      (∀ position, (parameter position).eval naturals indices = values.getD position 0) →
      (∀ depth, (index depth).eval naturals indices = indexValues.getD depth 0) →
        (size.subst parameter index).eval naturals indices = size.eval values indexValues
  | .mk terms, parameter, index, indices, values, indexValues, naturalsAgree, indicesAgree => by
    rw [Size.subst, Size.eval_mk]
    exact Term.evalAll_subst naturals terms parameter index indices values indexValues
      naturalsAgree indicesAgree
termination_by structural size => size

theorem Term.evalAll_subst (naturals : List Nat) :
    (terms : List Term) → (parameter index : Nat → Size) →
      (indices values indexValues : List Nat) →
      (∀ position, (parameter position).eval naturals indices = values.getD position 0) →
      (∀ depth, (index depth).eval naturals indices = indexValues.getD depth 0) →
        (Term.substAll parameter index terms).eval naturals indices =
          Term.evalAll values indexValues terms
  | [], _, _, _, _, _, _, _ => by rw [Term.substAll, Size.eval_zero, Term.evalAll]
  | term :: rest, parameter, index, indices, values, indexValues, naturalsAgree,
      indicesAgree => by
    rw [Term.substAll, Size.eval_add, Term.evalAll,
      Term.eval_subst naturals term parameter index indices values indexValues naturalsAgree
        indicesAgree,
      Term.evalAll_subst naturals rest parameter index indices values indexValues naturalsAgree
        indicesAgree]
termination_by structural terms => terms

theorem Term.eval_subst (naturals : List Nat) :
    (term : Term) → (parameter index : Nat → Size) → (indices values indexValues : List Nat) →
      (∀ position, (parameter position).eval naturals indices = values.getD position 0) →
      (∀ depth, (index depth).eval naturals indices = indexValues.getD depth 0) →
        (term.subst parameter index).eval naturals indices = term.eval values indexValues
  | .mk coefficient atoms exponent, parameter, index, indices, values, indexValues,
      naturalsAgree, indicesAgree => by
    rw [Term.subst, Size.eval_mul, Size.eval_mul, Size.eval_literal, Size.eval_two, Term.eval,
      Atom.evalAll_subst naturals atoms parameter index indices values indexValues naturalsAgree
        indicesAgree,
      Size.eval_subst naturals exponent parameter index indices values indexValues naturalsAgree
        indicesAgree]
termination_by structural term => term

theorem Atom.evalAll_subst (naturals : List Nat) :
    (atoms : List Atom) → (parameter index : Nat → Size) →
      (indices values indexValues : List Nat) →
      (∀ position, (parameter position).eval naturals indices = values.getD position 0) →
      (∀ depth, (index depth).eval naturals indices = indexValues.getD depth 0) →
        (Atom.substAll parameter index atoms).eval naturals indices =
          Atom.evalAll values indexValues atoms
  | [], _, _, _, _, _, _, _ => by rw [Atom.substAll, Size.eval_literal, Atom.evalAll]
  | atom :: rest, parameter, index, indices, values, indexValues, naturalsAgree,
      indicesAgree => by
    rw [Atom.substAll, Size.eval_mul, Atom.evalAll,
      Atom.eval_subst naturals atom parameter index indices values indexValues naturalsAgree
        indicesAgree,
      Atom.evalAll_subst naturals rest parameter index indices values indexValues naturalsAgree
        indicesAgree]
termination_by structural atoms => atoms

theorem Atom.eval_subst (naturals : List Nat) :
    (atom : Atom) → (parameter index : Nat → Size) → (indices values indexValues : List Nat) →
      (∀ position, (parameter position).eval naturals indices = values.getD position 0) →
      (∀ depth, (index depth).eval naturals indices = indexValues.getD depth 0) →
        (atom.subst parameter index).eval naturals indices = atom.eval values indexValues
  | .parameter position, _, _, _, _, _, naturalsAgree, _ => by
    rw [Atom.subst, Atom.eval, naturalsAgree position]
  | .index depth, _, _, _, _, _, _, indicesAgree => by
    rw [Atom.subst, Atom.eval, indicesAgree depth]
  | .select table position, parameter, index, indices, values, indexValues, naturalsAgree,
      indicesAgree => by
    rw [Atom.subst, Size.eval_select, Atom.eval,
      Size.eval_subst naturals position parameter index indices values indexValues naturalsAgree
        indicesAgree]
  | .sum body count, parameter, index, indices, values, indexValues, naturalsAgree,
      indicesAgree => by
    have counted := Size.eval_subst naturals count parameter index indices values indexValues
      naturalsAgree indicesAgree
    rw [Size.eval_split naturals indices] at counted
    rw [Atom.eval, ← counted, sumBelow_add, Atom.subst]
    generalize (count.subst parameter index).split = parts
    obtain ⟨number, ⟨terms⟩⟩ := parts
    have unfolded : ∀ place : Nat,
        (body.subst parameter
            (Size.with ((Size.mk terms).add (.literal place)) index)).eval naturals indices =
          body.eval values (((Size.mk terms).eval naturals indices + place) :: indexValues) :=
      fun place =>
        Size.eval_subst naturals body parameter _ indices values _ naturalsAgree fun depth => by
          cases depth with
          | zero => rw [Size.with, Size.eval_add, Size.eval_literal]; rfl
          | succ depth => rw [Size.with, indicesAgree depth]; rfl
    have residual : ∀ place : Nat,
        (body.subst (fun position => (parameter position).lift 1 0) (Size.under index)).eval
            naturals (place :: indices) =
          body.eval values (place :: indexValues) := fun place =>
      Size.eval_subst naturals body _ _ (place :: indices) values (place :: indexValues)
        (fun position => by
          have lifted := Size.eval_lift naturals 1 0 [] [place] indices rfl rfl
            (parameter position)
          simp only [List.nil_append, List.singleton_append] at lifted
          rw [lifted, naturalsAgree position])
        (Size.eval_under naturals indices indexValues index indicesAgree place)
    cases terms with
    | nil =>
      have zero : (Size.mk []).eval naturals indices = 0 := by rw [Size.eval_mk, Term.evalAll]
      simp only [Size.eval_sumOver, zero, sumBelow, Nat.add_zero]
      exact sumBelow_congr _ fun place _ => by
        have here := unfolded place
        rw [zero] at here
        exact here
    | cons term others =>
      simp only [Size.eval_add, Size.eval_sumOver, Size.eval_atom, Atom.eval]
      congr 1
      · exact sumBelow_congr _ fun place _ => unfolded place
      · exact sumBelow_congr _ fun place _ => residual place
termination_by structural atom => atom

end

/-- A size under binders of its own, with its natural parameters and the public naturals
beyond those binders replaced, read where the binders' naturals lead, is the size read at the
values of what replaces them. -/
theorem Size.eval_replace (parameter index : Nat → Size)
    (naturals outer values outerValues : List Nat)
    (naturalsAgree : ∀ position, (parameter position).eval naturals outer = values.getD position 0)
    (indicesAgree :
      ∀ position, (index position).eval naturals outer = outerValues.getD position 0)
    (inner : List Nat) (size : Size) :
    (size.replace parameter index inner.length).eval naturals (inner ++ outer) =
      size.eval values (inner ++ outerValues) := by
  have moved : ∀ replacement : Size,
      (replacement.lift inner.length 0).eval naturals (inner ++ outer) =
        replacement.eval naturals outer := fun replacement => by
    have lifted := Size.eval_lift naturals inner.length 0 [] inner outer rfl rfl replacement
    simpa only [List.nil_append] using lifted
  refine Size.eval_subst naturals size _ _ (inner ++ outer) values (inner ++ outerValues)
    (fun position => by rw [moved, naturalsAgree position]) fun depth => ?_
  simp only [List.getD_eq_getElem?_getD]
  by_cases below : depth < inner.length
  · simp only [below, ↓reduceIte]
    rw [Size.eval_index, List.getD_eq_getElem?_getD, List.getElem?_append_left below,
      List.getElem?_append_left below]
  · have above : inner.length ≤ depth := Nat.le_of_not_lt below
    simp only [below, ↓reduceIte]
    rw [moved, indicesAgree, List.getD_eq_getElem?_getD, List.getElem?_append_right above]

/-! ## Scope -/

/-- A natural parameter is in scope where its position is below the count of naturals. -/
theorem Size.wellScoped_parameter (naturals indices position : Nat) :
    (Size.parameter position).wellScoped naturals indices = decide (position < naturals) := by
  rw [Size.parameter, Size.atom, Size.wellScoped, Term.wellScopedAll, Term.wellScopedAll,
    Term.wellScoped, Atom.wellScopedAll, Atom.wellScopedAll, Atom.wellScoped, Size.zero,
    Size.wellScoped, Term.wellScopedAll]
  simp only [Bool.and_true]

/-- A literal is in scope everywhere. -/
theorem Size.wellScoped_literal (value naturals indices : Nat) :
    (Size.literal value).wellScoped naturals indices = true := by
  rw [Size.literal, Term.insert]
  split
  · rw [Size.wellScoped, Term.wellScopedAll]
  · rw [Size.wellScoped, Term.wellScopedAll, Term.wellScopedAll, Term.wellScoped,
      Atom.wellScopedAll, Size.zero, Size.wellScoped, Term.wellScopedAll]
    rfl

mutual

/-- A well-scoped size has one value at two lists of naturals and two lists of public naturals
that agree within its scope. -/
theorem Size.eval_congr (naturalCount : Nat) (naturals naturals' : List Nat)
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0) :
    (size : Size) → (indexCount : Nat) → (indices indices' : List Nat) →
      (∀ position < indexCount, indices.getD position 0 = indices'.getD position 0) →
      size.wellScoped naturalCount indexCount = true →
      size.eval naturals indices = size.eval naturals' indices'
  | .mk terms, indexCount, indices, indices', indicesAgree, inScope => by
    rw [Size.wellScoped] at inScope
    rw [Size.eval_mk, Size.eval_mk]
    exact Term.evalAll_congr naturalCount naturals naturals' naturalsAgree terms indexCount
      indices indices' indicesAgree inScope
termination_by structural size => size

/-- Well-scoped terms have one sum at lists that agree within their scope. -/
theorem Term.evalAll_congr (naturalCount : Nat) (naturals naturals' : List Nat)
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0) :
    (terms : List Term) → (indexCount : Nat) → (indices indices' : List Nat) →
      (∀ position < indexCount, indices.getD position 0 = indices'.getD position 0) →
      Term.wellScopedAll naturalCount indexCount terms = true →
      Term.evalAll naturals indices terms = Term.evalAll naturals' indices' terms
  | [], _, _, _, _, _ => by rw [Term.evalAll, Term.evalAll]
  | term :: rest, indexCount, indices, indices', indicesAgree, inScope => by
    rw [Term.wellScopedAll, Bool.and_eq_true] at inScope
    rw [Term.evalAll, Term.evalAll,
      Term.eval_congr naturalCount naturals naturals' naturalsAgree term indexCount indices
        indices' indicesAgree inScope.1,
      Term.evalAll_congr naturalCount naturals naturals' naturalsAgree rest indexCount indices
        indices' indicesAgree inScope.2]
termination_by structural terms => terms

/-- A well-scoped term has one value at lists that agree within its scope. -/
theorem Term.eval_congr (naturalCount : Nat) (naturals naturals' : List Nat)
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0) :
    (term : Term) → (indexCount : Nat) → (indices indices' : List Nat) →
      (∀ position < indexCount, indices.getD position 0 = indices'.getD position 0) →
      term.wellScoped naturalCount indexCount = true →
      term.eval naturals indices = term.eval naturals' indices'
  | .mk coefficient atoms exponent, indexCount, indices, indices', indicesAgree, inScope => by
    rw [Term.wellScoped, Bool.and_eq_true] at inScope
    rw [Term.eval, Term.eval,
      Atom.evalAll_congr naturalCount naturals naturals' naturalsAgree atoms indexCount indices
        indices' indicesAgree inScope.1,
      Size.eval_congr naturalCount naturals naturals' naturalsAgree exponent indexCount indices
        indices' indicesAgree inScope.2]
termination_by structural term => term

/-- Well-scoped atoms have one product at lists that agree within their scope. -/
theorem Atom.evalAll_congr (naturalCount : Nat) (naturals naturals' : List Nat)
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0) :
    (atoms : List Atom) → (indexCount : Nat) → (indices indices' : List Nat) →
      (∀ position < indexCount, indices.getD position 0 = indices'.getD position 0) →
      Atom.wellScopedAll naturalCount indexCount atoms = true →
      Atom.evalAll naturals indices atoms = Atom.evalAll naturals' indices' atoms
  | [], _, _, _, _, _ => by rw [Atom.evalAll, Atom.evalAll]
  | atom :: rest, indexCount, indices, indices', indicesAgree, inScope => by
    rw [Atom.wellScopedAll, Bool.and_eq_true] at inScope
    rw [Atom.evalAll, Atom.evalAll,
      Atom.eval_congr naturalCount naturals naturals' naturalsAgree atom indexCount indices
        indices' indicesAgree inScope.1,
      Atom.evalAll_congr naturalCount naturals naturals' naturalsAgree rest indexCount indices
        indices' indicesAgree inScope.2]
termination_by structural atoms => atoms

/-- A well-scoped atom has one value at lists that agree within its scope. -/
theorem Atom.eval_congr (naturalCount : Nat) (naturals naturals' : List Nat)
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0) :
    (atom : Atom) → (indexCount : Nat) → (indices indices' : List Nat) →
      (∀ position < indexCount, indices.getD position 0 = indices'.getD position 0) →
      atom.wellScoped naturalCount indexCount = true →
      atom.eval naturals indices = atom.eval naturals' indices'
  | .parameter position, _, _, _, _, inScope => by
    rw [Atom.wellScoped, decide_eq_true_eq] at inScope
    rw [Atom.eval, Atom.eval]
    exact naturalsAgree position inScope
  | .index depth, _, _, _, indicesAgree, inScope => by
    rw [Atom.wellScoped, decide_eq_true_eq] at inScope
    rw [Atom.eval, Atom.eval]
    exact indicesAgree depth inScope
  | .select values position, indexCount, indices, indices', indicesAgree, inScope => by
    rw [Atom.wellScoped] at inScope
    rw [Atom.eval, Atom.eval,
      Size.eval_congr naturalCount naturals naturals' naturalsAgree position indexCount indices
        indices' indicesAgree inScope]
  | .sum body count, indexCount, indices, indices', indicesAgree, inScope => by
    rw [Atom.wellScoped, Bool.and_eq_true] at inScope
    rw [Atom.eval, Atom.eval,
      Size.eval_congr naturalCount naturals naturals' naturalsAgree count indexCount indices
        indices' indicesAgree inScope.2]
    exact sumBelow_congr _ fun place _ =>
      Size.eval_congr naturalCount naturals naturals' naturalsAgree body (indexCount + 1)
        (place :: indices) (place :: indices')
        (fun | 0, _ => rfl | depth + 1, below => indicesAgree depth (by omega)) inScope.1
termination_by structural atom => atom

end

/-! ## More naturals in scope -/

mutual

/-- A size that is well scoped among some naturals is well scoped among more. -/
theorem Size.wellScoped_mono {naturalCount wider : Nat} (more : naturalCount ≤ wider) :
    (size : Size) → (indexCount : Nat) → size.wellScoped naturalCount indexCount = true →
      size.wellScoped wider indexCount = true
  | .mk terms, indexCount, inScope => by
    rw [Size.wellScoped] at inScope ⊢
    exact Term.wellScopedAll_mono more terms indexCount inScope
termination_by structural size => size

/-- Terms that are well scoped among some naturals are well scoped among more. -/
theorem Term.wellScopedAll_mono {naturalCount wider : Nat} (more : naturalCount ≤ wider) :
    (terms : List Term) → (indexCount : Nat) →
      Term.wellScopedAll naturalCount indexCount terms = true →
      Term.wellScopedAll wider indexCount terms = true
  | [], _, _ => by rw [Term.wellScopedAll]
  | term :: rest, indexCount, inScope => by
    rw [Term.wellScopedAll, Bool.and_eq_true] at inScope ⊢
    exact ⟨Term.wellScoped_mono more term indexCount inScope.1,
      Term.wellScopedAll_mono more rest indexCount inScope.2⟩
termination_by structural terms => terms

/-- A term that is well scoped among some naturals is well scoped among more. -/
theorem Term.wellScoped_mono {naturalCount wider : Nat} (more : naturalCount ≤ wider) :
    (term : Term) → (indexCount : Nat) → term.wellScoped naturalCount indexCount = true →
      term.wellScoped wider indexCount = true
  | .mk _ atoms exponent, indexCount, inScope => by
    rw [Term.wellScoped, Bool.and_eq_true] at inScope ⊢
    exact ⟨Atom.wellScopedAll_mono more atoms indexCount inScope.1,
      Size.wellScoped_mono more exponent indexCount inScope.2⟩
termination_by structural term => term

/-- Atoms that are well scoped among some naturals are well scoped among more. -/
theorem Atom.wellScopedAll_mono {naturalCount wider : Nat} (more : naturalCount ≤ wider) :
    (atoms : List Atom) → (indexCount : Nat) →
      Atom.wellScopedAll naturalCount indexCount atoms = true →
      Atom.wellScopedAll wider indexCount atoms = true
  | [], _, _ => by rw [Atom.wellScopedAll]
  | atom :: rest, indexCount, inScope => by
    rw [Atom.wellScopedAll, Bool.and_eq_true] at inScope ⊢
    exact ⟨Atom.wellScoped_mono more atom indexCount inScope.1,
      Atom.wellScopedAll_mono more rest indexCount inScope.2⟩
termination_by structural atoms => atoms

/-- An atom that is well scoped among some naturals is well scoped among more. -/
theorem Atom.wellScoped_mono {naturalCount wider : Nat} (more : naturalCount ≤ wider) :
    (atom : Atom) → (indexCount : Nat) → atom.wellScoped naturalCount indexCount = true →
      atom.wellScoped wider indexCount = true
  | .parameter position, _, inScope => by
    rw [Atom.wellScoped, decide_eq_true_eq] at inScope ⊢
    omega
  | .index depth, _, inScope => by
    rw [Atom.wellScoped] at inScope ⊢
    exact inScope
  | .select _ position, indexCount, inScope => by
    rw [Atom.wellScoped] at inScope ⊢
    exact Size.wellScoped_mono more position indexCount inScope
  | .sum body count, indexCount, inScope => by
    rw [Atom.wellScoped, Bool.and_eq_true] at inScope ⊢
    exact ⟨Size.wellScoped_mono more body (indexCount + 1) inScope.1,
      Size.wellScoped_mono more count indexCount inScope.2⟩
termination_by structural atom => atom

end

/-! ## A size that is positive by its form -/

/-- A size that is positive by its form is at least one at every value of its naturals. -/
theorem Size.one_le_of_positive (naturals indices : List Nat) {size : Size}
    (positive : size.positive = true) : 1 ≤ size.eval naturals indices := by
  cases size with
  | mk terms =>
    rw [Size.eval_mk]
    simp only [Size.positive, Size.terms] at positive
    induction terms with
    | nil => simp at positive
    | cons term rest step =>
      rw [Term.evalAll]
      simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne,
        ne_eq] at positive
      rcases positive with ⟨empty, nonzero⟩ | later
      · have here : 1 ≤ term.eval naturals indices := by
          rw [Term.eval_parts, empty, Atom.evalAll, Nat.mul_one]
          exact Nat.mul_pos (Nat.pos_of_ne_zero nonzero) (Nat.two_pow_pos _)
        omega
      · have there := step later
        omega

end

end Quod.Datum
