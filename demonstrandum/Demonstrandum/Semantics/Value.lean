module

public import Demonstrandum.Semantics.Spec.Value

/-!
# Laws of values

What holds of the two forms of a value, and is no part of what a statement about code reads:
whether a universal value holds a handle; that the values of a sequence, each computed by
returning, are the sequence; and that a typed value, written in the universal form, reads back
as itself.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

mutual

/-- Whether a universal value holds a handle, at any depth. -/
def Val.holdsHandle {carrier : Carriers} : Val carrier → Bool
  | .bool _ | .nat _ | .bytes _ | .primitive _ _ => false
  | .sequence ⟨items⟩ => Val.anyHoldsHandle items
  | .tuple items => Val.anyHoldsHandle items
  | .inject _ payload => payload.holdsHandle
  | .handle _ _ _ _ => true
termination_by structural value => value

/-- Whether a value of a list holds a handle. -/
def Val.anyHoldsHandle {carrier : Carriers} : List (Val carrier) → Bool
  | [] => false
  | value :: rest => value.holdsHandle || Val.anyHoldsHandle rest
termination_by structural values => values

end

end

public section

/-- The second part of a pair whose parts are known. -/
theorem second_of_eq {length : Nat} {β : Fin length → Type}
    (pair : (position : Fin length) × β position) (position : Fin length) (value : β position)
    (known : pair = ⟨position, value⟩) (first : pair.1 = position) : first ▸ pair.2 = value := by
  subst known; rfl

theorem collectFrom_pure {m : Type → Type} [Monad m] [LawfulMonad m] {length : Nat}
    {β : Fin length → Type} (value : (position : Fin length) → β position) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (held : ∀ (index : Nat) (below : index < collected.size) (inside : index < length),
      collected[index]'below = ⟨⟨index, inside⟩, value ⟨index, inside⟩⟩) →
    collectFrom (m := m) (fun position => pure (value position)) collected remaining within
      size inOrder = pure value
  | 0, collected, within, size, inOrder, held => by
    simp only [collectFrom]
    congr 1; funext position
    exact second_of_eq _ position (value position) (held position.val (by omega) position.isLt) _
  | remaining + 1, collected, within, size, inOrder, held => by
    simp only [collectFrom, pure_bind]
    apply collectFrom_pure value remaining
    intro index below inside
    rw [Array.getElem_push]
    split
    · exact held index _ inside
    · have last : index = length - (remaining + 1) := by simp at below; omega
      subst last; rfl

/-- Where each position's computation only returns a value, the whole returns those values. -/
theorem collect_pure {m : Type → Type} [Monad m] [LawfulMonad m] {length : Nat}
    {β : Fin length → Type} (value : (position : Fin length) → β position) :
    collect (m := m) length (fun position => pure (value position)) = pure value :=
  collectFrom_pure value length _ _ _ _ (fun index below => by simp at below)

mutual

/-- A typed value, written in the universal form, reads back as itself. -/
@[simp] theorem decode_encode (carrier : Carriers) :
    (type : GroundTy) → (value : El carrier type) →
      decode carrier type (encode carrier type value) = some value
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .bounded _, value => dite_eq_left value.isLt
  | .bytes, _ => rfl
  | .primitive _, _ => dite_eq_left rfl
  | .sequence length item, value => by
    change (if size : (Array.ofFn fun position =>
        encode carrier (item position) (value position)).size = length then
          collect length fun position => decode carrier (item position)
            ((Array.ofFn fun position => encode carrier (item position) (value position))[
              position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
        else none) = some value
    rw [dite_eq_left Array.size_ofFn]
    refine (congrArg (collect length) (funext fun position => ?_)).trans
      (collect_pure (m := Option) value)
    rw [Array.getElem_ofFn]
    exact decode_encode carrier (item position) (value position)
  | .tuple items, value => decodeAll_encodeAll carrier items value
  | .variant cases, value => decodeAny_encodeAny carrier cases value
  | .handle _ _ types, _ => ite_eq_left ⟨rfl, rfl, GroundTy.sameAll_self types⟩
termination_by structural type => type

@[simp] theorem decodeAll_encodeAll (carrier : Carriers) :
    (types : List GroundTy) → (values : ElAll carrier types) →
      decodeAll carrier types (encodeAll carrier types values) = some values
  | [], _ => rfl
  | type :: rest, (first, others) => by
    change (match decode carrier type (encode carrier type first),
        decodeAll carrier rest (encodeAll carrier rest others) with
      | some first, some others => some (first, others)
      | _, _ => none) = some (first, others)
    rw [decode_encode carrier type first, decodeAll_encodeAll carrier rest others]
termination_by structural types => types

@[simp] theorem decodeAny_encodeAny (carrier : Carriers) :
    (types : List GroundTy) → (value : ElAny carrier types) →
      decodeAny carrier types (encodeAny carrier types value).1 (encodeAny carrier types value).2 =
        some value
  | [], value => nomatch value
  | type :: _, .inl value => by
    change (decode carrier type (encode carrier type value)).map Sum.inl = some (.inl value)
    rw [decode_encode carrier type value]
    rfl
  | _ :: rest, .inr value => by
    change (decodeAny carrier rest (encodeAny carrier rest value).1
      (encodeAny carrier rest value).2).map Sum.inr = some (.inr value)
    rw [decodeAny_encodeAny carrier rest value]
    rfl
termination_by structural types => types

end

end

end Demonstrandum
