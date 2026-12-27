module

public import Demonstrandum.Semantics.Spec.Value

/-!
# Laws of values

What holds of the two forms of a value, and is no part of what a statement about code reads:
whether a universal value holds a handle; that the values of a sequence, each computed by
returning, are the sequence; that the interpreter's loop is the body at each round in order, the
state passed on (`rounds_eq_mapM`), and that a map of monads goes into its rounds (`rounds_map`);
and that a typed value, written in the universal form, reads back as itself.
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

/-- The values that `collectFrom` collects at a body that does not depend on the position's
type, as a list: those collected, then the body at each position left, in order. -/
theorem collectFrom_ofFn {n : Type → Type} [Monad n] [LawfulMonad n] {B : Type}
    {length : Nat} (each : Nat → n B) :
    (remaining : Nat) → (collected : Array ((_ : Fin length) × B)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (fun result => List.ofFn result) <$>
        collectFrom (β := fun _ => B) (fun position => each position.val) collected remaining
          within size inOrder =
      (fun rest => collected.toList.map Sigma.snd ++ rest) <$>
        (List.range' (length - remaining) remaining).mapM each
  | 0, collected, within, size, inOrder => by
    simp only [collectFrom, map_pure, List.range'_zero, List.mapM_nil, List.append_nil]
    congr 1
    apply List.ext_getElem
    · simp [size]
    · intro index below _
      simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]
      exact eq_of_heq (eqRec_heq (φ := fun _ => B) _ _)
  | remaining + 1, collected, within, size, inOrder => by
    simp only [collectFrom, map_bind]
    rw [List.range'_succ, List.mapM_cons, map_bind,
      show length - (remaining + 1) + 1 = length - remaining by omega]
    congr 1
    funext value
    rw [collectFrom_ofFn each remaining _ _ _ _, bind_pure_comp, Functor.map_map]
    congr 1
    funext rest
    simp

/-- **The interpreter's loop in order**: its state and the values of its rounds, as a list,
are the body at each round from the first, the state passed on. -/
theorem rounds_eq_mapM {m : Type → Type} [Monad m] [LawfulMonad m] {σ B : Type} (count : Nat)
    (body : Nat → σ → m (σ × B)) (initial : σ) :
    (fun result => (result.1, List.ofFn result.2)) <$>
        rounds count (ι := fun _ => B) (fun round state => body round.val state) initial =
      Prod.swap <$> ((List.range' 0 count).mapM fun round =>
        (StateT.mk fun state => Prod.swap <$> body round state : StateT σ m B)).run initial := by
  have collected := collectFrom_ofFn (n := StateT σ m) (length := count)
    (fun round => StateT.mk fun state => Prod.swap <$> body round state) count
    (Array.mkEmpty count) (Nat.le_refl _) (by simp) (fun index below => by simp at below)
  have empty : (Array.mkEmpty count : Array ((_ : Fin count) × B)).toList = [] := rfl
  simp only [empty, Nat.sub_self, List.map_nil, List.nil_append, id_map'] at collected
  have ran := congrArg (fun x => Prod.swap <$> StateT.run x initial) collected
  simp only [StateT.run_map, Functor.map_map] at ran
  unfold rounds collect
  simp only [Functor.map_map]
  exact ran

/-- A map of monads commutes with `collectFrom`: one induction on the rounds left. -/
theorem collectFrom_map {m n : Type → Type} [Monad m] [Monad n]
    (φ : ∀ {α : Type}, m α → n α)
    (φ_pure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (φ_bind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    {length : Nat} {β : Fin length → Type} (each : (position : Fin length) → m (β position)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    φ (collectFrom each collected remaining within size inOrder) =
      collectFrom (fun position => φ (each position)) collected remaining within size inOrder
  | 0, collected, within, size, inOrder => by
    simp only [collectFrom]
    exact φ_pure _
  | remaining + 1, collected, within, size, inOrder => by
    simp only [collectFrom]
    rw [φ_bind]
    congr 1
    funext value
    exact collectFrom_map φ φ_pure φ_bind each remaining _ _ _ _

/-- A map of monads lifted to a state monad. -/
private def liftState {m n : Type → Type} {σ : Type} (φ : ∀ {α : Type}, m α → n α) {α : Type}
    (x : StateT σ m α) : StateT σ n α :=
  fun state => φ (x state)

/-- A map of monads commutes with the interpreter's loop (`rounds`), at any number of rounds. -/
theorem rounds_map {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α)
    (φ_pure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (φ_bind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    {σ : Type} (bound : Nat) {ι : Fin bound → Type}
    (body : (round : Fin bound) → σ → m (σ × ι round)) (initial : σ) :
    φ (rounds bound body initial) =
      rounds bound (fun round state => φ (body round state)) initial := by
  have φ_map : ∀ {α β : Type} (f : α → β) (x : m α), φ (f <$> x) = f <$> φ x := by
    intro α β f x
    rw [map_eq_pure_bind, φ_bind, map_eq_pure_bind]
    simp only [φ_pure]
  have lifted := collectFrom_map (m := StateT σ m) (n := StateT σ n) (liftState φ)
    (fun a => by funext state; exact φ_pure _)
    (fun x f => by funext state; exact φ_bind _ _)
    (fun round => StateT.mk fun state => Prod.swap <$> body round state) bound
    (Array.mkEmpty bound) (Nat.le_refl _) (by simp) (fun index below => by simp at below)
  unfold rounds collect
  rw [φ_map]
  congr 1
  have := congrFun lifted initial
  simp only [liftState, StateT.run] at this ⊢
  rw [this]
  have key : (fun position => liftState (σ := σ) (fun {α} => φ)
      (StateT.mk fun state => Prod.swap <$> body position state) :
        (position : Fin bound) → StateT σ n (ι position)) =
      fun round => StateT.mk fun state => Prod.swap <$> φ (body round state) := by
    funext round
    funext state
    simp only [liftState, StateT.mk, φ_map]
  rw [key]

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
