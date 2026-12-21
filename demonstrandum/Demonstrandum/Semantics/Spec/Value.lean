module

public import Quod.Datum.Ground

/-!
# Values

An interpretation gives each primitive type a Lean type. A value of the datum has two forms:
the universal one, which the interpreter computes on, and the typed one, which a readable
definition and an operation's argument and reply have. `encode` and `decode` go between them.

A typed value written in the universal form reads back as itself (`decode_encode`). So a
function that is stated at the reader's types acts on universal values by reading its arguments
and writing its result, and where the arguments were written from typed values the reading
goes away: the interpreter computes on one form of value, and an equation about a typed
function is stated at its types.

A sequence is an array in the universal form and a function of the position in the typed
one. One function goes from a computation for each position to a computation of the whole
(`collect`): it runs the positions in order into an array, and the function it returns reads
the array. Reading a sequence is this function where a computation may have no value, and
drawing one is this function where a computation draws. The kernel evaluates it, and compiled
it is linear in the length, with a read of a position in constant time.

A loop has one of two shapes. To its bound, it gives an item of every round, and so a
sequence: it is `collect` where the computation of a round also passes a state on (`rounds`).
Up to its bound, it ends at the first round that gives a result, and it gives no sequence
(`search`): the number of its rounds is known only when it has run, and a sequence has a
length that the naturals fix. A search does the rounds that it needs and no more.

This module needs the datum only: it imports nothing of the probability library.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The Lean type of each primitive type. -/
abbrev Carriers := Key → Type

/-- A value of any type. A bounded natural is a natural. A sequence, a tuple and a handle are
each a form of their own, so a value has the shape of one kind of type only. A handle holds
the kind, the naturals and the types of its message beside the name, as a primitive value
holds its key: it reads at the type of that kind at those naturals and types and at no
other. -/
inductive Val (carrier : Carriers) where
  | bool (value : Bool)
  | nat (value : Nat)
  | bytes (value : ByteArray)
  | primitive (key : Key) (value : carrier key)
  | sequence (items : Array (Val carrier))
  | tuple (items : List (Val carrier))
  | inject (position : Nat) (payload : Val carrier)
  | handle (kind : Key) (naturals : List Nat) (types : List GroundTy) (name : Nat)

/-- A handle of an oracle message of a kind at its naturals and types: the name of the
message in the run. The kind and what it is at are in the type, so a query through a handle
is typed at them, and so is what is behind it. -/
structure Handle (kind : Key) (naturals : List Nat) (types : List GroundTy) where
  name : Nat

mutual

/-- The Lean type of the values of a ground type. -/
def El (carrier : Carriers) : GroundTy → Type
  | .bool => Bool
  | .nat => Nat
  | .bounded bound => Fin bound
  | .bytes => ByteArray
  | .primitive key => carrier key
  | .sequence length item => (position : Fin length) → El carrier (item position)
  | .tuple items => ElAll carrier items
  | .variant cases => ElAny carrier cases
  | .handle kind naturals types => Handle kind naturals types
termination_by structural type => type

/-- The values of a tuple of ground types. -/
def ElAll (carrier : Carriers) : List GroundTy → Type
  | [] => Unit
  | type :: rest => El carrier type × ElAll carrier rest
termination_by structural types => types

/-- The values of a variant of ground types. -/
def ElAny (carrier : Carriers) : List GroundTy → Type
  | [] => Empty
  | type :: rest => El carrier type ⊕ ElAny carrier rest
termination_by structural types => types

end

/-! ## Equality of typed values

Whether two values of a ground type are equal is decided where it is decided for each primitive
type. The carrier of a primitive type is the mathematical object, and its equality is the
equality of the theory: a type of representations, where two values stand for one element, is
no carrier. Any two decisions of one equality agree, so what decides it is nothing to trust; it
is given so that the equality of two values can be computed. -/

mutual

/-- Equality of the values of a ground type is decidable where it is for each carrier. -/
def El.decEq (carrier : Carriers) (equal : (key : Key) → DecidableEq (carrier key)) :
    (type : GroundTy) → DecidableEq (El carrier type)
  | .bool => (inferInstance : DecidableEq Bool)
  | .nat => (inferInstance : DecidableEq Nat)
  | .bounded bound => (inferInstance : DecidableEq (Fin bound))
  | .bytes => (inferInstance : DecidableEq ByteArray)
  | .primitive key => equal key
  | .sequence length item => fun first second =>
    have each : ∀ position, Decidable (first position = second position) := fun position =>
      El.decEq carrier equal (item position) (first position) (second position)
    decidable_of_iff (∀ position, first position = second position)
      ⟨fun all => funext all, fun same position => congrFun same position⟩
  | .tuple items => ElAll.decEq carrier equal items
  | .variant cases => ElAny.decEq carrier equal cases
  | .handle kind naturals types => fun first second =>
    decidable_of_iff
      ((first : Handle kind naturals types).name = (second : Handle kind naturals types).name)
      ⟨fun names => by cases first; cases second; cases names; rfl, fun same => by rw [same]⟩
termination_by structural type => type

/-- Equality of the values of a tuple of ground types. -/
def ElAll.decEq (carrier : Carriers) (equal : (key : Key) → DecidableEq (carrier key)) :
    (types : List GroundTy) → DecidableEq (ElAll carrier types)
  | [] => (inferInstance : DecidableEq Unit)
  | type :: rest =>
    have : DecidableEq (El carrier type) := El.decEq carrier equal type
    have : DecidableEq (ElAll carrier rest) := ElAll.decEq carrier equal rest
    (inferInstance : DecidableEq (El carrier type × ElAll carrier rest))
termination_by structural types => types

/-- Equality of the values of a variant of ground types. -/
def ElAny.decEq (carrier : Carriers) (equal : (key : Key) → DecidableEq (carrier key)) :
    (types : List GroundTy) → DecidableEq (ElAny carrier types)
  | [] => fun first _ => nomatch first
  | type :: rest =>
    have : DecidableEq (El carrier type) := El.decEq carrier equal type
    have : DecidableEq (ElAny carrier rest) := ElAny.decEq carrier equal rest
    (inferInstance : DecidableEq (El carrier type ⊕ ElAny carrier rest))
termination_by structural types => types

end

/-! ## Between the two forms -/

/-- The positions from `length - remaining` on, each by its computation in order, after the
values in `collected` of the positions before them; the function that it returns reads the
array. -/
def collectFrom {m : Type → Type} [Monad m] {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → m (β position))
    (collected : Array ((position : Fin length) × β position)) :
    (remaining : Nat) → (within : remaining ≤ length) →
    (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    m ((position : Fin length) → β position)
  | 0, _, size, inOrder =>
    pure fun position =>
      have below : position.val < collected.size := by omega
      Fin.ext (inOrder position.val below) ▸ (collected[position.val]'below).2
  | remaining + 1, within, size, inOrder =>
    let next : Fin length := ⟨length - (remaining + 1), by omega⟩
    each next >>= fun value =>
      collectFrom each (collected.push ⟨next, value⟩) remaining (by omega)
        (by simp [size]; omega)
        (fun index below => by
          rw [Array.getElem_push]
          split
          · exact inOrder index _
          · simp [next] at below ⊢; omega)

/-- A value at each position from a computation at each position, in the order of the
positions. -/
def collect {m : Type → Type} [Monad m] (length : Nat) {β : Fin length → Type}
    (each : (position : Fin length) → m (β position)) : m ((position : Fin length) → β position) :=
  collectFrom each (Array.mkEmpty length) length (Nat.le_refl _) (by simp)
    (fun index below => by simp at below)

/-! ## The rounds of a loop -/

/-- A loop to its bound: the state through the rounds in order, and the item of each round.
It is `collect` where the computation of a round passes the state on. -/
def rounds {m : Type → Type} [Monad m] {σ : Type} (bound : Nat) {ι : Fin bound → Type}
    (body : (round : Fin bound) → σ → m (σ × ι round)) (initial : σ) :
    m (σ × ((round : Fin bound) → ι round)) :=
  Prod.swap <$> (collect (m := StateT σ m) bound fun round =>
    StateT.mk fun state => Prod.swap <$> body round state).run initial

/-- The rounds from `round` on of a loop up to its bound, `remaining` of them at most: the
state through the rounds until one gives a result. -/
def searchFrom {m : Type → Type} [Monad m] {σ ρ : Type} (body : Nat → σ → m (σ ⊕ ρ)) :
    (remaining round : Nat) → σ → m (σ ⊕ ρ)
  | 0, _, state => pure (.inl state)
  | remaining + 1, round, state =>
    body round state >>= fun
      | .inl next => searchFrom body remaining (round + 1) next
      | .inr result => pure (.inr result)

/-- A loop up to its bound: it ends at the first round that gives a result, with that
result; where no round does, with the state after the last round. -/
def search {m : Type → Type} [Monad m] {σ ρ : Type} (bound : Nat)
    (body : Nat → σ → m (σ ⊕ ρ)) (initial : σ) : m (σ ⊕ ρ) :=
  searchFrom body bound 0 initial

/-! ## The universal form of a typed value, and back -/

mutual

/-- The universal form of a typed value. -/
def encode (carrier : Carriers) : (type : GroundTy) → El carrier type → Val carrier
  | .bool, value => .bool value
  | .nat, value => .nat value
  | .bounded _, value => .nat value.val
  | .bytes, value => .bytes value
  | .primitive key, value => .primitive key value
  | .sequence _ item, value =>
    .sequence (Array.ofFn fun position => encode carrier (item position) (value position))
  | .tuple items, value => .tuple (encodeAll carrier items value)
  | .variant cases, value =>
    .inject (encodeAny carrier cases value).1 (encodeAny carrier cases value).2
  | .handle kind naturals types, value => .handle kind naturals types value.name
termination_by structural type => type

/-- The universal forms of the values of a tuple. -/
def encodeAll (carrier : Carriers) : (types : List GroundTy) → ElAll carrier types → List (Val carrier)
  | [], _ => []
  | type :: rest, (first, others) => encode carrier type first :: encodeAll carrier rest others
termination_by structural types => types

/-- The case of a value of a variant, and the universal form of its payload. -/
def encodeAny (carrier : Carriers) : (types : List GroundTy) → ElAny carrier types → Nat × Val carrier
  | [], value => nomatch value
  | type :: _, .inl value => (0, encode carrier type value)
  | _ :: rest, .inr value =>
    ((encodeAny carrier rest value).1 + 1, (encodeAny carrier rest value).2)
termination_by structural types => types

end

mutual

/-- The typed form of a value, where it has the shape of the type. -/
def decode (carrier : Carriers) : (type : GroundTy) → Val carrier → Option (El carrier type)
  | .bool, .bool value => some value
  | .nat, .nat value => some value
  | .bounded bound, .nat value => if below : value < bound then some ⟨value, below⟩ else none
  | .bytes, .bytes value => some value
  | .primitive key, .primitive found value =>
    if same : found = key then some (same ▸ value) else none
  | .sequence length item, .sequence items =>
    if size : items.size = length then
      collect length fun position =>
        decode carrier (item position) (items[position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
    else none
  | .tuple types, .tuple items => decodeAll carrier types items
  | .variant cases, .inject position payload => decodeAny carrier cases position payload
  | .handle kind naturals types, .handle found sizes held name =>
    if found = kind ∧ sizes = naturals ∧ GroundTy.sameAll held types = true then some ⟨name⟩
    else none
  | _, _ => none
termination_by structural type => type

/-- The typed forms of the values of a tuple. -/
def decodeAll (carrier : Carriers) : (types : List GroundTy) → List (Val carrier) → Option (ElAll carrier types)
  | [], [] => some ()
  | type :: rest, item :: items =>
    match decode carrier type item, decodeAll carrier rest items with
    | some first, some others => some (first, others)
    | _, _ => none
  | _, _ => none
termination_by structural types => types

/-- The typed form of a value of a variant, from its case and its payload. -/
def decodeAny (carrier : Carriers) : (types : List GroundTy) → Nat → Val carrier → Option (ElAny carrier types)
  | [], _, _ => none
  | type :: _, 0, payload => (decode carrier type payload).map .inl
  | _ :: rest, position + 1, payload => (decodeAny carrier rest position payload).map .inr
termination_by structural types => types

end

end

end Demonstrandum
