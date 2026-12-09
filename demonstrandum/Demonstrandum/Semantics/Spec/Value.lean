module

public import Demonstrandum.Substrate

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

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The Lean type of each primitive type. -/
abbrev Carriers := Key → Type

/-- A value of any type. A bounded natural is a natural. A sequence, a tuple and a handle are
each a form of their own, so a value has the shape of one kind of type only. -/
inductive Val (carrier : Carriers) where
  | bool (value : Bool)
  | nat (value : Nat)
  | bytes (value : ByteArray)
  | primitive (key : Key) (value : carrier key)
  | sequence (items : List (Val carrier))
  | tuple (items : List (Val carrier))
  | inject (position : Nat) (payload : Val carrier)
  | handle (name : Nat)

/-- A handle of an oracle message of a kind at its naturals: the name of the message in the
run. The kind and the naturals are in the type, so a query through a handle is typed at them. -/
structure Handle (kind : Key) (naturals : List Nat) where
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
  | .handle kind naturals => Handle kind naturals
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

/-! ## Between the two forms -/

/-- A value at each position, where each position has one. -/
def allSome : (length : Nat) → {β : Fin length → Type} →
    ((position : Fin length) → Option (β position)) → Option ((position : Fin length) → β position)
  | 0, _, _ => some fun position => position.elim0
  | length + 1, _, each =>
    match each 0, allSome length fun position => each position.succ with
    | some first, some others => some (Fin.cases first others)
    | _, _ => none

theorem allSome_some : (length : Nat) → {β : Fin length → Type} →
    (value : (position : Fin length) → β position) →
      allSome length (fun position => some (value position)) = some value
  | 0, _, value => congrArg some (funext fun position => position.elim0)
  | length + 1, _, value => by
    rw [allSome, allSome_some length fun position => value position.succ]
    exact congrArg some (funext fun position => by cases position using Fin.cases <;> rfl)

mutual

/-- The universal form of a typed value. -/
def encode (carrier : Carriers) : (type : GroundTy) → El carrier type → Val carrier
  | .bool, value => .bool value
  | .nat, value => .nat value
  | .bounded _, value => .nat value.val
  | .bytes, value => .bytes value
  | .primitive key, value => .primitive key value
  | .sequence _ item, value =>
    .sequence (List.ofFn fun position => encode carrier (item position) (value position))
  | .tuple items, value => .tuple (encodeAll carrier items value)
  | .variant cases, value =>
    .inject (encodeAny carrier cases value).1 (encodeAny carrier cases value).2
  | .handle _ _, value => .handle value.name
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
    if size : items.length = length then
      allSome length fun position =>
        decode carrier (item position) (items[position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
    else none
  | .tuple types, .tuple items => decodeAll carrier types items
  | .variant cases, .inject position payload => decodeAny carrier cases position payload
  | .handle _ _, .handle name => some ⟨name⟩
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
    change (if size : (List.ofFn fun position =>
        encode carrier (item position) (value position)).length = length then
          allSome length fun position => decode carrier (item position)
            ((List.ofFn fun position => encode carrier (item position) (value position))[
              position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
        else none) = some value
    rw [dite_eq_left List.length_ofFn]
    refine (congrArg (allSome length) (funext fun position => ?_)).trans
      (allSome_some length value)
    rw [List.getElem_ofFn]
    exact decode_encode carrier (item position) (value position)
  | .tuple items, value => decodeAll_encodeAll carrier items value
  | .variant cases, value => decodeAny_encodeAny carrier cases value
  | .handle _ _, _ => rfl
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
