module

@[expose] public section

/-!
Lists by type: the position of an item in a list, and lists of values of types.

A position (`Member`) names an item of a list: a call names a definition among the headers
before its caller by one. A list of values of types (`HList`) has one value of each type of a
list, of the type at its place. Nothing here is about a dialect or the vocabulary. Indexing
helpers and list lemmas are in `Program/ListsLemmas.lean`.
-/

namespace Zkc.Core

/-! ## Positions in a list -/

/-- An item of a list with its place: the definition among the headers before a caller that a
call names. -/
inductive Member {α : Type} : List α → α → Type where
  | head {a : α} {rest : List α} : Member (a :: rest) a
  | tail {a b : α} {rest : List α} : Member rest a → Member (b :: rest) a

section
variable {T : Type}

/-- The position, from the front. -/
def Member.index {Γ : List T} {a : T} : Member Γ a → Nat
  | .head => 0
  | .tail x => x.index + 1

end

/-! ## Lists of values of types -/

/-- A list of values of types: one value of each type of a list, of the type at its place. -/
inductive HList {α : Type} (V : α → Type) : List α → Type where
  | nil : HList V []
  | cons {a : α} {rest : List α} : V a → HList V rest → HList V (a :: rest)

/-- Every value of a list satisfies a predicate of its type. -/
def HList.All {α : Type} {V : α → Type} (P : ∀ a, V a → Prop) :
    {items : List α} → HList V items → Prop
  | [], .nil => True
  | _ :: _, .cons v rest => P _ v ∧ rest.All P

/-- The values of two lists, one after the other. -/
def HList.append {α : Type} {V : α → Type} :
    {as bs : List α} → HList V as → HList V bs → HList V (as ++ bs)
  | [], _, .nil, ys => ys
  | _ :: _, _, .cons x xs, ys => .cons x (xs.append ys)

/-- The values of a list that is two lists, as the values of each. -/
def HList.split {α : Type} {V : α → Type} :
    (as : List α) → {bs : List α} → HList V (as ++ bs) → HList V as × HList V bs
  | [], _, ys => (.nil, ys)
  | _ :: as, _, .cons x rest => let parts := HList.split as rest; (.cons x parts.1, parts.2)

end Zkc.Core
