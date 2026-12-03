module

public import Zkc.Core.Program.Lists

@[expose] public section

/-!
Lookup helpers and lemmas on `Member`, `HList`, `List.range` and `List.filterMap`.

Separated from the base types in `Program/Lists.lean`.
-/

namespace Zkc.Core

section
variable {T : Type}

/-- The item at a position. -/
def Member.atIndex : (Γ : List T) → Nat → Option ((t : T) × Member Γ t)
  | [], _ => none
  | t :: _, 0 => some ⟨t, .head⟩
  | _ :: Γ, n + 1 => (Member.atIndex Γ n).map fun found => ⟨found.1, .tail found.2⟩

/-- The item at the position of an item is that item, at that position. -/
theorem Member.atIndex_index : ∀ {Γ : List T} {a : T} (x : Member Γ a),
    Member.atIndex Γ x.index = some ⟨a, x⟩
  | _ :: _, _, .head => rfl
  | _ :: _, _, .tail x => by
      simp only [Member.index, Member.atIndex, Member.atIndex_index x, Option.map_some]

/-- The position of an item found at a position is that position. -/
theorem Member.index_of_atIndex :
    ∀ {Γ : List T} {n : Nat} {a : T} {x : Member Γ a},
      Member.atIndex Γ n = some ⟨a, x⟩ → x.index = n
  | [], _, _, _, found => nomatch found
  | _ :: _, 0, _, _, found => by
      simp only [Member.atIndex, Option.some.injEq] at found
      cases found
      rfl
  | _ :: Γ, n + 1, _, _, found => by
      simp only [Member.atIndex, Option.map_eq_some_iff] at found
      obtain ⟨⟨_, y⟩, located, same⟩ := found
      cases same
      simp only [Member.index, Member.index_of_atIndex located]

end

/-- The values of a list that is two lists, split and put together, are the values. -/
theorem split_append {α : Type} {F : α → Type} :
    ∀ (as : List α) {bs : List α} (xs : HList F (as ++ bs)),
      (HList.split as xs).1.append (HList.split as xs).2 = xs
  | [], _, _ => rfl
  | _ :: as, _, .cons x rest => by
      simp only [HList.split, HList.append, split_append as rest]

/-- Every value of a list with a first value satisfies a predicate exactly when the first does
and every other does. -/
theorem HList.all_cons {α : Type} {F : α → Type} {P : ∀ a, F a → Prop} {a : α} {rest : List α}
    {v : F a} {vs : HList F rest} : (HList.cons v vs).All P ↔ P a v ∧ vs.All P := Iff.rfl

/-- A list of values of one type is that one value. -/
theorem HList.one {α : Type} {F : α → Type} {a : α} :
    ∀ (vs : HList F [a]), ∃ v, vs = .cons v .nil
  | .cons v .nil => ⟨v, rfl⟩

/-- A list of values of two types is those two values. -/
theorem HList.two {α : Type} {F : α → Type} {a b : α} :
    ∀ (vs : HList F [a, b]), ∃ u v, vs = .cons u (.cons v .nil)
  | .cons u (.cons v .nil) => ⟨u, v, rfl⟩

/-- A list of values of three types is those three values. -/
theorem HList.three {α : Type} {F : α → Type} {a b c : α} :
    ∀ (vs : HList F [a, b, c]), ∃ u v w, vs = .cons u (.cons v (.cons w .nil))
  | .cons u (.cons v (.cons w .nil)) => ⟨u, v, w, rfl⟩

/-! ## The numbers below a bound -/

/-- The numbers below a bound are distinct: the roles of a protocol, which are its numbers. -/
theorem distinctBelow : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    refine List.nodup_append.mpr
      ⟨distinctBelow n, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro i earlier j last same
    have jn := List.mem_singleton.mp last
    exact (Nat.ne_of_lt (List.mem_range.mp earlier)) (same.trans jn)

/-- Two selections that agree on a list's members select the same of it. -/
theorem filterMap_agree {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: rest, same => by
      rw [List.filterMap_cons, List.filterMap_cons, same a List.mem_cons_self,
        filterMap_agree fun b inside => same b (List.mem_cons_of_mem _ inside)]

end Zkc.Core
