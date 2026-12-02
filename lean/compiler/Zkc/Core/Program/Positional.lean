module

public import Zkc.Core.Program.Context

@[expose] public section

/-!
The context of inputs by position.

Code that reads its inputs by position is a term in the context that binds the inputs of the
types given to the names `0, 1, 2, …` in order (`Ctx.positional`), and it runs on the
environment of their values in order (`Env.positional`). This is the one such context of the
core.
-/

namespace Zkc.Core

section
variable {T : Type}

/-- The names `start, start + 1, …`, one for each of the types, in order. -/
def Names.counting (start : Name) : (types : List T) → Names types
  | [] => .nil
  | _ :: rest => .cons start (Names.counting (start + 1) rest)

/-- The context that binds inputs of the types given to the names `0, 1, 2, …` in order: a
name is the position of its input. -/
def Ctx.positional (types : List T) : Ctx T := Ctx.empty.extend (Names.counting 0 types)

/-- What a context extended by the names counted from `start` has at a name: the type at the
name's position among them when it is one of them, and otherwise what the context had. -/
theorem Ctx.find?_extend_counting : ∀ (types : List T) (Γ : Ctx T) (start name : Nat),
    (Γ.extend (Names.counting start types)).find? name =
      if start ≤ name ∧ name < start + types.length then types[name - start]?
      else Γ.find? name
  | [], Γ, start, name => by
      have outside : ¬ (start ≤ name ∧ name < start + 0) := by omega
      simp only [Names.counting, Ctx.extend, List.length_nil, outside, ↓reduceIte]
  | τ :: rest, Γ, start, name => by
      simp only [Names.counting, Ctx.extend, Ctx.find?_extend_counting rest, Ctx.find?_insert,
        List.length_cons]
      by_cases below : name < start
      · have outside : ¬ (start ≤ name ∧ name < start + (rest.length + 1)) := by omega
        have outsideRest : ¬ (start + 1 ≤ name ∧ name < start + 1 + rest.length) := by omega
        have other : name ≠ start := by omega
        simp only [outside, outsideRest, other, ↓reduceIte]
      · by_cases here : name = start
        · subst here
          have outsideRest : ¬ (name + 1 ≤ name ∧ name < name + 1 + rest.length) := by omega
          simp only [outsideRest, ↓reduceIte, Nat.le_refl, Nat.sub_self,
            List.getElem?_cons_zero, true_and]
          have inside : name < name + (rest.length + 1) := by omega
          simp only [inside, ↓reduceIte]
        · have position : name - start = (name - (start + 1)) + 1 := by omega
          have atLeast : start ≤ name := by omega
          simp only [here, ↓reduceIte, position, List.getElem?_cons_succ, atLeast, true_and]
          by_cases inside : name < start + 1 + rest.length
          · have inside' : name < start + (rest.length + 1) := by omega
            have atLeast' : start + 1 ≤ name := by omega
            simp only [inside, inside', atLeast', true_and, ↓reduceIte]
          · have outside' : ¬ name < start + (rest.length + 1) := by omega
            simp only [inside, outside', and_false, ↓reduceIte]

/-- The context of inputs by position has at each position the type of the input there, and
nothing past the last. -/
theorem Ctx.find?_positional (types : List T) (position : Nat) :
    (Ctx.positional types).find? position = types[position]? := by
  rw [Ctx.positional, Ctx.find?_extend_counting, Ctx.find?_empty, Nat.zero_add]
  by_cases inside : position < types.length
  · rw [ite_eq_left ⟨Nat.zero_le position, inside⟩, Nat.sub_zero]
  · rw [ite_eq_right fun both => inside both.2]
    exact (List.getElem?_eq_none (Nat.le_of_not_lt inside)).symm

/-- The environment of inputs by position, from their values in order. -/
def Env.positional {V : T → Type} {types : List T} (values : HList V types) :
    Env V (Ctx.positional types) :=
  Env.empty.extend (Names.counting 0 types) values

end

end Zkc.Core
