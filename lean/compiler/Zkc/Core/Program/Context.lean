module

public import Zkc.Core.Program.Identity
public import Zkc.Core.Program.Lists
public import Zkc.Core.Program.NatMap

@[expose] public section

/-!
Contexts whose variables are names.

A context is the names in scope with their types: a finite map behind a small interface
(`Ctx.empty`, `Ctx.find?`, `Ctx.insert`, `Ctx.find?_empty`, `Ctx.find?_insert`) backed by
`NatMap` (`Program/NatMap.lean`).

A variable is a name that the context has at its type: its only data is the name. A binding
carries the names that it binds, one per type, and extends the context by them. An environment
gives the value of every name in scope; one value changes its type along an equation, in
`Env.insert`, and nowhere else. Structural context rules, variable reindexing, and environment
agreement lemmas are in `Program/ContextLemmas.lean`.
-/

namespace Zkc.Core

/-- The names in scope with their types. -/
structure Ctx (T : Type) where
  map : NatMap T

namespace Ctx
variable {T : Type}

/-- No name in scope. -/
def empty : Ctx T := ⟨.leaf⟩

/-- The type of a name in scope. -/
def find? (Γ : Ctx T) (name : Name) : Option T := Γ.map.find name

/-- The context with a name bound to a type; a name bound before is bound anew. -/
def insert (Γ : Ctx T) (name : Name) (τ : T) : Ctx T := ⟨Γ.map.insert name τ⟩

theorem find?_empty (name : Name) : (empty : Ctx T).find? name = none := rfl

theorem find?_insert (Γ : Ctx T) (bound : Name) (τ : T) (name : Name) :
    (Γ.insert bound τ).find? name = if name = bound then some τ else Γ.find? name :=
  NatMap.find_insert Γ.map bound τ name

end Ctx

/-! ## Names of a binding, variables, environments -/

section
variable {T : Type}

/-- One name for each of the types. -/
abbrev Names (types : List T) : Type := HList (fun _ : T => Name) types

/-- The names, as a list. -/
def Names.toList : {types : List T} → Names types → List Name
  | [], .nil => []
  | _ :: _, .cons name rest => name :: Names.toList rest

/-- The names of a list, one for each of the types, when there are as many. -/
def Names.ofList : (types : List T) → List Name → Option (Names types)
  | [], [] => some .nil
  | _ :: types, name :: names => (Names.ofList types names).map fun rest => .cons name rest
  | _, _ => none

/-- The context with the names bound to the types, in order: a later name is bound anew. -/
def Ctx.extend (Γ : Ctx T) : {types : List T} → Names types → Ctx T
  | [], .nil => Γ
  | τ :: _, .cons name rest => (Γ.insert name τ).extend rest

/-- A variable: a name that the context has at the type. -/
structure Var (Γ : Ctx T) (τ : T) where
  name : Name
  typed : Γ.find? name = some τ

/-- The names of variables. -/
def HList.names {Γ : Ctx T} : {items : List T} → HList (Var Γ) items → List Name
  | [], .nil => []
  | _ :: _, .cons x rest => x.name :: HList.names rest

/-- The values of the names in scope. -/
def Env (V : T → Type) (Γ : Ctx T) : Type :=
  ∀ (name : Name) (τ : T), Γ.find? name = some τ → V τ

variable {V : T → Type}

/-- The value of a variable. -/
def Env.get {Γ : Ctx T} {τ : T} (env : Env V Γ) (x : Var Γ τ) : V τ := env x.name τ x.typed

/-- The values of variables. -/
def Env.all {Γ : Ctx T} (env : Env V Γ) : {items : List T} → HList (Var Γ) items → HList V items
  | [], .nil => .nil
  | _ :: _, .cons x rest => .cons (env.get x) (env.all rest)

/-- No value: no name is in scope. -/
def Env.empty : Env V (Ctx.empty : Ctx T) :=
  fun name _ found => nomatch (Ctx.find?_empty (T := T) name).symm.trans found

/-- The values with one more name bound. This is the one place where a value changes its
type along an equation. -/
def Env.insert {Γ : Ctx T} (env : Env V Γ) (bound : Name) {τ : T} (v : V τ) :
    Env V (Γ.insert bound τ) :=
  fun name σ found =>
    if same : name = bound then
      cast (congrArg V (Option.some.inj
        ((ite_eq_left same).symm.trans ((Ctx.find?_insert Γ bound τ name).symm.trans found)))) v
    else
      env name σ ((ite_eq_right same).symm.trans ((Ctx.find?_insert Γ bound τ name).symm.trans found))

/-- The values with the names of a binding bound to its values. -/
def Env.extend {Γ : Ctx T} (env : Env V Γ) :
    {types : List T} → (bound : Names types) → HList V types → Env V (Γ.extend bound)
  | [], .nil, .nil => env
  | _ :: _, .cons name rest, .cons v vs => (env.insert name v).extend rest vs

end

end Zkc.Core
