module

import Demonstrandum.Semantics.Spec.Signature

/-! A node of a process is typed by its declaration at its static values, and a declared
function has a typed meaning that is stated at the types a reader writes. -/

namespace DemonstrandumTests.Semantics.Signature

open Demonstrandum Quod.Datum

def field : Ty := .primitive key% "field"
def group : Ty := .primitive key% "group"

/-- An interpretation's carriers, by key. -/
def carrier (F G : Type) : Carriers := fun key =>
  if key = key% "field" then F else if key = key% "group" then G else Unit

def exp : FunctionDecl := ⟨key% "group.exp", ⟨0, []⟩, [group, field], group, false, false⟩
def mul : FunctionDecl := ⟨key% "group.mul", ⟨0, []⟩, [group, group], group, false, false⟩

/-- The product, as a function at the reader's type. -/
def product {G : Type} [Mul G] : G → G → G := (· * ·)

/-- An interpretation with two typed functions. Each entry applies a function that is stated at
the types of the reader: the entry's type, computed from the declaration, is those types by
evaluation. An instance is not found on the computed type (`left * right` in the entry is
refused), which is why a meaning is a function stated at the reader's types. -/
def interpretation (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) :
    Interpretation where
  carrier := carrier F G
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨(default : F)⟩
    · split
      · exact ⟨(default : G)⟩
      · exact ⟨()⟩
  coin := fun key => key = key% "field"
  functions := [
    ⟨exp, fun _ (base, exponent, ()) => some (power base exponent)⟩,
    ⟨mul, fun _ (left, right, ()) => some (product (G := G) left right)⟩]

/-- The meaning of a declared function, stated at the reader's types: the arguments are a `G`
and an `F`, the instance is found on `G`, and the equation holds by evaluation. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (base : G) (exponent : F) :
    (interpretation F G power).function exp ⟨[], []⟩ (base, exponent, ()) =
      some (power base exponent) := rfl

example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (left right : G) :
    (interpretation F G power).function mul ⟨[], []⟩ (left, right, ()) = some (left * right) :=
  rfl

/-- A declaration with no entry has no value. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (left right : G) :
    (interpretation F G power).function { mul with key := key% "group.other" } ⟨[], []⟩
      (left, right, ()) = none := rfl

/-- The interpreter calls a declared function on universal values. On values written from
typed ones it is the typed meaning, by evaluation here and by the theorem at any arguments. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (base : G) (exponent : F) :
    (interpretation F G power).apply exp ⟨[], []⟩
        [.primitive key% "group" base, .primitive key% "field" exponent] =
      some (.primitive key% "group" (power base exponent)) := rfl

example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G)
    (arguments : Arguments (interpretation F G power).carrier ⟨[], []⟩ mul.parameters) :
    (interpretation F G power).apply mul ⟨[], []⟩ (encodeAll _ _ arguments) =
      ((interpretation F G power).function mul ⟨[], []⟩ arguments).map (encode _ _) :=
  (interpretation F G power).apply_encodeAll mul ⟨[], []⟩ arguments

-- A value of another shape is no argument.
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (base : G) :
    (interpretation F G power).apply exp ⟨[], []⟩ [.primitive key% "group" base, .nat 3] = none :=
  rfl

/-! ## Nodes -/

/-- The reply of a coin at a type is a value of the type. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) :
    (operations (interpretation F G power)).Range
        ⟨Core.coin, ⟨[], [fun _ => .primitive key% "field"]⟩, ()⟩ = F := rfl

/-- A send carries a value of its type and replies with the empty tuple. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (sent : G) :
    (operations (interpretation F G power)).Range
        ⟨Core.send, ⟨[], [fun _ => .primitive key% "group"]⟩, (sent, ())⟩ = Unit := rfl

/-- A kind of oracle message whose length is a static parameter. -/
def codeword : KindDecl where
  key := key% "codeword"
  statics := ⟨1, [⟨0, false⟩]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []

/-- A query of a codeword of field elements at a round: it carries a handle at the round's
length and a position below that length, and replies with a field element. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (n i : Nat)
    (handle : Handle key% "codeword" [n / 2 ^ i]) (position : Fin (n / 2 ^ i)) :
    (operations (interpretation F G power)).Range
        ⟨codeword.operation .query, ⟨[n / 2 ^ i], [fun _ => .primitive key% "field"]⟩,
          (handle, position, ())⟩ = F := rfl

/-- The sender gives the whole codeword and gets the handle. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (n i : Nat) (word : Fin (n / 2 ^ i) → F) :
    (operations (interpretation F G power)).Range
        ⟨codeword.operation .send, ⟨[n / 2 ^ i], [fun _ => .primitive key% "field"]⟩, (word, ())⟩ =
      Handle key% "codeword" [n / 2 ^ i] := rfl

/-! ## Static values that meet a declaration -/

/-- A coin of field elements meets its declaration; a coin of the type with no value does not,
so no node of an interface asks a world for a value that does not exist. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) :
    (⟨Core.coin, ⟨[], [fun _ => .primitive key% "field"]⟩, ()⟩ :
      Operation (interpretation F G power)).Meets :=
  ⟨rfl, rfl, fun
    | 0, _, declared, _, _, _ => by
      cases declared
      simp [isCoin, interpretation]
    | _ + 1, _, declared, _, _, _ => by simp [Core.coin, Core.oneCoin] at declared, rfl⟩

/-- A coin whose type depends on the round: at round `i` of two, a number below `2 - i`. The
family is the written type read under the binder of the round; it takes no argument of its
own, and it is asked at no argument. The coin of the second round meets its declaration. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) :
    (⟨Core.coin,
        ⟨[], [Ty.family [] [] [1] (.bounded (.sub (.literal 2) (.index 0)))]⟩, ()⟩ :
      Operation (interpretation F G power)).Meets :=
  ⟨rfl, rfl, fun
    | 0, _, declared, _, arguments, arity => by
      cases declared
      cases arguments with
      | nil => rfl
      | cons _ _ => simp at arity
    | _ + 1, _, declared, _, _, _ => by simp [Core.coin, Core.oneCoin] at declared, rfl⟩

example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) :
    ¬ (⟨Core.coin, ⟨[], [fun _ => .variant []]⟩, ()⟩ :
      Operation (interpretation F G power)).Meets :=
  fun meets => by simpa [isCoin] using meets.coins 0 ⟨0, true⟩ rfl rfl [] rfl

example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) :
    ¬ (⟨Core.coin, ⟨[], [fun _ => .bounded 0]⟩, ()⟩ :
      Operation (interpretation F G power)).Meets :=
  fun meets => by simpa [isCoin] using meets.coins 0 ⟨0, true⟩ rfl rfl [] rfl

/-- A query of a codeword whose items have no value is no operation of an interface: nothing
could answer it. -/
example (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G) (n : Nat)
    (handle : Handle key% "codeword" [n]) (position : Fin n) :
    ¬ (⟨codeword.operation .query, ⟨[n], [fun _ => .variant []]⟩, (handle, position, ())⟩ :
      Operation (interpretation F G power)).Meets :=
  fun meets => Bool.noConfusion (show false = true from meets.reply)

end DemonstrandumTests.Semantics.Signature
