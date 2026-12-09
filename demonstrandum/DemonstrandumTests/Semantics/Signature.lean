module

import Demonstrandum.Semantics.Spec.Signature

/-! An interpretation gives each function of its vocabulary a typed meaning, stated at the
types a reader writes. A node of a process is a declaration of the vocabulary at static
values that it admits. -/

namespace DemonstrandumTests.Semantics.Signature

open Demonstrandum Quod.Datum

def field : Ty := .primitive key% "field"
def group : Ty := .primitive key% "group"

def exp : FunctionDecl := ⟨key% "group.exp", ⟨0, []⟩, [group, field], group, false, false⟩
def mul : FunctionDecl := ⟨key% "group.mul", ⟨0, []⟩, [group, group], group, false, false⟩

/-- The inverse of a field element: none at zero. -/
def inv : FunctionDecl := ⟨key% "field.inv", ⟨0, []⟩, [field], field, true, false⟩

/-- A kind of oracle message whose length is a static parameter. -/
def codeword : KindDecl where
  key := key% "codeword"
  statics := ⟨1, [.any]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []

/-- The vocabulary of a unit: field elements can be drawn, group elements cannot. -/
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [exp, mul, inv]
  operations := []
  kinds := [codeword]

/-- The carriers, by key. -/
def carrier (F G : Type) : Carriers := fun key =>
  if key = key% "field" then F else if key = key% "group" then G else Unit

/-- The product, as a function at the reader's type. -/
def product {G : Type} [Mul G] : G → G → G := (· * ·)

/-- The interpretation of the vocabulary: a meaning for each of its functions, in its order.
There is no other list of declarations, and a function that is declared without a domain
condition has a total meaning: `exp` and `mul` return a value, `inv` perhaps none. -/
def interpretation (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G)
    (inverse : F → Option F) : Interpretation vocabulary where
  carrier := carrier F G
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨(default : F)⟩
    · split
      · exact ⟨(default : G)⟩
      · exact ⟨()⟩
  functions :=
    ((fun _ (base, exponent, ()) => power base exponent : FunctionMeaning (carrier F G) exp),
     (fun _ (left, right, ()) => product (G := G) left right : FunctionMeaning (carrier F G) mul),
     (fun _ (value, ()) => inverse value : FunctionMeaning (carrier F G) inv), ())

section

variable (F G : Type) [Inhabited F] [Inhabited G] [Mul G] (power : G → F → G)
  (inverse : F → Option F)

/-- The interpreter calls a function by its key on universal values. The result is the typed
meaning at the reader's types, by evaluation. -/
example (base : G) (exponent : F) :
    (interpretation F G power inverse).apply key% "group.exp" ⟨[], []⟩
        [.primitive key% "group" base, .primitive key% "field" exponent] =
      some (.primitive key% "group" (power base exponent)) := rfl

example (left right : G) :
    (interpretation F G power inverse).apply key% "group.mul" ⟨[], []⟩
        [.primitive key% "group" left, .primitive key% "group" right] =
      some (.primitive key% "group" (left * right)) := rfl

/-- A function with a domain condition has no value outside it. -/
example (value : F) :
    (interpretation F G power inverse).apply key% "field.inv" ⟨[], []⟩
        [.primitive key% "field" value] =
      (inverse value).map fun found => (.primitive key% "field" found : Val (carrier F G)) :=
  rfl

/-- A key that the vocabulary does not declare has no function. -/
example : ((interpretation F G power inverse).function? key% "group.other").isNone = true := rfl

-- A value of another shape is no argument.
example (base : G) :
    (interpretation F G power inverse).apply key% "group.exp" ⟨[], []⟩
        [.primitive key% "group" base, .nat 3] = none := rfl

/-- On arguments written from typed values the call is the typed meaning, at any arguments. -/
example (arguments : Arguments (carrier F G) ⟨[], []⟩ mul.parameters) :
    (interpretation F G power inverse).apply key% "group.mul" ⟨[], []⟩
        (encodeAll _ _ arguments) =
      some (encode (carrier F G) (.primitive key% "group")
        (product (G := G) arguments.1 arguments.2.1)) :=
  (interpretation F G power inverse).apply_encodeAll key% "group.mul" mul _ rfl rfl ⟨[], []⟩
    arguments

/-! ## Two units together -/

/-- A second unit: one more function on the group. -/
def twice : FunctionDecl := ⟨key% "group.twice", ⟨0, []⟩, [group], group, false, false⟩

def extension : Vocabulary := ⟨[], [twice], [], []⟩

/-- The two units over one assignment of carriers: each gives the meanings of its own
functions, and a key of either is called. -/
def both : Interpretation (together vocabulary extension) :=
  Interpretation.together (carrier F G) (interpretation F G power inverse).inhabited
    (interpretation F G power inverse).functions
    ((fun _ (value, ()) => product (G := G) value value : FunctionMeaning (carrier F G) twice), ())

example (base : G) (exponent : F) :
    (both F G power inverse).apply key% "group.exp" ⟨[], []⟩
        [.primitive key% "group" base, .primitive key% "field" exponent] =
      some (.primitive key% "group" (power base exponent)) := rfl

example (value : G) :
    (both F G power inverse).apply key% "group.twice" ⟨[], []⟩ [.primitive key% "group" value] =
      some (.primitive key% "group" (value * value)) := rfl

/-! ## Nodes -/

/-- The reply of a coin at a type is a value of the type. -/
example :
    (operations (interpretation F G power inverse)).Range
        ⟨Core.coin, [], [.primitive key% "field"], rfl, ()⟩ = F := rfl

/-- A send carries a value of its type and replies with the empty tuple. -/
example (sent : G) :
    (operations (interpretation F G power inverse)).Range
        ⟨Core.send, [], [.primitive key% "group"], rfl, (sent, ())⟩ = Unit := rfl

/-- A query of a codeword of field elements at a round: it carries a handle at the round's
length and a position below that length, and replies with a field element. -/
example (n i : Nat) (handle : Handle key% "codeword" [n / 2 ^ i]) (position : Fin (n / 2 ^ i)) :
    (operations (interpretation F G power inverse)).Range
        ⟨codeword.operation .query, [n / 2 ^ i], [.primitive key% "field"], rfl,
          (handle, position, ())⟩ = F := rfl

/-- The sender gives the whole codeword and gets the handle. -/
example (n i : Nat) (word : Fin (n / 2 ^ i) → F) :
    (operations (interpretation F G power inverse)).Range
        ⟨codeword.operation .send, [n / 2 ^ i], [.primitive key% "field"], rfl, (word, ())⟩ =
      Handle key% "codeword" [n / 2 ^ i] := rfl

/-- The interpreter builds a node from a key and universal values, or has none. -/
example (sent : G) :
    ((Operation.ofValues? (interpretation F G power inverse) Core.send.key []
        [.primitive key% "group"] [.primitive key% "group" sent]).map (·.declaration)) =
      some Core.send := rfl

example :
    (Operation.ofValues? (interpretation F G power inverse) Core.send.key []
        [.primitive key% "group"] [.nat 3]).isNone = true := rfl

end

/-! ## What is a node

One decidable fact says whether a declaration at static values is a node. -/

-- A coin of a coin type is a node; of a type that cannot be drawn, it is none.
example : admits vocabulary Core.coin [] [.primitive key% "field"] = true := rfl
example : admits vocabulary Core.coin [] [.primitive key% "group"] = false := rfl
example : admits vocabulary Core.coin [] [.variant []] = false := rfl
example : admits vocabulary Core.coin [] [.bounded 0] = false := rfl

-- A coin whose type depends on the round is, at each round, a coin at a ground type: at
-- round 1 of 2, a number below 2 - 1.
example : admits vocabulary Core.coin [] [.bounded (2 - 1)] = true := rfl
example : admits vocabulary Core.coin [] [.bounded (2 - 2)] = false := rfl

-- Static values of another number are no node.
example : admits vocabulary Core.coin [] [] = false := rfl
example : admits vocabulary Core.coin [3] [.bool] = false := rfl

-- A query of a codeword whose items have no value is no node: nothing could answer it.
example (n : Nat) : admits vocabulary (codeword.operation .query) [n] [.variant []] = false := rfl

-- A declaration that is not the vocabulary's own for its key is no node: a copy with another
-- reply, and a declaration of a key that nothing declares.
example : admits vocabulary { Core.send with reply := .bool } [] [.bool] = false := rfl
example :
    admits vocabulary ⟨.declared key% "other", ⟨0, []⟩, [], .bool⟩ [] [] = false := rfl

end DemonstrandumTests.Semantics.Signature
