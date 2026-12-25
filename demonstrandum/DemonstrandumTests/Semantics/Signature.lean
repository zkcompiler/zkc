module

import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Semantics.Spec.Signature
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Types.Size
import Quod.Datum.Check.Code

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
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

/-- The vocabulary of a unit: field elements can be drawn, group elements cannot. -/
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [inv, exp, mul]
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
def interpretation (F G : Type) [Inhabited F] [Inhabited G] [DecidableEq F] [DecidableEq G]
    [Mul G] (power : G → F → G)
    (inverse : F → Option F) : Interpretation vocabulary where
  checked := rfl
  equal := fun key => by
    unfold carrier
    split
    · infer_instance
    · split <;> infer_instance
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl
  carrier := carrier F G
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨(default : F)⟩
    · split
      · exact ⟨(default : G)⟩
      · exact ⟨()⟩
  functions :=
    ((.guarded rfl fun _ (value, ()) => inverse value : FunctionMeaning (carrier F G) inv),
     (.total fun _ (base, exponent, ()) => power base exponent : FunctionMeaning (carrier F G) exp),
     (.total fun _ (left, right, ()) => product (G := G) left right : FunctionMeaning (carrier F G) mul),
     ())

section

variable (F G : Type) [Inhabited F] [Inhabited G] [DecidableEq F] [DecidableEq G] [Mul G]
  (power : G → F → G)
  (inverse : F → Option F)

/-- The interpreter calls a function by its key on universal values. The result is the typed
meaning at the reader's types, by evaluation. -/
example (base : G) (exponent : F) :
    (interpretation F G power inverse).apply key% "group.exp" ⟨[], []⟩
        [.primitive key% "group" base, .primitive key% "field" exponent] =
      .ok (.primitive key% "group" (power base exponent)) := rfl

example (left right : G) :
    (interpretation F G power inverse).apply key% "group.mul" ⟨[], []⟩
        [.primitive key% "group" left, .primitive key% "group" right] =
      .ok (.primitive key% "group" (left * right)) := rfl

/-- A function with a domain condition has no value outside it: a stop, which is the end of
a run at values outside a domain. -/
example (value : F) :
    (interpretation F G power inverse).apply key% "field.inv" ⟨[], []⟩
        [.primitive key% "field" value] =
      (inDomain (inverse value)).map fun found =>
        (.primitive key% "field" found : Val (carrier F G)) :=
  rfl

/-- A key that the vocabulary does not declare has no function. -/
example : ((interpretation F G power inverse).function? key% "group.other").isNone = true := rfl

-- A value of another shape is no argument, and a key with no declaration is no function:
-- each is a fault, which is read off the code and is no stop of a run.
example (base : G) :
    (interpretation F G power inverse).apply key% "group.exp" ⟨[], []⟩
        [.primitive key% "group" base, .nat 3] = .error .fault := rfl
example (base : G) :
    (interpretation F G power inverse).apply key% "group.other" ⟨[], []⟩
        [.primitive key% "group" base] = .error .fault := rfl

/-- On arguments written from typed values the call is the typed meaning, at any arguments. -/
example (arguments : Arguments (carrier F G) ⟨[], []⟩ mul.parameters) :
    (interpretation F G power inverse).apply key% "group.mul" ⟨[], []⟩
        (encodeAll _ _ arguments) =
      .ok (encode (carrier F G) (.primitive key% "group")
        (product (G := G) arguments.1 arguments.2.1)) :=
  (interpretation F G power inverse).apply_encodeAll key% "group.mul" mul _ rfl ⟨[], []⟩ rfl
    arguments

/-! ## Two units at one vocabulary

A statement about code of two units is made at a vocabulary that holds the declarations of
both. Each unit gives the meanings of its own functions, and the meanings of the vocabulary's
functions are found among them. -/

/-- A second unit: one more function on the group. -/
def twice : FunctionDecl := ⟨key% "group.twice", ⟨0, []⟩, [group], group, false, false⟩

def extension : Vocabulary := ⟨[⟨key% "group", false⟩], [twice], [], []⟩

/-- The vocabulary of the statement: the declarations of both units, in the order of their
keys. -/
def whole : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [inv, exp, mul, twice]
  operations := []
  kinds := [codeword]

-- It holds each unit, and neither unit holds the other.
example : whole.holds vocabulary = true := by decide
example : whole.holds extension = true := by decide
example : vocabulary.holds extension = false := by decide
example : extension.holds vocabulary = false := by decide

-- A vocabulary that declares a key of a unit otherwise does not hold the unit: a function
-- with a domain condition where the unit has none, a type that can be drawn where the unit's
-- cannot.
example : ({ whole with functions := [inv, { twice with guarded := true }, exp, mul] }).holds
    extension = false := by decide
example : ({ whole with types := [⟨key% "field", true⟩, ⟨key% "group", true⟩] }).holds
    extension = false := by decide

-- A declaration found in a unit is found, the same, in every vocabulary that holds the unit:
-- a type, a function, and an operation of a kind of oracle message.
example (any : Vocabulary) (held : any.holds extension = true) :
    any.type? key% "group" = some ⟨key% "group", false⟩ :=
  Vocabulary.type?_of_holds held rfl
example (any : Vocabulary) (held : any.holds extension = true) :
    any.function? key% "group.twice" = some twice :=
  Vocabulary.function?_of_holds held rfl
example (any : Vocabulary) (held : any.holds vocabulary = true) :
    any.operation? (codeword.operation .query).key = some (codeword.operation .query) :=
  Vocabulary.operation?_of_holds held rfl

-- So a coin type of a unit is a coin type of every vocabulary that holds the unit.
example (any : Vocabulary) (held : any.holds vocabulary = true) :
    any.coinType key% "field" = true := by
  simp [Vocabulary.coinType, Vocabulary.type?_of_holds held (key := key% "field")
    (declaration := ⟨key% "field", true⟩) rfl]

-- Whether a type is a coin type is what its one declaration says.
example : (whole.coinType key% "field", whole.coinType key% "group",
    whole.coinType key% "other") = (true, false, false) := by decide

/-- What the first unit gives. -/
def firstUnit : Meanings (carrier F G) :=
  ⟨vocabulary.functions, (interpretation F G power inverse).functions⟩

/-- What the second unit gives, over the same carriers. -/
def secondUnit : Meanings (carrier F G) :=
  ⟨[twice], ((.total fun _ (value, ()) => product (G := G) value value :
    FunctionMeaning (carrier F G) twice), ())⟩

/-- A call at the vocabulary of the statement, with the meanings found among the units. -/
def callAtWhole (units : List (Meanings (carrier F G))) (key : Key)
    (arguments : List (Val (carrier F G))) : Option (Except Ending (Val (carrier F G))) :=
  (FunctionMeanings.ofUnits units whole.functions).map fun functions =>
    Interpretation.apply (vocabulary := whole)
      ⟨rfl, carrier F G, (interpretation F G power inverse).inhabited, functions,
        (interpretation F G power inverse).equal, DemonstrandumTests.unwritten _,
        Ranks.none _, ReadersAligned.of_check rfl⟩
      key ⟨[], []⟩ arguments

example (base : G) (exponent : F) :
    callAtWhole F G power inverse [firstUnit F G power inverse, secondUnit F G] key% "group.exp"
        [.primitive key% "group" base, .primitive key% "field" exponent] =
      some (.ok (.primitive key% "group" (power base exponent))) := rfl

example (value : G) :
    callAtWhole F G power inverse [firstUnit F G power inverse, secondUnit F G] key% "group.twice"
        [.primitive key% "group" value] =
      some (.ok (.primitive key% "group" (value * value))) := rfl

-- With a unit missing, and with a key given twice, the vocabulary has no interpretation
-- from the units.
example (value : G) :
    callAtWhole F G power inverse [firstUnit F G power inverse] key% "group.twice"
        [.primitive key% "group" value] = none := rfl
example (value : G) :
    callAtWhole F G power inverse [firstUnit F G power inverse, secondUnit F G, secondUnit F G]
        key% "group.twice" [.primitive key% "group" value] = none := rfl

/-! ## Nodes -/

/-- The reply of a coin at a type is a value of the type. -/
example :
    (operations (interpretation F G power inverse)).Range
        ⟨Core.coin, [], [.primitive key% "field"], rfl, ()⟩ = F := rfl

/-- A send carries a value of its type and replies with the empty tuple. -/
example (sent : G) :
    (operations (interpretation F G power inverse)).Range
        ⟨Core.send, [], [.primitive key% "group"], rfl, (sent, ())⟩ = Unit := rfl

/-- The static values of a codeword of field elements at a length. -/
def fieldsAt (length : Nat) : Statics := .ofTypes [length] [.primitive key% "field"]

/-- At a round with `r` rounds after it, a codeword of field elements of length `2 ^ (n + r)`
has a handle at that length and its positions below it. -/
example (n r : Nat) :
    ((fieldsAt (2 ^ (n + r))).ground codeword.handle,
        (fieldsAt (2 ^ (n + r))).ground codeword.index) =
      (.handle key% "codeword" [2 ^ (n + r)] [.primitive key% "field"],
        .bounded (2 ^ (n + r))) := by
  show (GroundTy.handle _ [(Size.parameter 0).eval [2 ^ (n + r)] []] _,
      GroundTy.bounded ((Size.parameter 0).eval [2 ^ (n + r)] [])) = _
  rw [Size.eval_parameter]
  rfl

/-- A query of a codeword of field elements at a round: it carries a handle at the round's
length and a position below that length, and replies with a field element. -/
example (n r : Nat)
    (handle : El (carrier F G) ((fieldsAt (2 ^ (n + r))).ground codeword.handle))
    (position : El (carrier F G) ((fieldsAt (2 ^ (n + r))).ground codeword.index)) :
    (operations (interpretation F G power inverse)).Range
        ⟨codeword.operation .query, [2 ^ (n + r)], [.primitive key% "field"], rfl,
          (handle, position, ())⟩ = F := rfl

/-- The sender gives the whole codeword and gets the handle. -/
example (n r : Nat) (word : El (carrier F G) ((fieldsAt (2 ^ (n + r))).ground codeword.payload)) :
    (operations (interpretation F G power inverse)).Range
        ⟨codeword.operation .send, [2 ^ (n + r)], [.primitive key% "field"], rfl, (word, ())⟩ =
      Handle key% "codeword" [2 ^ (n + r)] [.primitive key% "field"] := by
  show Handle _ [(Size.parameter 0).eval [2 ^ (n + r)] []] _ = _
  rw [Size.eval_parameter]
  rfl

/-- The interpreter builds a node from a key and universal values, or has the end of the run:
a fault where the code is not a node's: a value of another type, a type of another class, a
key with no declaration, a coin type with no value. -/
example (sent : G) :
    ((Operation.ofValues (interpretation F G power inverse) Core.send.key []
        [.primitive key% "group"] [.primitive key% "group" sent]).map (·.declaration)) =
      .ok Core.send := rfl

example :
    (Operation.ofValues (interpretation F G power inverse) Core.send.key []
        [.primitive key% "group"] [.nat 3]).map (·.declaration) = .error .fault := rfl
example :
    (Operation.ofValues (interpretation F G power inverse) Core.coin.key []
        [.nat] []).map (·.declaration) = .error .fault := rfl
example :
    (Operation.ofValues (interpretation F G power inverse) Core.coin.key []
        [.bounded 0] []).map (·.declaration) = .error .fault := rfl
example :
    (Operation.ofValues (interpretation F G power inverse) Core.coin.key []
        [.bounded 2] []).map (·.declaration) = .ok Core.coin := rfl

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

-- A coin of a sequence is a node where every position can be drawn: the last position of
-- three is a number below zero, and then a number below one.
example : [0, 1].map (fun more => admits vocabulary Core.coin []
    [.sequence 3 fun position => .bounded (2 - position.val + more)]) = [false, true] := rfl

-- What is said in plain is data: a send, a receive or a private message of a type that holds
-- a handle is no node, at any depth. A handle is opaque: it comes by the send of an oracle
-- message, and nothing that is said holds one.
example : admits vocabulary Core.send [] [.tuple [.bool, .primitive key% "group"]] = true := rfl
example : admits vocabulary Core.send [] [.handle key% "codeword" [4] [.bool]] = false := rfl
example : admits vocabulary Core.receive [] [.tuple [.bool, .handle key% "codeword" [4] [.bool]]] =
    false := rfl
example : admits vocabulary Core.receive []
    [.sequence 2 fun _ => .variant [.tuple [], .handle key% "codeword" [4] [.bool]]] = false := rfl
example : admits vocabulary Core.sendTo [0, 1] [.handle key% "codeword" [4] [.bool]] = false := rfl
example : GroundTy.isData (.sequence 3 fun position => .bounded position.val) = true := rfl
example : ofClass vocabulary.coinType .any (.handle key% "codeword" [4] [.bool]) = true := rfl

-- What an oracle message holds is data: a codeword of handles is no node, for any of the
-- kind's three operations.
example : [KindOperation.send, .receive, .query].map (fun operation =>
    admits vocabulary (codeword.operation operation) [4] [.handle key% "codeword" [4] [.bool]]) =
    [false, false, false] := rfl
example : admits vocabulary (codeword.operation .receive) [4] [.bool] = true := rfl

/-- A kind whose payload is a handle: an oracle inside an oracle. -/
def nested : KindDecl :=
  ⟨key% "nested", ⟨0, []⟩, .handle key% "codeword" [.literal 4] [.bool], .bool, .bool,
    key% "nested.at", ⟨[], []⟩⟩

-- A vocabulary with a kind that is not of data is not a checked one, so it has no
-- interpretation and no process is over it: no node decides it again.
example : ({ vocabulary with kinds := [nested, codeword] } : Vocabulary).check =
    .error (.type "kind") := rfl
example : ({ vocabulary with kinds := [{ codeword with statics := ⟨1, [.any]⟩ }] } :
    Vocabulary).check = .error (.type "kind") := rfl
example : vocabulary.check = .ok () := rfl

-- The kind of data, at a ground instance of data, holds data.
example : codeword.isData = true := rfl
-- An interpretation holds that its vocabulary was checked, so the same fact is read off any
-- interpretation, with nothing computed.
example (I : Interpretation vocabulary) : codeword.isData = true :=
  I.kind_isData (key := key% "codeword") rfl
example : GroundTy.isData ((Statics.ofTypes [4] [.bool]).ground codeword.payload) = true := rfl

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

/-! ## A checked vocabulary with a polymorphic result

The checked use at a Boolean must give a Boolean. There is no corresponding
obligation at an empty type, where no checked use exists. -/

/-- A value of the type argument, from nothing. -/
def point (guarded : Bool) : FunctionDecl :=
  ⟨key% "data.point", ⟨0, [⟨0, .data⟩]⟩, [], .parameter 0 [], guarded, false⟩

/-- The vocabulary of the one function. -/
def pointed (guarded : Bool) : Vocabulary := ⟨[], [point guarded], [], []⟩

/-- A definition that calls the function at a type. -/
def pointAt (guarded : Bool) (type : Ty) : Def where
  vocabulary := pointed guarded
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [], type, ⟨[], []⟩⟩
  body := .mk [.compute type (.function key% "data.point" ⟨[], [type]⟩ [])] 0

-- The vocabulary passes the check, and so does a use at a type with a value. A use at a type
-- with none is refused: no checked code reaches the static values that have no meaning.
example : (pointed false).check = .ok () := by decide +kernel
example : (pointAt false .bool).check = .ok () := by decide +kernel
example : (pointAt false (.variant [])).check = .error (.type "static family") := by
  decide +kernel

/-- Carriers of one value each. -/
def single : Carriers := fun _ => Unit

/-- Formats of the carriers of one value: nothing is written. -/
def singleFormats : Formats single where
  write := fun _ _ _ => ByteArray.empty
  read := fun _ _ bytes => some ((), bytes)

-- At a Boolean we can compute an answer. At other inhabited types choose a witness.
noncomputable def pick (type : GroundTy) : Option (El single type) :=
  if same : type = .bool then some (same.symm ▸ (false : El single .bool))
  else if has : type.hasValue then some (Classical.choice (nonemptyAt (carrier := single)
    (fun _ => ⟨()⟩) _ has)) else none

noncomputable def choosePoint : FunctionMeaning single (point false) where
  run := fun inputs _ => pick (inputs.values.ground (point false).result)
  defined := by
    intro inputs arguments total has
    unfold pick
    split
    · rfl
    · rfl

noncomputable def pointedMeaning : Interpretation (pointed false) where
  checked := by decide +kernel
  carrier := single
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := ⟨choosePoint, ()⟩
  formats := singleFormats
  readers := ReadersAligned.empty rfl

example : pointedMeaning.apply (point false).key (.ofTypes [] [.bool]) [] =
    .ok (.bool false) := rfl
example : pointedMeaning.apply (point false).key (.ofTypes [] [.variant []]) [] =
    .error .fault := rfl
example : pointedMeaning.apply (point false).key (.ofTypes [] []) [] = .error .fault := rfl
example : pointedMeaning.apply (point false).key (.ofTypes [1] [.bool]) [] = .error .fault := rfl

-- With a domain condition the function has a meaning, which has no value anywhere.
example : Interpretation (pointed true) where
  checked := by decide +kernel
  carrier := single
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := ⟨.guarded rfl fun _ _ => none, ()⟩
  formats := singleFormats
  readers := ReadersAligned.empty rfl

-- And so has the function that takes a value of the type: at a type with no value there is
-- no value to take.
example : Interpretation ⟨[], [{ point false with parameters := [.parameter 0 []] }], [], []⟩ where
  checked := by decide +kernel
  carrier := single
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := ⟨.total fun _ arguments => arguments.1, ()⟩
  formats := singleFormats
  readers := ReadersAligned.empty rfl

end DemonstrandumTests.Semantics.Signature
