module

public import Demonstrandum.Semantics.Unsized.Shape
public import Demonstrandum.Semantics.Unsized.Size
public import Demonstrandum.Semantics.Spec.Eval

/-!
# Typed code, and the function that it is

Code names a value by its position and says no type where it uses one. *Typed code* (`Block`) is
code with the shape of each value beside it, so what it computes is a function that is defined by
recursion on it (`Block.value`): the function has no case for a value of another form, and at given
typed code it unfolds to the function that an author would write. A loop is the recursion `stateAt`
over its rounds, and a call is the function of what is called.

Typed code holds no carrier, so whether it is given code is a closed question (`Function.is`), which
the kernel decides.

**It covers a part of code**, and `Function.is` is false of the rest.

- Its statements are computations, calls and loops: no branch, exit, operation or search, and
  nothing that runs under a package.
- Its values are truth values, naturals, bytes, values of a primitive type, sequences and tuples. A
  variant, a handle and a type parameter have no shape.
- It calls the functions of a table, which take naturals and no type, and of the core the four that
  `Expr` names and the three of truth values (`truths`).
- Of what is written out it has truth values and naturals. A size as a value is outside, as bytes
  are that are written out.
- The definition has no naturals of an instance, and neither it nor what it calls has a family of
  types.
-/

namespace Demonstrandum.Unsized

open Quod.Datum

@[expose] public section

/-! ## Values in scope -/

/-- A place in a list, with what is there. -/
inductive Has {α : Type} : List α → α → Type
  | here {one : α} {rest : List α} : Has (one :: rest) one
  | there {other one : α} {rest : List α} (place : Has rest one) : Has (other :: rest) one

/-- The number of a place. -/
def Has.position {α : Type} {one : α} : {all : List α} → Has all one → Nat
  | _, .here => 0
  | _, .there place => place.position + 1

/-- The place with a number, where `one` is what the list has there. -/
def Has.at {α : Type} {one : α} : {all : List α} → (number : Nat) → all[number]? = some one →
    Has all one
  | _ :: _, 0, found => Option.some.inj found ▸ .here
  | _ :: _, number + 1, found => .there (Has.at number found)

/-- The value at a place of a scope. -/
def Has.value {carrier : Carriers} {shape : Shape} : {scope : List Shape} → Has scope shape →
    Shape.Values carrier scope → shape.Value carrier
  | _, .here, values => values.1
  | _, .there place, values => place.value values.2

/-- A place in a scope for each of some shapes. -/
inductive Args (scope : List Shape) : List Shape → Type
  | none : Args scope []
  | more {shape : Shape} {rest : List Shape} (first : Has scope shape) (others : Args scope rest) :
      Args scope (shape :: rest)

theorem of_valuesAt_cons {α : Type} {values : List α} {number : Nat} {rest : List Nat}
    {found : List α} (are : valuesAt values (number :: rest) = some found) :
    ∃ first others, values[number]? = some first ∧ valuesAt values rest = some others ∧
      found = first :: others := by
  cases first : values[number]? with
  | none => simp [valuesAt, first] at are
  | some value =>
    cases others : valuesAt values rest with
    | none => simp [valuesAt, first, others] at are
    | some more => exact ⟨value, more, rfl, rfl, by simpa [valuesAt, first, others] using are.symm⟩

/-- The places with given numbers, where `shapes` is what the scope has there. -/
def Args.at {scope : List Shape} : (numbers : List Nat) → {shapes : List Shape} →
    valuesAt scope numbers = some shapes → Args scope shapes
  | [], [], _ => .none
  | number :: rest, shape :: shapes, found =>
    have both : scope[number]? = some shape ∧ valuesAt scope rest = some shapes := by
      obtain ⟨_, _, one, more, same⟩ := of_valuesAt_cons found
      obtain ⟨rfl, rfl⟩ := List.cons.inj same
      exact ⟨one, more⟩
    .more (.at number both.1) (Args.at rest both.2)
  | [], _ :: _, found => nomatch found
  | _ :: _, [], found => absurd found fun found => by
      obtain ⟨_, _, _, _, same⟩ := of_valuesAt_cons found
      cases same

/-- The numbers of the places. -/
def Args.positions {scope : List Shape} : {shapes : List Shape} → Args scope shapes → List Nat
  | _, .none => []
  | _, .more first others => first.position :: others.positions

/-- The values at the places. -/
def Args.value {carrier : Carriers} {scope : List Shape} (values : Shape.Values carrier scope) :
    {shapes : List Shape} → Args scope shapes → Shape.Values carrier shapes
  | _, .none => ()
  | _, .more first others => (first.value values, others.value values)

/-- What a round has in scope beside the state: an item of each of some sequences, that of the last
sequence nearest, and then the scope around the loop. -/
inductive Over (scope : List Shape) : List Shape → Type
  | none : Over scope scope
  | more {inner : List Shape} {item : Shape} (before : Over scope inner)
      (sequence : Has scope (.sequence item)) : Over scope (item :: inner)

/-- The numbers of the places of the sequences. -/
def Over.positions {scope : List Shape} : {inner : List Shape} → Over scope inner → List Nat
  | _, .none => []
  | _, .more before sequence => before.positions ++ [sequence.position]

/-- What a round has in scope beside the state. -/
def Over.value {carrier : Carriers} {scope : List Shape} (values : Shape.Values carrier scope)
    (round : Nat) : {inner : List Shape} → Over scope inner → Shape.Values carrier inner
  | _, .none => values
  | _, .more before sequence => (sequence.value values round, before.value values round)

/-- Values put onto a scope one by one, the last one nearest. -/
def onto {carrier : Carriers} : (shapes : List Shape) → {scope : List Shape} →
    Shape.Values carrier shapes → Shape.Values carrier scope →
      Shape.Values carrier (shapes.reverseAux scope)
  | [], _, _, scope => scope
  | _ :: rest, _, values, scope => onto rest values.2 (values.1, scope)

/-! ## Functions of a vocabulary -/

/-- A function of a vocabulary with the shapes of its types. -/
structure Primitive where
  key : Key
  parameters : List Shape
  result : Shape

/-- What functions of a vocabulary are, each at the values of its sizes. -/
def Primitive.Values (carrier : Carriers) : List Primitive → Type
  | [] => Unit
  | one :: rest =>
    (List Nat → Shape.Values carrier one.parameters → one.result.Value carrier) ×
      Primitive.Values carrier rest

/-- The function at a place, at its sizes and its arguments. These stand in the cases, because an
argument that is left outside of a `match` is gone through again at each step of an unfolding. -/
def Has.function {carrier : Carriers} {one : Primitive} : {table : List Primitive} →
    Has table one → Primitive.Values carrier table →
      List Nat → Shape.Values carrier one.parameters → one.result.Value carrier
  | _, .here, values, sizes, arguments => values.1 sizes arguments
  | _, .there place, values, sizes, arguments => place.function values.2 sizes arguments

/-- The functions of the core on truth values alone. -/
def truths : List Primitive :=
  [⟨Core.boolOr.key, [.bool, .bool], .bool⟩, ⟨Core.boolAnd.key, [.bool, .bool], .bool⟩,
    ⟨Core.boolNot.key, [.bool], .bool⟩]

/-- What these are. -/
def truthValues (carrier : Carriers) : Primitive.Values carrier truths :=
  (fun _ two => two.1 || two.2.1, fun _ two => two.1 && two.2.1, fun _ one => !one.1, ())

/-! ## Equality of values with no sequence -/

/-- A shape with no sequence in it, whose values are compared part by part. -/
inductive Flat : Shape → Type
  | bool : Flat .bool
  | nat : Flat .nat
  | bytes : Flat .bytes
  | primitive {key : Key} : Flat (.primitive key)
  | unit : Flat (.tuple [])
  | pair {shape : Shape} {rest : List Shape} (first : Flat shape) (others : Flat (.tuple rest)) :
      Flat (.tuple (shape :: rest))

/-- Equality of the values of such a shape is decided as it is for each carrier. The two values
stand in the cases, as the arguments of a function do. -/
def Flat.decEq {carrier : Carriers} (equal : (key : Key) → DecidableEq (carrier key)) :
    {shape : Shape} → Flat shape → (first second : shape.Value carrier) → Decidable (first = second)
  | _, .bool, first, second => (inferInstance : DecidableEq Bool) first second
  | _, .nat, first, second => (inferInstance : DecidableEq Nat) first second
  | _, .bytes, first, second => (inferInstance : DecidableEq ByteArray) first second
  | _, .primitive, first, second => equal _ first second
  | _, .unit, first, second => (inferInstance : DecidableEq Unit) first second
  | _, .pair (shape := shape) (rest := rest) one others, first, second =>
    have : DecidableEq (shape.Value carrier) := one.decEq equal
    have : DecidableEq (Shape.Values carrier rest) := others.decEq equal
    (inferInstance : DecidableEq (shape.Value carrier × Shape.Values carrier rest)) first second

/-! ## Typed code -/

/-- An expression with the shapes of the values that it reads. -/
inductive Expr (table : List Primitive) (scope : List Shape) : Shape → Type
  /-- A function of the vocabulary. -/
  | function {one : Primitive} (which : Has table one) (sizes : List Size)
      (arguments : Args scope one.parameters) : Expr table scope one.result
  /-- A function of truth values. -/
  | truth {one : Primitive} (which : Has truths one) (arguments : Args scope one.parameters) :
      Expr table scope one.result
  /-- The item of a sequence after `before` items and before `after` items. -/
  | get {item : Shape} (before after : Size) (sequence : Has scope (.sequence item)) :
      Expr table scope item
  /-- Two sequences as one, with their lengths. -/
  | append {item : Shape} (firstLength secondLength : Size)
      (first second : Has scope (.sequence item)) : Expr table scope (.sequence item)
  /-- A sequence as `rows` rows of `width` items. -/
  | chunks {item : Shape} (rows width : Size) (sequence : Has scope (.sequence item)) :
      Expr table scope (.sequence (.sequence item))
  /-- Whether two values with no sequence in them are equal. -/
  | equal {shape : Shape} (flat : Flat shape) (first second : Has scope shape) :
      Expr table scope .bool
  | natural (value : Nat) : Expr table scope .nat
  | boolean (value : Bool) : Expr table scope .bool
  | tuple {items : List Shape} (values : Args scope items) : Expr table scope (.tuple items)
  | part {items : List Shape} {shape : Shape} (whole : Has scope (.tuple items))
      (which : Has items shape) : Expr table scope shape
  /-- A sequence that is written by its items, of which there is one. -/
  | list {item : Shape} (first : Has scope item) (others : List (Has scope item)) :
      Expr table scope (.sequence item)

/-- Statements in order and the place of their result, with the shapes of the values in scope. -/
inductive Block (table : List Primitive) : List Shape → Shape → Type
  | result {scope : List Shape} {shape : Shape} (place : Has scope shape) : Block table scope shape
  | compute {scope : List Shape} {first shape : Shape} (value : Expr table scope first)
      (rest : Block table (first :: scope) shape) : Block table scope shape
  | call {scope parameters : List Shape} {first shape : Shape}
      (callee : Block table (parameters.reverseAux []) first) (sizes : List Size)
      (arguments : Args scope parameters) (rest : Block table (first :: scope) shape) :
      Block table scope shape
  | loop {scope inner : List Shape} {state item shape : Shape} (bound : Size)
      (initial : Has scope state) (over : Over scope inner)
      (body : Block table (state :: inner) (.tuple [state, item]))
      (rest : Block table (.tuple [state, .sequence item] :: scope) shape) :
      Block table scope shape

/-- A definition as typed code. -/
structure Function (table : List Primitive) where
  parameters : List Shape
  result : Shape
  body : Block table (parameters.reverseAux []) result

/-! ## The function -/

/-- The items of a list that has one: past the end it is the first, so a list of one item is that
item at every place. -/
def listed {α : Type} (first : α) : List α → Nat → α
  | [], _ => first
  | others, place => ((first :: others)[place]?).getD first

/-- What stands past the end of a sequence of truth values (`Shape.other`). -/
scoped instance : Zero Bool := ⟨false⟩

/-- What stands past the end of a sequence of bytes. -/
scoped instance : Zero ByteArray := ⟨.empty⟩

/-- The items of a sequence that has a length, and zero past its end. -/
def nth {α : Type} [Zero α] {count : Nat} (items : Fin count → α) (place : Nat) : α :=
  if below : place < count then items ⟨place, below⟩ else 0

/-- The state after some rounds, of which each gives the next state. -/
def stateAt {σ : Type} (step : Nat → σ → σ) (first : σ) : Nat → σ
  | 0 => first
  | done + 1 => step done (stateAt step first done)

section

variable {carrier : Carriers} {table : List Primitive} (functions : Primitive.Values carrier table)
  (equal : (key : Key) → DecidableEq (carrier key))

/-- What an expression is, at the values in scope. -/
def Expr.value {scope : List Shape} (naturals indices : List Nat)
    (values : Shape.Values carrier scope) : {shape : Shape} → Expr table scope shape →
      shape.Value carrier
  | _, .function which sizes arguments =>
    which.function functions (sizes.map (·.tidy naturals indices)) (arguments.value values)
  | _, .truth which arguments => which.function (truthValues carrier) [] (arguments.value values)
  | _, .get before _ sequence => sequence.value values (before.tidy naturals indices)
  | _, .append length _ first second => fun place =>
    if place < length.tidy naturals indices then first.value values place
    else second.value values (place - length.tidy naturals indices)
  | _, .chunks _ width sequence => fun row place =>
    sequence.value values (row * width.tidy naturals indices + place)
  | _, .equal flat first second =>
    @decide (first.value values = second.value values) (flat.decEq equal _ _)
  | _, .natural value => value
  | _, .boolean value => value
  | _, .tuple items => items.value values
  | _, .part whole which => which.value (whole.value values)
  | _, .list first others => listed (first.value values) (others.map (·.value values))

/-- **What typed code is**, at the values in scope. -/
def Block.value : {scope : List Shape} → {shape : Shape} → Block table scope shape →
    (naturals indices : List Nat) → Shape.Values carrier scope → shape.Value carrier
  | _, _, .result place, _, _, values => place.value values
  | _, _, .compute value rest, naturals, indices, values =>
    rest.value naturals indices (value.value functions equal naturals indices values, values)
  | _, _, .call callee sizes arguments rest, naturals, indices, values =>
    rest.value naturals indices
      (callee.value (sizes.map (·.tidy naturals indices)) [] (onto _ (arguments.value values) ()),
        values)
  | _, _, .loop (state := state) (item := item) bound initial over body rest, naturals, indices,
      values =>
    let count := bound.tidy naturals indices
    let round (done : Nat) (held : state.Value carrier) :
        (Shape.tuple [state, item]).Value carrier :=
      body.value naturals (done :: (count - done - 1) :: indices) (held, over.value values done)
    let held := stateAt (fun done held => (round done held).1) (initial.value values)
    rest.value naturals indices
      ((held count, (fun done => (round done (held done)).2.1), ()), values)

/-- **The function that a definition is**, at the values of its naturals and its parameters. -/
def Function.value (function : Function table) (naturals : List Nat)
    (values : Shape.Values carrier function.parameters) : function.result.Value carrier :=
  function.body.value functions equal naturals [] (onto _ values ())

end

/-! ## Whether typed code is given code -/

/-- Whether an expression with shapes is a written one. -/
def Expr.fits {table : List Primitive} {scope : List Shape} : {shape : Shape} →
    Expr table scope shape → Expression → Bool
  | _, .function (one := one) _ sizes arguments, .function key statics positions =>
    decide (key = one.key ∧ statics.naturals = sizes ∧ statics.families.length = 0 ∧
      positions = arguments.positions)
  | _, .truth (one := one) _ arguments, .function key statics positions =>
    decide (key = one.key ∧ statics.naturals = [] ∧ statics.families.length = 0 ∧
      positions = arguments.positions)
  | _, .get before after sequence, .function key statics positions =>
    decide (key = Core.sequenceGet.key ∧ statics.naturals = [before, after] ∧
      statics.families.length = 1 ∧ positions = [sequence.position])
  | _, .append one other first second, .function key statics positions =>
    decide (key = Core.sequenceAppend.key ∧ statics.naturals = [one, other] ∧
      statics.families.length = 1 ∧ positions = [first.position, second.position])
  | _, .chunks rows width sequence, .function key statics positions =>
    decide (key = Core.sequenceChunks.key ∧ statics.naturals = [rows, width] ∧
      statics.families.length = 1 ∧ positions = [sequence.position])
  | _, .equal _ first second, .function key statics positions =>
    decide (key = Core.dataEq.key ∧ statics.naturals = [] ∧
      statics.families.length = 1 ∧ positions = [first.position, second.position])
  | _, .natural value, .natural (.literal found) => decide (found = value)
  | _, .boolean value, .boolean found => decide (found = value)
  | _, .tuple items, .tuple positions => decide (positions = items.positions)
  | _, .part whole which, .project found position =>
    decide (found = whole.position ∧ position = which.position)
  | _, .list first others, .sequence positions =>
    decide (positions = (first :: others).map (·.position))
  | _, _, _ => false

/-- The body of a definition with no naturals and no family of its own, with what fills its
slots. -/
def bodyOf : Resolved → Option (Body × List (Resolved × List Size))
  | .mk code 0 [] _ slots _ => some (code.body, slots)
  | _ => none

/-- The statements of what fills a slot, with the place of their result and what fills its own
slots, where it is a definition with no naturals and no family of its own. -/
def calledAt (slots : List (Resolved × List Size)) (slot : Nat) :
    Option (List Statement × Nat × List (Resolved × List Size)) :=
  match slots[slot]? with
  | some (filler, []) =>
    match bodyOf filler with
    | some (.mk statements last, inner) => some (statements, last, inner)
    | none => none
  | _ => none

/-- Whether typed code is statements in order with the place of their result, where `slots` fill
the slots that the statements call. -/
def Block.fits {table : List Primitive} : {scope : List Shape} → {shape : Shape} →
    Block table scope shape → List (Resolved × List Size) → List Statement → Nat → Bool
  | _, _, .result place, _, [], last => decide (last = place.position)
  | _, _, .compute value rest, slots, .compute _ found :: others, last =>
    value.fits found && rest.fits slots others last
  | _, _, .call callee sizes arguments rest, slots, .call _ slot given positions :: others, last =>
    (match calledAt slots slot with
      | some (body, place, inner) => callee.fits inner body place
      | none => false) &&
      decide (given = sizes ∧ positions = arguments.positions) && rest.fits slots others last
  | _, _, .loop bound initial over body rest, slots,
      .loop _ rounds _ start read _ (.mk inner place) :: others, last =>
    decide (rounds = bound ∧ start = initial.position ∧ read = over.positions) &&
      body.fits slots inner place && rest.fits slots others last
  | _, _, _, _, _, _ => false

/-- **Whether a definition as typed code is a definition in hand**: its shapes are those of the
types that the definition declares, and its statements are those of the body. -/
def Function.is {table : List Primitive} (function : Function table) (program : Resolved) : Bool :=
  Shape.ofAll function.parameters program.signature.parameters &&
    function.result.of program.signature.result &&
    match bodyOf program with
    | some (.mk statements last, slots) => function.body.fits slots statements last
    | none => false

end

end Demonstrandum.Unsized
