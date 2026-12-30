module

public import Demonstrandum.Semantics.Unsized.Means
import Demonstrandum.Semantics.Checked.Iteration
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Steps

/-!
# Decisions as typed code

The decision of a protocol is code that may reject: where a check does not hold it ends with no
value. *A decision as typed code* (`Judged`) is typed code with checks, with calls of decisions and
with loops whose rounds may reject, and what it computes is a value or nothing (`Judged.value`).
Where it is a definition in hand (`Judgement.is`) that the check passes, the definition gives that
value, and rejects where there is none (`Judgement.meaning_eq`).

It covers a part of the decisions. A check is the only branch that it has, and its loops make no
items. A decision that asks a query, that stops, or that goes on in both arms of a branch is
outside, and `Judgement.is` is false of it.
-/

namespace Demonstrandum.Unsized

open Quod.Datum

@[expose] public section

/-! ## Typed code that may reject -/

/-- Statements in order and the place of their result, where a statement may reject. -/
inductive Judged (table : List Primitive) : List Shape → Shape → Type
  | result {scope : List Shape} {shape : Shape} (place : Has scope shape) : Judged table scope shape
  | compute {scope : List Shape} {first shape : Shape} (value : Expr table scope first)
      (rest : Judged table (first :: scope) shape) : Judged table scope shape
  /-- A call of code that gives a value. -/
  | call {scope parameters : List Shape} {first shape : Shape}
      (callee : Block table (parameters.reverseAux []) first) (sizes : List Size)
      (arguments : Args scope parameters) (rest : Judged table (first :: scope) shape) :
      Judged table scope shape
  /-- A call of a decision. -/
  | ask {scope parameters : List Shape} {first shape : Shape}
      (callee : Judged table (parameters.reverseAux []) first) (sizes : List Size)
      (arguments : Args scope parameters) (rest : Judged table (first :: scope) shape) :
      Judged table scope shape
  /-- A check of a truth value: the code goes on where it is true and rejects where it is false. -/
  | demand {scope : List Shape} {shape : Shape} (subject : Has scope .bool)
      (rest : Judged table (.tuple [] :: scope) shape) : Judged table scope shape
  /-- A loop whose rounds may reject. It makes no items. -/
  | loop {scope inner : List Shape} {state shape : Shape} (bound : Size)
      (initial : Has scope state) (over : Over scope inner)
      (body : Judged table (state :: inner) (.tuple [state, .tuple []]))
      (rest : Judged table (.tuple [state, .sequence (.tuple [])] :: scope) shape) :
      Judged table scope shape

/-- A definition that may reject, as typed code. -/
structure Judgement (table : List Primitive) where
  parameters : List Shape
  result : Shape
  body : Judged table (parameters.reverseAux []) result

/-! ## The value, or none -/

/-- The state after some rounds, of which each gives the next state or none. -/
def passAt {σ : Type} (step : Nat → σ → Option σ) (first : σ) : Nat → Option σ
  | 0 => some first
  | done + 1 => (passAt step first done).bind (step done)

section

variable {carrier : Carriers} {table : List Primitive} (functions : Primitive.Values carrier table)
  (equal : (key : Key) → DecidableEq (carrier key))

/-- **What a decision as typed code gives**, at the values in scope: what `next` gives at the value
of its result, or none where it rejects before that. -/
def Judged.value : {scope : List Shape} → {shape : Shape} → Judged table scope shape →
    {β : Type} → (naturals indices : List Nat) → Shape.Values carrier scope →
      (shape.Value carrier → Option β) → Option β
  | _, _, .result place, _, _, _, values, next => next (place.value values)
  | _, _, .compute value rest, _, naturals, indices, values, next =>
    rest.value naturals indices (value.value functions equal naturals indices values, values) next
  | _, _, .call callee sizes arguments rest, _, naturals, indices, values, next =>
    rest.value naturals indices
      (callee.value functions equal (sizes.map (·.tidy naturals indices)) []
        (onto _ (arguments.value values) ()), values) next
  | _, _, .ask callee sizes arguments rest, _, naturals, indices, values, next =>
    (callee.value (sizes.map (·.tidy naturals indices)) [] (onto _ (arguments.value values) ())
      some).bind fun found => rest.value naturals indices (found, values) next
  | _, _, .demand subject rest, _, naturals, indices, values, next =>
    if (show Bool from subject.value values) = true then
      rest.value naturals indices ((), values) next
    else none
  | _, _, .loop bound initial over body rest, _, naturals, indices, values, next =>
    let count := bound.tidy naturals indices
    (passAt (fun done held => body.value naturals (done :: (count - done - 1) :: indices)
      (held, over.value values done) fun made => some made.1) (initial.value values) count).bind
        fun held => rest.value naturals indices ((held, (fun _ => ()), ()), values) next

/-- **The function that a definition that may reject is**: a value, or none where it rejects. -/
def Judgement.value (judgement : Judgement table) (naturals : List Nat)
    (values : Shape.Values carrier judgement.parameters) :
    Option (judgement.result.Value carrier) :=
  judgement.body.value functions equal naturals [] (onto _ values ()) some

end

/-! ## The value from the values of what is called

That the value of a decision is a function is put together from the equations of the decisions that
it calls: one step for each call of a decision, each check and each loop. A step reads the code and
not the value. `Judged.reach` gives the code from the next such statement on with the values in
scope there. The first premise of a step says which statement that is, the second what form the
function has, and both hold by `rfl`. So no step evaluates a check or a decision to find its
form. -/

/-- A place in the code of a decision: the values in scope there and the code from there on. -/
structure Judged.Place (carrier : Carriers) (table : List Primitive) (shape : Shape) where
  scope : List Shape
  values : Shape.Values carrier scope
  code : Judged table scope shape

section

variable {carrier : Carriers} {table : List Primitive} (functions : Primitive.Values carrier table)
  (equal : (key : Key) → DecidableEq (carrier key))

/-- The place of the first statement that may reject, or of the result, after the statements before
it, each of which gives a value. -/
def Judged.reach : {scope : List Shape} → {shape : Shape} → Judged table scope shape →
    (naturals indices : List Nat) → Shape.Values carrier scope → Judged.Place carrier table shape
  | _, _, .compute value rest, naturals, indices, values =>
    rest.reach naturals indices (value.value functions equal naturals indices values, values)
  | _, _, .call callee sizes arguments rest, naturals, indices, values =>
    rest.reach naturals indices
      (callee.value functions equal (sizes.map (·.tidy naturals indices)) []
        (onto _ (arguments.value values) ()), values)
  | scope, _, code, _, _, values => ⟨scope, values, code⟩

end

section

variable {carrier : Carriers} {table : List Primitive} {functions : Primitive.Values carrier table}
  {equal : (key : Key) → DecidableEq (carrier key)}

/-- What a decision gives is what the rest of its code gives at the place that it reaches. -/
theorem Judged.value_reach {β : Type} : {scope : List Shape} → {shape : Shape} →
    (code : Judged table scope shape) → (naturals indices : List Nat) →
      (values : Shape.Values carrier scope) → (next : shape.Value carrier → Option β) →
        code.value functions equal naturals indices values next =
          (code.reach functions equal naturals indices values).code.value functions equal naturals
            indices (code.reach functions equal naturals indices values).values next
  | _, _, .result _, _, _, _, _ => rfl
  | _, _, .compute _ rest, naturals, indices, _, next => rest.value_reach naturals indices _ next
  | _, _, .call _ _ _ rest, naturals, indices, _, next => rest.value_reach naturals indices _ next
  | _, _, .ask _ _ _ _, _, _, _, _ => rfl
  | _, _, .demand _ _, _, _, _, _ => rfl
  | _, _, .loop _ _ _ _ _, _, _, _, _ => rfl

variable {scope inner : List Shape} {shape : Shape} {β : Type} {naturals indices : List Nat}
  {code : Judged table scope shape} {values : Shape.Values carrier scope}
  {next : shape.Value carrier → Option β} {held : Shape.Values carrier inner} {result : Option β}

/-- A decision that asks another one and goes on with what that gives. -/
theorem ask_eq {parameters : List Shape} {first : Shape}
    {callee : Judged table (parameters.reverseAux []) first} {sizes : List Size}
    {arguments : Args inner parameters} {rest : Judged table (first :: inner) shape}
    {known : Option (first.Value carrier)} {after : first.Value carrier → Option β}
    (reached : code.reach functions equal naturals indices values =
      ⟨inner, held, .ask callee sizes arguments rest⟩)
    (form : known.bind after = result)
    (same : callee.value functions equal (sizes.map (·.tidy naturals indices)) []
      (onto _ (arguments.value held) ()) some = known)
    (goes : ∀ out, rest.value functions equal naturals indices (out, held) next = after out) :
    code.value functions equal naturals indices values next = result := by
  rw [code.value_reach, reached, ← form, ← same, ← funext goes]
  rfl

/-- A decision that checks a truth value, the one that it computed last, and goes on. -/
theorem demand_eq {rest : Judged table (.tuple [] :: .bool :: inner) shape} {truth known : Bool}
    {after : Option β}
    (reached : code.reach functions equal naturals indices values =
      ⟨.bool :: inner, (truth, held), .demand .here rest⟩)
    (form : (if known = true then after else none) = result) (same : truth = known)
    (goes : rest.value functions equal naturals indices ((), truth, held) next = after) :
    code.value functions equal naturals indices values next = result := by
  rw [code.value_reach, reached, ← form, ← same, ← goes]
  rfl

/-- A decision that runs a loop and goes on with its last state. -/
theorem loop_eq {around : List Shape} {state : Shape} {bound : Size} {initial : Has inner state}
    {over : Over inner around} {body : Judged table (state :: around) (.tuple [state, .tuple []])}
    {rest : Judged table (.tuple [state, .sequence (.tuple [])] :: inner) shape} {count : Nat}
    {first : state.Value carrier} {step : Nat → state.Value carrier → Option (state.Value carrier)}
    {after : state.Value carrier → Option β}
    (reached : code.reach functions equal naturals indices values =
      ⟨inner, held, .loop bound initial over body rest⟩)
    (form : (passAt step first count).bind after = result)
    (times : bound.tidy naturals indices = count) (start : initial.value held = first)
    (same : ∀ done now, (body.value functions equal naturals (done :: (count - done - 1) :: indices)
      (now, over.value held done) fun made => some made.1) = step done now)
    (goes : ∀ last, rest.value functions equal naturals indices ((last, (fun _ => ()), ()), held)
      next = after last) :
    code.value functions equal naturals indices values next = result := by
  subst times start form
  rw [code.value_reach, reached]
  exact congrArg₂ Option.bind
    (congrArg (passAt · _ _) (funext fun done => funext (same done))) (funext goes)

end

/-! ## Whether it is given code -/

/-- The place of the truth value that a statement checks: a check is a branch on a truth value, of
which the first arm rejects and the second goes on. -/
def checkOf : Statement → Option Nat
  | .branch _ .boolean place [.mk (.exit .reject :: _) _, .mk [.compute _ (.tuple [])] 0] =>
    some place
  | _ => none

/-- Whether a decision as typed code is statements in order with the place of their result. -/
def Judged.fits {table : List Primitive} : {scope : List Shape} → {shape : Shape} →
    Judged table scope shape → List (Resolved × List Size) → List Statement → Nat → Bool
  | _, _, .result place, _, [], last => decide (last = place.position)
  | _, _, .compute value rest, slots, .compute _ found :: others, last =>
    value.fits found && rest.fits slots others last
  | _, _, .call callee sizes arguments rest, slots, .call _ slot given positions :: others, last =>
    (match calledAt slots slot with
      | some (body, place, inner) => callee.fits inner body place
      | none => false) &&
      decide (given = sizes ∧ positions = arguments.positions) && rest.fits slots others last
  | _, _, .ask callee sizes arguments rest, slots, .call _ slot given positions :: others, last =>
    (match calledAt slots slot with
      | some (body, place, inner) => callee.fits inner body place
      | none => false) &&
      decide (given = sizes ∧ positions = arguments.positions) && rest.fits slots others last
  | _, _, .demand subject rest, slots, statement :: others, last =>
    decide (checkOf statement = some subject.position) && rest.fits slots others last
  | _, _, .loop bound initial over body rest, slots,
      .loop _ rounds _ start read _ (.mk inner place) :: others, last =>
    decide (rounds = bound ∧ start = initial.position ∧ read = over.positions) &&
      body.fits slots inner place && rest.fits slots others last
  | _, _, _, _, _, _ => false

/-- **Whether a decision as typed code is a definition in hand.** -/
def Judgement.is {table : List Primitive} (judgement : Judgement table) (program : Resolved) :
    Bool :=
  Shape.ofAll judgement.parameters program.signature.parameters &&
    judgement.result.of program.signature.result &&
    match bodyOf program with
    | some (.mk statements last, slots) => judgement.body.fits slots statements last
    | none => false

end

end Demonstrandum.Unsized
