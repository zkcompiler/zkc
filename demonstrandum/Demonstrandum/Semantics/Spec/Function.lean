module

public import Demonstrandum.Semantics.Spec.Value
public import Quod.Datum.Def
public import Quod.Datum.Ground.Facts

/-!
# What a primitive function can observe

Code supplies a list of naturals and closures for its type arguments. A primitive receives
exactly the declared naturals and families. Each family takes exactly its declared number of
arguments. In particular the type at a reader is the same whether it came from a ground
label, a closed definition or a round of a loop.

An unguarded function must return a value wherever its result type has one. A type parameter
can stand for an empty type outside checked code. Requiring a value there could make the
entire vocabulary impossible to interpret. The function supplies a proof of totality with
its computation, so calling it needs no walk of a sequence to decide whether the result
type has a value. The check of a use gives this fact for an unguarded call on typed values.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The evaluated static arguments at a call site, before consulting the declaration.
A closure here may capture round indices. Only its declared arguments reach the function. -/
structure Statics where
  naturals : List Nat
  families : List (List Nat → GroundTy)

/-- The static values of an operation: naturals and types. A type is a family that takes no
argument. -/
def Statics.ofTypes (naturals : List Nat) (types : List GroundTy) : Statics :=
  ⟨naturals, types.map fun type _ => type⟩

/-- The ground type of a type written over the static parameters of a declaration. -/
abbrev Statics.ground (statics : Statics) (type : Ty) : GroundTy :=
  type.eval statics.naturals statics.families []

/-- The values of the declared parameters at static values: a tuple. -/
abbrev Arguments (carrier : Carriers) (statics : Statics) (parameters : List Ty) : Type :=
  ElAll carrier (Ty.evalAll statics.naturals statics.families [] parameters)

/-- The values of a declared result or reply at static values. -/
abbrev Result (carrier : Carriers) (statics : Statics) (result : Ty) : Type :=
  El carrier (statics.ground result)

/-! ## How a run ends with no value -/

/-- The three ends of a run that has no value. Code asks for two of them, the exits of the
datum: a rejection, which is the verdict false, and a stop, where a domain condition of the
run failed (a guarded function outside its domain, a subtraction below zero in a natural of
a value). The third is the
interpreter's own: a *fault*, where the code or what it was given is not what a check of the
written code and of its instance accepts (a position out of scope, a value of another form, a
key with no declaration, an operation outside the interface, a count of naturals or of values
that is not the declared one). No code asks for a fault, and a fault is what a check is to
exclude at every natural and every typed value: where it is not known that a check can, the
end is a stop. Both are no verdict. -/
inductive Ending where
  | reject
  | stop
  | fault
  deriving DecidableEq

/-- The end that an exit of the datum asks for. -/
def Ending.ofExit : Exit → Ending
  | .reject => .reject
  | .stop => .stop

/-- What is in scope, or a fault. -/
def inScope {α : Type} : Option α → Except Ending α
  | some value => .ok value
  | none => .error .fault

/-- Missing a guarded domain is a stop. A missing unguarded result is a fault. -/
def inDomain {α : Type} (outcome : Option α) (guarded : Bool := true) : Except Ending α :=
  match outcome with
  | some value => .ok value
  | none => .error (if guarded then .stop else .fault)

/-! ## Static arguments as seen by a function -/

/-- A family is defined just on lists of the declared length. -/
abbrev TypeFamily (arity : Nat) := (arguments : List Nat) → arguments.length = arity → GroundTy

/-- The static values visible to a primitive. Each position is one declared family. -/
structure DeclaredStatics (signature : StaticSignature) where
  naturals : List Nat
  count : naturals.length = signature.naturals
  family : (position : Fin signature.families.length) →
    TypeFamily signature.families[position].arity

/-- The representation used by `Ty.eval`. A nullary family is a constant as in
`Statics.ofTypes`. A well-scoped type only uses the branch at the declared arity. -/
def TypeFamily.extend : (arity : Nat) → TypeFamily arity → List Nat → GroundTy
  | 0, body => fun _ => body [] rfl
  | arity + 1, body => fun arguments =>
      if right : arguments.length = arity + 1 then body arguments right else .tuple []

/-- Evaluate written types with exactly the information visible to a primitive. -/
def DeclaredStatics.values {signature : StaticSignature} (inputs : DeclaredStatics signature) :
    Statics :=
  ⟨inputs.naturals, List.ofFn fun position => TypeFamily.extend _ (inputs.family position)⟩

/-- Whether a call supplies the right number of static arguments. -/
def Statics.fits (statics : Statics) (signature : StaticSignature) : Bool :=
  statics.naturals.length == signature.naturals &&
    statics.families.length == signature.families.length

/-- Restrict the closures of the caller before passing them to a meaning. -/
def Statics.declared (statics : Statics) (signature : StaticSignature)
    (fits : statics.fits signature = true) : DeclaredStatics signature where
  naturals := statics.naturals
  count := beq_iff_eq.mp (Bool.and_eq_true_iff.mp fits).1
  family := fun position arguments _ =>
    (statics.families[position.val]'(by
      have count := beq_iff_eq.mp (Bool.and_eq_true_iff.mp fits).2
      rw [count]
      exact position.isLt)) arguments

/-! ## The computation and its domain -/

/-- A primitive computes on typed arguments. Only a guarded function can decline a
well-typed call whose result type has a value. -/
structure FunctionMeaning (carrier : Carriers) (declaration : FunctionDecl) where
  run : (inputs : DeclaredStatics declaration.statics) →
    Arguments carrier inputs.values declaration.parameters →
      Option (Result carrier inputs.values declaration.result)
  defined : ∀ inputs arguments, declaration.guarded = false →
    (inputs.values.ground declaration.result).hasValue = true →
      (run inputs arguments).isSome = true

namespace FunctionMeaning

variable {carrier : Carriers} {declaration : FunctionDecl}

/-- A computation that can produce its result at every instance. -/
def total (body : (inputs : DeclaredStatics declaration.statics) →
    Arguments carrier inputs.values declaration.parameters →
      Result carrier inputs.values declaration.result) : FunctionMeaning carrier declaration where
  run := fun inputs arguments => some (body inputs arguments)
  defined := by intros; rfl

/-- A computation with the domain condition declared by its key. -/
def guarded (guard : declaration.guarded = true)
    (body : (inputs : DeclaredStatics declaration.statics) →
      Arguments carrier inputs.values declaration.parameters →
        Option (Result carrier inputs.values declaration.result)) :
    FunctionMeaning carrier declaration where
  run := body
  defined := fun _ _ total => absurd total (by simp [guard])

/-- On the domain of an unguarded primitive its computation gives a typed result. -/
def answer (meaning : FunctionMeaning carrier declaration)
    (inputs : DeclaredStatics declaration.statics)
    (arguments : Arguments carrier inputs.values declaration.parameters)
    (total : declaration.guarded = false)
    (has : (inputs.values.ground declaration.result).hasValue = true) :
    Result carrier inputs.values declaration.result :=
  (meaning.run inputs arguments).get (meaning.defined inputs arguments total has)

/-- A declined call is a stop at a guarded function. Else it is a fault, excluded by
the law of checked code. -/
def finish (meaning : FunctionMeaning carrier declaration)
    (inputs : DeclaredStatics declaration.statics)
    (arguments : Arguments carrier inputs.values declaration.parameters) :
    Except Ending (Val carrier) :=
  (inDomain (meaning.run inputs arguments) declaration.guarded).map (encode carrier _)

/-- A call checks both counts before any argument is decoded. -/
def call (meaning : FunctionMeaning carrier declaration)
    (statics : Statics) (arguments : List (Val carrier)) : Except Ending (Val carrier) :=
  if fits : statics.fits declaration.statics then
    let inputs := statics.declared declaration.statics fits
    (inScope (decodeAll carrier _ arguments)).bind (meaning.finish inputs)
  else .error .fault

end FunctionMeaning

end

end Demonstrandum
