module

public import Demonstrandum.Semantics.Spec.Value

/-!
# The interpretation and the one signature

There is one signature for all code: the operations, and the two exits. A node of a process
that is an operation holds the operation's declaration, the values of its static parameters
and a value of each declared parameter. The types of what it carries and of its reply are
computed from the declaration at those values. So the type of a process does not depend on a
static parameter or on a loop index, an operation has one reply type, and a world answers an
operation by its declaration.

An interpretation gives each declared function a typed meaning: a function of the values of
its declared parameters, at each value of its static parameters.

The signature of an interface is the restriction of the one signature to the declarations of
the interface, at static values that meet them: as many as declared, and a coin type where the
declaration asks for one.

SKELETON: real. Owed: that an interpretation has an entry for each function of a vocabulary
and draws from each type the vocabulary declares a coin type; that the meaning of checked code
has no operation outside its interface (with `eval`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-! ## Static values -/

/-- The values of the static parameters of a declaration at a use: its naturals, and each
family as the ground type at each list of arguments. -/
structure Statics where
  naturals : List Nat
  families : List (List Nat → GroundTy)

/-- The ground type of a type written over the static parameters of a declaration. -/
abbrev Statics.ground (statics : Statics) (type : Ty) : GroundTy :=
  type.eval statics.naturals statics.families []

/-- The values of the declared parameters at static values: a tuple. -/
abbrev Arguments (carrier : Carriers) (statics : Statics) (parameters : List Ty) : Type :=
  ElAll carrier (Ty.evalAll statics.naturals statics.families [] parameters)

/-- The values of a declared result or reply at static values. -/
abbrev Result (carrier : Carriers) (statics : Statics) (result : Ty) : Type :=
  El carrier (statics.ground result)

/-! ## The interpretation -/

/-- The meaning of a declared function: at static values, from the values of its parameters
to the value of its result, or none outside its domain. -/
structure FunctionEntry (carrier : Carriers) where
  declaration : FunctionDecl
  apply : (statics : Statics) → Arguments carrier statics declaration.parameters →
    Option (Result carrier statics declaration.result)

/-- The meaning that a list of entries gives a declaration: that of the first entry of the
declaration; none where there is no entry. -/
def FunctionEntry.lookup {carrier : Carriers} :
    List (FunctionEntry carrier) → (declaration : FunctionDecl) → (statics : Statics) →
      Arguments carrier statics declaration.parameters →
      Option (Result carrier statics declaration.result)
  | [], _, _, _ => none
  | entry :: rest, declaration, statics, arguments =>
    if same : entry.declaration = declaration then
      (same ▸ entry.apply : (statics : Statics) →
        Arguments carrier statics declaration.parameters →
        Option (Result carrier statics declaration.result)) statics arguments
    else FunctionEntry.lookup rest declaration statics arguments

/-- What gives the primitives of a vocabulary their meaning. -/
structure Interpretation where
  carrier : Carriers
  /-- Each primitive type has a value. -/
  inhabited : ∀ key, Nonempty (carrier key)
  /-- The primitive types whose values can be drawn uniformly. -/
  coin : Key → Bool
  /-- The declared functions, each with its typed meaning. -/
  functions : List (FunctionEntry carrier)

/-- A declared function at static values, on the values of its parameters. -/
def Interpretation.function (I : Interpretation) (declaration : FunctionDecl) (statics : Statics)
    (arguments : Arguments I.carrier statics declaration.parameters) :
    Option (Result I.carrier statics declaration.result) :=
  FunctionEntry.lookup I.functions declaration statics arguments

/-- A declared function on universal values, which is how the interpreter calls it: the
arguments are read at the declared types and the result is written back. -/
def Interpretation.apply (I : Interpretation) (declaration : FunctionDecl) (statics : Statics)
    (arguments : List (Val I.carrier)) : Option (Val I.carrier) :=
  (decodeAll I.carrier _ arguments).bind fun typed =>
    (I.function declaration statics typed).map (encode I.carrier _)

/-- On arguments that were written from typed values, a declared function is its typed
meaning: the reading goes away. This is the one fact that an equation between the interpreter
and a readable definition needs of a primitive. -/
@[simp] theorem Interpretation.apply_encodeAll (I : Interpretation) (declaration : FunctionDecl)
    (statics : Statics) (arguments : Arguments I.carrier statics declaration.parameters) :
    I.apply declaration statics (encodeAll I.carrier _ arguments) =
      (I.function declaration statics arguments).map (encode I.carrier _) := by
  unfold Interpretation.apply
  rw [decodeAll_encodeAll]
  rfl

/-! ## The one signature -/

/-- An operation: a node of a process. -/
structure Operation (I : Interpretation) where
  declaration : OperationDecl
  statics : Statics
  value : Arguments I.carrier statics declaration.parameters

/-- The operations, each with the type of its reply. -/
def operations (I : Interpretation) : OracleSpec (Operation I) :=
  fun operation => Result I.carrier operation.statics operation.declaration.reply

/-- The exits as operations. Neither has a reply: a run ends at an exit, and the code after it
needs no value from it, whatever its type. -/
def control : OracleSpec Exit := fun _ => Empty

/-- The one signature. -/
abbrev signature (I : Interpretation) := operations I + control

/-- A process: a term of the free monad on the one signature. -/
abbrev Process (I : Interpretation) := OracleComp (signature I)

/-! ## Coin types -/

mutual

/-- Whether the values of a ground type can be drawn uniformly, given which primitive types
can: a Boolean, a natural below a positive bound, a declared coin type, and sequences and
tuples of such. -/
def isCoin (coin : Key → Bool) : GroundTy → Bool
  | .bool => true
  | .bounded bound => decide (0 < bound)
  | .primitive key => coin key
  | .sequence length item =>
    (List.finRange length).all fun position => isCoin coin (item position)
  | .tuple items => isCoinAll coin items
  | .nat | .bytes | .variant _ | .handle _ _ => false
termination_by structural type => type

/-- Whether every ground type of a list is a coin type. -/
def isCoinAll (coin : Key → Bool) : List GroundTy → Bool
  | [] => true
  | type :: rest => isCoin coin type && isCoinAll coin rest
termination_by structural types => types

end

/-! ## Types with a value -/

mutual

/-- Whether a ground type has a value: a natural below zero has none, a variant has one where
a case has, and a sequence or a tuple where each part has. -/
def hasValue : GroundTy → Bool
  | .bool | .nat | .bytes | .primitive _ | .handle _ _ => true
  | .bounded bound => decide (0 < bound)
  | .sequence length item =>
    (List.finRange length).all fun position => hasValue (item position)
  | .tuple items => hasValueAll items
  | .variant cases => hasValueAny cases
termination_by structural type => type

/-- Whether every ground type of a list has a value. -/
def hasValueAll : List GroundTy → Bool
  | [] => true
  | type :: rest => hasValue type && hasValueAll rest
termination_by structural types => types

/-- Whether a ground type of a list has a value. -/
def hasValueAny : List GroundTy → Bool
  | [] => false
  | type :: rest => hasValue type || hasValueAny rest
termination_by structural types => types

end

mutual

/-- A ground type that has a value has one at every interpretation. -/
theorem nonempty_of_hasValue (I : Interpretation) :
    (type : GroundTy) → hasValue type = true → Nonempty (El I.carrier type)
  | .bool, _ => ⟨true⟩
  | .nat, _ => ⟨(0 : Nat)⟩
  | .bytes, _ => ⟨ByteArray.empty⟩
  | .primitive key, _ => I.inhabited key
  | .handle _ _, _ => ⟨⟨0⟩⟩
  | .bounded bound, positive =>
    ⟨(⟨0, of_decide_eq_true (by simpa [hasValue] using positive)⟩ : Fin bound)⟩
  | .sequence length item, all =>
    Classical.nonempty_pi.mpr fun position =>
      nonempty_of_hasValue I (item position)
        (List.all_eq_true.mp (by simpa [hasValue] using all) position (List.mem_finRange position))
  | .tuple items, all => nonempty_of_hasValueAll I items (by simpa [hasValue] using all)
  | .variant cases, any => nonempty_of_hasValueAny I cases (by simpa [hasValue] using any)
termination_by structural type => type

theorem nonempty_of_hasValueAll (I : Interpretation) :
    (types : List GroundTy) → hasValueAll types = true → Nonempty (ElAll I.carrier types)
  | [], _ => ⟨()⟩
  | type :: rest, all =>
    have both := Bool.and_eq_true_iff.mp (by simpa [hasValueAll] using all)
    let ⟨first⟩ := nonempty_of_hasValue I type both.1
    let ⟨others⟩ := nonempty_of_hasValueAll I rest both.2
    ⟨(first, others)⟩
termination_by structural types => types

theorem nonempty_of_hasValueAny (I : Interpretation) :
    (types : List GroundTy) → hasValueAny types = true → Nonempty (ElAny I.carrier types)
  | [], any => absurd any (by simp [hasValueAny])
  | type :: rest, any =>
    match Bool.or_eq_true_iff.mp (by simpa [hasValueAny] using any) with
    | .inl first => let ⟨value⟩ := nonempty_of_hasValue I type first; ⟨.inl value⟩
    | .inr other => let ⟨value⟩ := nonempty_of_hasValueAny I rest other; ⟨.inr value⟩
termination_by structural types => types

end

/-! ## The signature of an interface -/

/-- The static values of an operation meet its declaration: as many naturals and families as
declared, each family that is declared a coin family is a coin type at all arguments of its
arity, and the reply type has a value. A family that is not there is read as `Ty.eval` reads
it. A family is asked at lists of its arity only: a family of a written type under a binder
holds the binder's value behind its arguments, and a longer list would be read in its place.

What answers an operation has no way to fail, so an operation whose reply type has no value
is no operation of an interface: the interpreter stops before it. -/
structure Operation.Meets {I : Interpretation} (operation : Operation I) : Prop where
  naturals : operation.statics.naturals.length = operation.declaration.statics.naturals
  families : operation.statics.families.length = operation.declaration.statics.families.length
  coins : ∀ position signature,
    operation.declaration.statics.families[position]? = some signature → signature.coin = true →
      ∀ arguments, arguments.length = signature.arity →
        isCoin I.coin ((operation.statics.families.getD position fun _ => .tuple []) arguments) =
          true
  reply : hasValue (operation.statics.ground operation.declaration.reply) = true

/-- The operations of an interface: those of its declarations, at static values that meet
them. -/
def within {I : Interpretation} (interface : List OperationDecl) (operation : Operation I) :
    Prop :=
  operation.declaration ∈ interface ∧ operation.Meets

/-- The operations that `allowed` holds of. -/
def restrict (I : Interpretation) (allowed : Operation I → Prop) :
    OracleSpec { operation : Operation I // allowed operation } :=
  fun operation => Result I.carrier operation.val.statics operation.val.declaration.reply

/-- The signature of an interface: its operations, and the exits. -/
abbrev precise (I : Interpretation) (interface : List OperationDecl) :=
  restrict I (within interface) + control

/-- A process over an interface. -/
abbrev ProcessOver (I : Interpretation) (interface : List OperationDecl) :=
  OracleComp (precise I interface)

open Classical in
/-- The handler that keeps a process to the operations that `allowed` holds of: any other
operation is a stop. -/
noncomputable def confineTo (I : Interpretation) (allowed : Operation I → Prop) :
    QueryImpl (signature I) (OracleComp (restrict I allowed + control)) :=
  ⟨fun
    | .inl operation =>
      if inside : allowed operation then
        liftM ((restrict I allowed + control).query (.inl ⟨operation, inside⟩))
      else
        (liftM ((restrict I allowed + control).query (.inr Exit.stop)) :
          OracleComp (restrict I allowed + control) Empty) >>= fun impossible => nomatch impossible
    | .inr exit => liftM ((restrict I allowed + control).query (.inr exit))⟩

/-- A process kept to an interface. The meaning of checked code at its own interface has no
operation outside it, and is kept as it is. -/
noncomputable def confine (I : Interpretation) (interface : List OperationDecl) {α : Type}
    (process : Process I α) : ProcessOver I interface α :=
  simulateQ (confineTo I (within interface)) process

end

end Demonstrandum
