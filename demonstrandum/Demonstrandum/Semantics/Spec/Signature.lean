module

public import Demonstrandum.Substrate
public import Demonstrandum.Semantics.Spec.Interpretation

/-!
# The signature of code

All code shares one signature with operations, the two written exits (reject and stop)
and a fault for invalid execution. An operation is first order. A process node for an
operation holds its declaration, its
naturals, its types as ground types, and a value of each declared parameter, with one
decidable fact: the node is admitted. The declaration is the one in scope of the vocabulary
for its key; the static values are as many as declared, with a coin type where the
declaration asks for one; the reply type has a value. So a key names one declaration in every
node, every node has an answer, the type of a process does not depend on a static parameter
or on a loop index, and what answers an operation reads it by its key.

The signature of an interface is the one signature at the keys of the interface.

-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

mutual

/-- A ground type that has a value has one at every interpretation. -/
theorem nonemptyAt {carrier : Carriers}
    (inhabited : ∀ key, Nonempty (carrier key)) :
    (type : GroundTy) → GroundTy.hasValue type = true → Nonempty (El carrier type)
  | .bool, _ => ⟨true⟩
  | .nat, _ => ⟨(0 : Nat)⟩
  | .bytes, _ => ⟨ByteArray.empty⟩
  | .primitive key, _ => inhabited key
  | .handle _ _ _, _ => ⟨⟨0⟩⟩
  | .bounded bound, positive =>
    ⟨(⟨0, of_decide_eq_true (by simpa [GroundTy.hasValue] using positive)⟩ : Fin bound)⟩
  | .sequence length item, all =>
    Classical.nonempty_pi.mpr fun position =>
      nonemptyAt inhabited (item position)
        (everyPosition_eq_true.mp (by simpa [GroundTy.hasValue] using all) position)
  | .tuple items, all => nonemptyAtAll inhabited items (by simpa [GroundTy.hasValue] using all)
  | .variant cases, any => nonemptyAtAny inhabited cases (by simpa [GroundTy.hasValue] using any)
termination_by structural type => type

theorem nonemptyAtAll {carrier : Carriers}
    (inhabited : ∀ key, Nonempty (carrier key)) :
    (types : List GroundTy) → GroundTy.hasValueAll types = true → Nonempty (ElAll carrier types)
  | [], _ => ⟨()⟩
  | type :: rest, all =>
    have both := Bool.and_eq_true_iff.mp (by simpa [GroundTy.hasValueAll] using all)
    let ⟨first⟩ := nonemptyAt inhabited type both.1
    let ⟨others⟩ := nonemptyAtAll inhabited rest both.2
    ⟨(first, others)⟩
termination_by structural types => types

theorem nonemptyAtAny {carrier : Carriers}
    (inhabited : ∀ key, Nonempty (carrier key)) :
    (types : List GroundTy) → GroundTy.hasValueAny types = true → Nonempty (ElAny carrier types)
  | [], any => absurd any (by simp [GroundTy.hasValueAny])
  | type :: rest, any =>
    match Bool.or_eq_true_iff.mp (by simpa [GroundTy.hasValueAny] using any) with
    | .inl first => let ⟨value⟩ := nonemptyAt inhabited type first; ⟨.inl value⟩
    | .inr other => let ⟨value⟩ := nonemptyAtAny inhabited rest other; ⟨.inr value⟩
termination_by structural types => types

end

/-- The carrier assignment of an interpretation inhabits every primitive type. -/
theorem nonempty_of_hasValue {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (type : GroundTy) (has : type.hasValue = true) : Nonempty (El I.carrier type) :=
  nonemptyAt I.inhabited type has

/-! ## The one signature -/

/-- Whether a ground type is of a class: it has a value, data holds no handle, and a coin
type is one. A type with no value is of no class: it is no argument for a type parameter, so
what is written over type parameters has a value where its writing says so. -/
def ofClass (coin : Key → Bool) (bound : TypeClass) (type : GroundTy) : Bool :=
  GroundTy.hasValue type &&
    match bound with
    | .any => true
    | .data => GroundTy.isData type
    | .coin => GroundTy.isCoin coin type

/-- Whether ground types are admitted as the type parameters of an operation: as many as
declared, each of the class that is asked for. -/
def admitsTypes (coin : Key → Bool) : List TypeClass → List GroundTy → Bool
  | [], [] => true
  | bound :: bounds, type :: types => ofClass coin bound type && admitsTypes coin bounds types
  | _, _ => false

/-- Ground types that are admitted as the type parameters of an operation are as many as the
operation declares. -/
theorem length_of_admitsTypes {coin : Key → Bool} :
    (bounds : List TypeClass) → (types : List GroundTy) → admitsTypes coin bounds types = true →
      types.length = bounds.length
  | [], [], _ => rfl
  | _ :: bounds, _ :: types, admitted => by
    simp only [admitsTypes, Bool.and_eq_true] at admitted
    simp only [List.length_cons, length_of_admitsTypes bounds types admitted.2]
  | [], _ :: _, admitted => by simp [admitsTypes] at admitted
  | _ :: _, [], admitted => by simp [admitsTypes] at admitted

/-- Whether a declaration at static values is a node over a vocabulary: the declaration is
the one in scope for its key, the naturals are as many as declared, the types are admitted,
and the reply type has a value. What answers an operation has no way to fail, so a
declaration at static values where its reply has no value is no operation. That what a kind
holds is data is no fact of a node: the check of the vocabulary decides it, and an
interpretation is of a checked vocabulary. -/
def admits (vocabulary : Vocabulary) (declaration : OperationDecl) (naturals : List Nat)
    (types : List GroundTy) : Bool :=
  vocabulary.operationInScope? declaration.key == some declaration &&
    naturals.length == declaration.statics.naturals &&
    admitsTypes vocabulary.coinType declaration.statics.types types &&
    GroundTy.hasValue ((Statics.ofTypes naturals types).ground declaration.reply)

/-- A declaration admitted at no static value is the one in scope of the vocabulary for its
key. -/
theorem found_of_admits {vocabulary : Vocabulary} {declaration : OperationDecl}
    (admitted : admits vocabulary declaration [] [] = true) :
    vocabulary.operationInScope? declaration.key = some declaration := by
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
  exact admitted.1.1.1

variable {vocabulary : Vocabulary}

/-- An operation: a node of a process. -/
structure Operation (I : Interpretation vocabulary) where
  declaration : OperationDecl
  naturals : List Nat
  types : List GroundTy
  admitted : admits vocabulary declaration naturals types = true
  arguments : Arguments I.carrier (Statics.ofTypes naturals types) declaration.parameters

/-- The static values of an operation. -/
abbrev Operation.statics {I : Interpretation vocabulary} (operation : Operation I) : Statics :=
  Statics.ofTypes operation.naturals operation.types

/-- The ground type of the reply of an operation. -/
abbrev Operation.reply {I : Interpretation vocabulary} (operation : Operation I) : GroundTy :=
  operation.statics.ground operation.declaration.reply

/-- The reply type of an operation has a value. -/
theorem Operation.hasReply {I : Interpretation vocabulary} (operation : Operation I) :
    GroundTy.hasValue operation.reply = true :=
  (Bool.and_eq_true_iff.mp operation.admitted).2

/-- The node of a key at static values and universal values, which is how the interpreter
builds one. A fault where the key is not in scope, the static values are not a node's (a
type that is not of its class, a reply type with no value), or a value does not read at its
declared type. A check of the written code excludes each: a written coin type has positive
bounds by its form, and a written reply has a value by its form. -/
def Operation.ofValues (I : Interpretation vocabulary) (key : OperationKey)
    (naturals : List Nat) (types : List GroundTy) (values : List (Val I.carrier)) :
    Except Ending (Operation I) :=
  match vocabulary.operationInScope? key with
  | none => .error .fault
  | some declaration =>
    if admitted : admits vocabulary declaration naturals types = true then
      match decodeAll I.carrier _ values with
      | some arguments => .ok ⟨declaration, naturals, types, admitted, arguments⟩
      | none => .error .fault
    else .error .fault

/-- The operations, each with the type of its reply. -/
def operations (I : Interpretation vocabulary) : OracleSpec (Operation I) :=
  fun operation => El I.carrier operation.reply

/-- The ends of a run as operations. None has a reply: a run ends there, and the code after
it needs no value from it, whatever its type. -/
def control : OracleSpec Ending := fun _ => Empty

/-- The one signature. -/
abbrev signature (I : Interpretation vocabulary) := operations I + control

/-- A process: a term of the free monad on the one signature. -/
abbrev Process (I : Interpretation vocabulary) := OracleComp (signature I)

/-- An operation, performed. -/
def perform {I : Interpretation vocabulary} (operation : Operation I) :
    Process I (El I.carrier operation.reply) :=
  liftM ((signature I).query (.inl operation))

/-- An end with no value: the run ends here, at any type. -/
def exit {I : Interpretation vocabulary} (which : Ending) {α : Type} : Process I α :=
  (liftM ((signature I).query (.inr which)) : Process I Empty) >>= fun impossible =>
    nomatch impossible

/-- The exit at which a process stands: the one that is its first node, if an exit is. -/
def exitAt {I : Interpretation vocabulary} {α : Type} (process : Process I α) : Option Ending :=
  OracleComp.construct (C := fun _ => Option Ending) (fun _ => none)
    (fun node _ _ =>
      match node with
      | .inl _ => none
      | .inr which => some which) process

/-! ## The signature of an interface -/

/-- Whether an operation is of an interface. An interface is keys, as it crosses from the
frontend; the declaration of a key is the vocabulary's. -/
def within {I : Interpretation vocabulary} (interface : List OperationKey)
    (operation : Operation I) : Bool :=
  interface.contains operation.declaration.key

/-- The operations that `allowed` holds of. -/
def restrict (I : Interpretation vocabulary) (allowed : Operation I → Bool) :
    OracleSpec { operation : Operation I // allowed operation = true } :=
  fun operation => operations I operation.val

/-- The signature of an interface: its operations, and the exits. -/
abbrev precise (I : Interpretation vocabulary) (interface : List OperationKey) :=
  restrict I (within interface) + control

/-- A process over an interface. -/
abbrev ProcessOver (I : Interpretation vocabulary) (interface : List OperationKey) :=
  OracleComp (precise I interface)

/-- The handler that keeps a process to the operations that `allowed` holds of: any other
operation is a fault, since which operations code performs is read off the code. -/
def confineTo (I : Interpretation vocabulary) (allowed : Operation I → Bool) :
    QueryImpl (signature I) (OracleComp (restrict I allowed + control)) :=
  ⟨fun
    | .inl operation =>
      if inside : allowed operation = true then
        liftM ((restrict I allowed + control).query (.inl ⟨operation, inside⟩))
      else
        (liftM ((restrict I allowed + control).query (.inr Ending.fault)) :
          OracleComp (restrict I allowed + control) Empty) >>= fun impossible => nomatch impossible
    | .inr exit => liftM ((restrict I allowed + control).query (.inr exit))⟩

/-- A process kept to an interface. The meaning of checked code at its own interface has no
operation outside it, and is kept as it is. -/
def confine (I : Interpretation vocabulary) (interface : List OperationKey) {α : Type}
    (process : Process I α) : ProcessOver I interface α :=
  simulateQ (confineTo I (within interface)) process

end

end Demonstrandum
