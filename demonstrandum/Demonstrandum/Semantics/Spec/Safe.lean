module

public import Demonstrandum.Semantics.Spec.Eval
public import Quod.Datum.CheckCode

/-!
# What the check of code says of a meaning

The check of code is a decision on the written code. What it decides is stated here on the
meaning of the code, as the terms of one law: the meaning of checked code never ends with a
fault, performs no operation outside its interface, and gives a value of its result type.

A process is *safe* where no path of it ends with a fault, every operation on a path is one
that is allowed, and every value that it gives is good. A stop and a rejection end a run and
are no fault: a guarded function outside its domain, a natural with no strict value, a coin
type with no value at the naturals of a run and a recast between types that are not one type
there are facts of a run, and no check of the code excludes them.

A value is of a type where it *reads* at the ground type: the typed form of the value is
there. This is the condition under which the interpreter goes on wherever it reads a value,
and what it makes of read values reads again.

A definition is checked against signatures: of its families, its slots and its packages. So
the law of a definition is under what its environment owes those signatures (`Fits`): each
family of its class at every argument, each slot's meaning safe at the slot's signature, and
each package's meaning a handler that answers what the package provides safely and passes
every other operation on. An instance in hand, with what fills it, owes exactly this, by the
check of the instance and the law of each filler.

SKELETON: real. The law itself, that the meaning of checked code in hand
(`Resolved.checked`) is safe within the interface of its signature and gives a value that
reads at the result of its signature, is `Demonstrandum.meaning_safe` and
`Demonstrandum.packageMeaning_safe` (`Demonstrandum.Semantics.Checked`); under it are the
law of a definition and of a package in an environment that fits (`eval_safe`,
`evalPackage_safe`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- A process no path of which ends with a fault, which performs operations that `allowed`
holds of alone, and which gives values that `good` holds of. -/
def Safe (I : Interpretation vocabulary) {α : Type} (allowed : Operation I → Prop)
    (good : α → Prop) (process : Process I α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun value => good value)
    (fun node _ after =>
      match node with
      | .inl operation => allowed operation ∧ ∀ reply, after reply
      | .inr which => which ≠ .fault) process

/-- The operations of keys. -/
def keyed (I : Interpretation vocabulary) (keys : List OperationKey) : Operation I → Prop :=
  fun operation => operation.declaration.key ∈ keys

/-- A value reads at a ground type. -/
def Reads (I : Interpretation vocabulary) (type : GroundTy) (value : Val I.carrier) : Prop :=
  (decode I.carrier type value).isSome = true

/-- Values read at ground types, one by one, and are as many. -/
def ReadsAll (I : Interpretation vocabulary) (types : List GroundTy)
    (values : List (Val I.carrier)) : Prop :=
  (decodeAll I.carrier types values).isSome = true

/-- The ground types of written types where a body runs. -/
abbrev groundAll (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (types : List Ty) : List GroundTy :=
  types.map (·.eval naturals families indices)

/-- Whether a ground type is of a class in form: of the class, but for the bounds of a coin
type, which are positive or not at the naturals of a run. -/
def ofClassForm (coin : Key → Bool) : TypeClass → GroundTy → Bool
  | .coin, type => isCoinForm coin type
  | bound, type => ofClass coin bound type

/-- What fills a slot is safe at the slot's signature: at naturals as many as the signature
has and values that read at its parameters, its meaning is safe within the signature's
interface, at what the holder's instance binds the interface's parameters to, and gives a
value that reads at the signature's result. The signature is written over the slot's own
naturals and the holder's families. -/
def SlotSafe (I : Interpretation vocabulary) (bindings : List (List OperationKey))
    (families : List (List Nat → GroundTy)) (signature : Signature) (callee : Meaning I) : Prop :=
  ∀ sizes values, sizes.length = signature.naturals →
    ReadsAll I (groundAll sizes families [] signature.parameters) values →
    Safe I (keyed I (signature.interface.at bindings).keys)
      (Reads I (signature.result.eval sizes families [])) (callee sizes values)

/-- A handler answers the operations of the keys `provides` safely, from a good state to a
good state, and passes every other operation on as it is. -/
def Answers (I : Interpretation vocabulary) (allowed : Operation I → Prop)
    (provides : List OperationKey) (goodState : Val I.carrier → Prop)
    (handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)) : Prop :=
  ∀ operation : Operation I,
    (operation.declaration.key ∈ provides → ∀ state, goodState state →
      Safe I allowed (fun result => goodState result.2) ((handler operation).run state)) ∧
    (operation.declaration.key ∉ provides → ∀ state,
      (handler operation).run state = (·, state) <$> perform operation)

/-- What fills a package is safe at the package's signature: at naturals as many as the
signature has and values that read at its parameters, it is installed or ends with no fault,
and where it is installed its handler answers what the signature provides within what the
signature uses, on states that read at the signature's state. -/
def PackageSafe (I : Interpretation vocabulary) (bindings : List (List OperationKey))
    (families : List (List Nat → GroundTy)) (signature : PackageSignature)
    (install : PackageMeaning I) : Prop :=
  ∀ sizes values, sizes.length = signature.naturals →
    ReadsAll I (groundAll sizes families [] signature.parameters) values →
    (∀ which, install sizes values = .error which → which ≠ .fault) ∧
    ∀ handler, install sizes values = .ok handler →
      Answers I (keyed I (signature.uses.at bindings).keys) signature.provides
        (Reads I (signature.state.eval sizes families [])) handler

/-- What an environment owes the place of a body, at naturals: the interpretation's
vocabulary holds the place's; the naturals and the families are as many as the place has;
each family is of its class, in form, at every list of arguments; the signatures of the
place's slots and packages are written over their own naturals and the place's families;
and what fills each slot and each package is safe at its signature. -/
structure Fits (I : Interpretation vocabulary) (place : Place)
    (bindings : List (List OperationKey)) (environment : Environment I) (naturals : List Nat) :
    Prop where
  holds : vocabulary.holds place.vocabulary = true
  naturals : naturals.length = place.naturals
  count : environment.families.length = place.families.length
  classes : ∀ position signature, place.families[position]? = some signature →
    ∀ arguments : List Nat,
      ofClassForm vocabulary.coinType signature.bound
        (environment.families.getD position (fun _ => .tuple []) arguments) = true
  slotsScoped : ∀ signature ∈ place.slots,
    (signature.result :: signature.parameters).all
      (·.wellScoped signature.naturals place.arities 0) = true
  packagesScoped : ∀ signature ∈ place.packages,
    (signature.state :: signature.parameters).all
      (·.wellScoped signature.naturals place.arities 0) = true
  slots : List.Forall₂ (SlotSafe I bindings environment.families) place.slots environment.slots
  packages : List.Forall₂ (PackageSafe I bindings environment.families) place.packages
    environment.packages

mutual

/-- Whether a vocabulary holds that of every item of a definition in hand. -/
def holdsTree (vocabulary : Vocabulary) : Resolved → Bool
  | .mk code _ _ _ slots packages =>
    vocabulary.holds code.vocabulary && holdsSlots vocabulary slots &&
      holdsPackages vocabulary packages

/-- Whether a vocabulary holds that of every item of a package in hand. -/
def holdsPackageTree (vocabulary : Vocabulary) : ResolvedPackage → Bool
  | .mk code _ _ _ slots packages =>
    vocabulary.holds code.vocabulary && holdsSlots vocabulary slots &&
      holdsPackages vocabulary packages

/-- Whether a vocabulary holds that of every item under a list of slots. -/
def holdsSlots (vocabulary : Vocabulary) : List (Resolved × List NatExpr) → Bool
  | [] => true
  | (filler, _) :: rest => holdsTree vocabulary filler && holdsSlots vocabulary rest

/-- Whether a vocabulary holds that of every item under a list of packages. -/
def holdsPackages (vocabulary : Vocabulary) : List (ResolvedPackage × List NatExpr) → Bool
  | [] => true
  | (filler, _) :: rest => holdsPackageTree vocabulary filler && holdsPackages vocabulary rest

end

end

end Demonstrandum
