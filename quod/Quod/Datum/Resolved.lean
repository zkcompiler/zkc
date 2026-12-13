module

public import Quod.Datum.Def

/-!
# Code in hand

A definition and a package are open: their families and slots are parameters. Code in hand is
a definition or a package with its families given and with what fills its slots and packages
in hand in turn: a tree, with no digest in it. It is what a statement of the formal side
speaks of, since the meaning of code in hand is a function of it by structure alone.

Code in hand is an instance of its item, and an instance has naturals of its own, which lead
its item's. Its families are written over them, and what fills a slot is an instance at
leading naturals, written over them too. So an item that is written once is used under a
caller whose types mention a natural that the item does not have: a test of one codeword,
written with one natural, under a caller that batches `m` of them has an instance with `m`
of its own, whose first oracle's type is a family over `m` and whose query of that oracle is
the caller's code at `m`. The item, its check and its projection are the same under every
caller. Naturals are the one thing that an instance leaves open, since a natural has its
value at a call and not at linking.

A linked item (`Quod.Store.Graph`) is the same binding with the fillers named by digest: the
form held in a store. `Store.resolve` checks it in the vocabulary of the use and returns a
definition in hand.

An instance binds each parameter of its item's interfaces to keys. So an instance has an
interface of keys alone, whatever its item leaves open, and a chain of items that are each
written once needs no interface that is open at an instance: each item's slot names the
item's own parameter, and each instance binds its own.

`Resolved.fits` is the check of an instance in hand, in the vocabulary of whoever uses it:
its families are well formed there and of their classes, each
parameter of an interface is bound within its bound, and each filler at its leading naturals
has the type of its slot as the instance reads it. A filler may leave unbound less than its
slot says: an interface is read as a set. `Resolved.linked` is that check of an instance and
of every filler under it.
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- A definition with its families and slots bound: an instance with `naturals` of its own.
A filler is an instance and the leading naturals that it is at. -/
inductive Resolved where
  | mk (code : Def) (naturals : Nat) (families : List Ty) (interfaces : List (List OperationKey))
      (slots : List (Resolved × List Size))
      (packages : List (ResolvedPackage × List Size))

/-- A package with its families and slots bound. -/
inductive ResolvedPackage where
  | mk (code : Package) (naturals : Nat) (families : List Ty)
      (interfaces : List (List OperationKey))
      (slots : List (Resolved × List Size))
      (packages : List (ResolvedPackage × List Size))

end

/-! ## The type of an instance -/

/-- A type of an item, read at an instance: the instance's naturals lead and the type's own
follow; a family is the instance's, at the arguments of the use. -/
def Ty.atInstance (naturals : Nat) (families : List Ty) (type : Ty) : Ty :=
  type.substitute (fun position => .parameter (position + naturals)) (families[·]?) 0

/-- A type at leading naturals, in a place of `outer` naturals: the leading naturals are
written over the place's, and the type's remaining naturals follow the place's. -/
def Ty.atLeading (outer : Nat) (leading : List Size) (type : Ty) : Ty :=
  type.substitute
    (fun position => leading.getD position (.parameter (position - leading.length + outer)))
    (fun _ => none) 0

/-- A signature of an item, read at an instance: its interface is keys alone. -/
def Signature.atInstance (naturals : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (signature : Signature) : Signature where
  naturals := naturals + signature.naturals
  parameters := signature.parameters.map (Ty.atInstance naturals families)
  result := (signature.result.atInstance naturals families)
  interface := signature.interface.at interfaces

/-- A signature at leading naturals, in a place of `outer` naturals. -/
def Signature.atLeading (outer : Nat) (leading : List Size) (signature : Signature) :
    Signature where
  naturals := outer + (signature.naturals - leading.length)
  parameters := signature.parameters.map (Ty.atLeading outer leading)
  result := signature.result.atLeading outer leading
  interface := signature.interface

/-- Whether a signature fills a slot's: the same naturals, parameters and result, and no
operation left unbound that the slot does not list. -/
def Signature.fills (filler slot : Signature) : Bool :=
  filler.naturals == slot.naturals && decide (filler.parameters = slot.parameters) &&
    decide (filler.result = slot.result) && filler.interface.within slot.interface

/-- A signature of a package of an item, read at an instance. -/
def PackageSignature.atInstance (naturals : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (signature : PackageSignature) :
    PackageSignature where
  naturals := naturals + signature.naturals
  parameters := signature.parameters.map (Ty.atInstance naturals families)
  state := signature.state.atInstance naturals families
  provides := signature.provides
  uses := signature.uses.at interfaces

/-- A signature of a package at leading naturals, in a place of `outer` naturals. -/
def PackageSignature.atLeading (outer : Nat) (leading : List Size)
    (signature : PackageSignature) : PackageSignature where
  naturals := outer + (signature.naturals - leading.length)
  parameters := signature.parameters.map (Ty.atLeading outer leading)
  state := signature.state.atLeading outer leading
  provides := signature.provides
  uses := signature.uses

/-- Whether a signature of a package fills a slot's: the same naturals, parameters and state;
the operations that the slot says are provided, and no other, since an operation that a
filler provided beyond them would be taken from the body that runs under it; and no operation
used that the slot does not list. -/
def PackageSignature.fills (filler slot : PackageSignature) : Bool :=
  filler.naturals == slot.naturals && decide (filler.parameters = slot.parameters) &&
    decide (filler.state = slot.state) &&
    filler.provides.all slot.provides.contains && slot.provides.all filler.provides.contains &&
    filler.uses.within slot.uses

/-- The open definition of a resolved instance, before applying any bindings. -/
def Resolved.source : Resolved → Def
  | .mk code .. => code

/-- The signature of a definition in hand: its item's, read at the instance. -/
def Resolved.signature : Resolved → Signature
  | .mk code naturals families interfaces _ _ =>
    code.signature.atInstance naturals families interfaces

/-- The signature of a package in hand. -/
def ResolvedPackage.signature : ResolvedPackage → PackageSignature
  | .mk code naturals families interfaces _ _ =>
    code.signature.atInstance naturals families interfaces

/-! ## The check of an instance -/

/-- Whether leading naturals are ones of a filler of `has` naturals, in a place of `outer`
naturals: no more than the filler has, each written over the place's. -/
def leadingInScope (outer has : Nat) (leading : List Size) : Bool :=
  leading.length ≤ has && leading.all fun size => size.wellScoped outer 0 && size.normal

/-- Whether an instance of a header fits in a vocabulary, that of whoever uses the instance:
as many families as the header has, each well formed there over the instance's naturals and
the family's own arguments, and of the family's class as that vocabulary declares its
primitive types; each parameter of an interface bound to keys within its bound; and each
filler, at leading naturals in scope, with the type of its slot as the instance reads it.
Each filler is an instance, and is checked as one on its own.

A family is judged where it is supplied and not in the header's own vocabulary: the item is
written once over a parameter, and a type that fills it may name what the item never
mentions. -/
def Header.fits (vocabulary : Vocabulary) (header : Header) (naturals : Nat)
    (families : List Ty) (interfaces : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size)) :
    Bool :=
  families.length == header.families.length &&
  (header.families.zip families).all
    (fun entry => vocabulary.forms naturals [] entry.1.arity entry.2 &&
      entry.1.bound.admitsWritten vocabulary.coinType (fun _ => none) entry.2) &&
  interfaces.length == header.interfaces.length &&
  (header.interfaces.zip interfaces).all (fun entry => entry.2.all entry.1.admits) &&
  slots.length == header.slots.length &&
  (header.slots.zip slots).all (fun entry =>
    leadingInScope naturals entry.2.1.signature.naturals entry.2.2 &&
    (entry.2.1.signature.atLeading naturals entry.2.2).fills
      (entry.1.atInstance naturals families interfaces)) &&
  packages.length == header.packages.length &&
  (header.packages.zip packages).all fun entry =>
    leadingInScope naturals entry.2.1.signature.naturals entry.2.2 &&
    (entry.2.1.signature.atLeading naturals entry.2.2).fills
      (entry.1.atInstance naturals families interfaces)

/-- Whether a definition in hand is an instance of its item, in a vocabulary. -/
def Resolved.fits (vocabulary : Vocabulary) : Resolved → Bool
  | .mk code naturals families interfaces slots packages =>
    code.toHeader.fits vocabulary naturals families interfaces slots packages

/-- Whether a package in hand is an instance of its item, in a vocabulary. -/
def ResolvedPackage.fits (vocabulary : Vocabulary) : ResolvedPackage → Bool
  | .mk code naturals families interfaces slots packages =>
    code.toHeader.fits vocabulary naturals families interfaces slots packages

mutual

/-- Whether a definition in hand and every filler under it is an instance of its item, in a
vocabulary. -/
def Resolved.linked (vocabulary : Vocabulary) : Resolved → Bool
  | .mk code naturals families interfaces slots packages =>
    code.toHeader.fits vocabulary naturals families interfaces slots packages &&
      linkedAll vocabulary slots && linkedPackages vocabulary packages

/-- Whether a package in hand and every filler under it is an instance of its item, in a
vocabulary. -/
def ResolvedPackage.linked (vocabulary : Vocabulary) : ResolvedPackage → Bool
  | .mk code naturals families interfaces slots packages =>
    code.toHeader.fits vocabulary naturals families interfaces slots packages &&
      linkedAll vocabulary slots && linkedPackages vocabulary packages

/-- Whether every filler of a list of slots is linked. -/
def linkedAll (vocabulary : Vocabulary) : List (Resolved × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.linked vocabulary && linkedAll vocabulary rest

/-- Whether every filler of a list of packages is linked. -/
def linkedPackages (vocabulary : Vocabulary) : List (ResolvedPackage × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.linked vocabulary && linkedPackages vocabulary rest

end

end

end Quod.Datum
