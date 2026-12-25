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
its families are well formed there and of their classes, each parameter of an interface is bound
within its bound to operations that are declared there, and each filler at its leading naturals
has the type of its slot as the instance reads it. A filler may leave unbound less than its
slot says: an interface is read as a set. Where a package of the item holds a kind of oracle
message, no filler reaches a package that serves the kind and does not hold it
(`Header.fillersApart`). `Resolved.linked` is that check of an instance and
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
  holds := signature.holds

/-- A signature of a package at leading naturals, in a place of `outer` naturals. -/
def PackageSignature.atLeading (outer : Nat) (leading : List Size)
    (signature : PackageSignature) : PackageSignature where
  naturals := outer + (signature.naturals - leading.length)
  parameters := signature.parameters.map (Ty.atLeading outer leading)
  state := signature.state.atLeading outer leading
  provides := signature.provides
  uses := signature.uses
  holds := signature.holds

/-- Whether a signature of a package fills a slot's: the same naturals, parameters and state;
the operations that the slot says are provided, and no other, since an operation that a
filler provided beyond them would be taken from the body that runs under it; no operation
used that the slot does not list; and the kinds that the slot says are held, in the slot's
order, since the body that runs under it was checked against them. -/
def PackageSignature.fills (filler slot : PackageSignature) : Bool :=
  filler.naturals == slot.naturals && decide (filler.parameters = slot.parameters) &&
    decide (filler.state = slot.state) &&
    filler.provides.all slot.provides.contains && slot.provides.all filler.provides.contains &&
    filler.uses.within slot.uses && decide (filler.holds = slot.holds)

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

/-! ## Which packages serve a kind that another holds -/

/-- Whether a package holds those of the kinds `kinds` that it serves: every operation of one of
them that it provides is of a kind that it holds. A package that serves a kind and does not hold it
makes the handles of the kind itself or passes on those of others. -/
def PackageSignature.servesApart (kinds : List Key) (signature : PackageSignature) : Bool :=
  signature.provides.all fun key => match key with
    | .declared _ => true
    | .ofKind kind _ => !kinds.contains kind || signature.holds.contains kind

mutual

/-- Whether every package in the reach of a definition in hand holds those of the kinds that it
serves. -/
def Resolved.servesApart (kinds : List Key) : Resolved → Bool
  | .mk _ _ _ _ slots packages =>
    fillersServeApart kinds slots && packagesServeApart kinds packages

/-- Whether a package in hand, and every package in the reach of its fillers, holds those of the
kinds that it serves. -/
def ResolvedPackage.servesApart (kinds : List Key) : ResolvedPackage → Bool
  | .mk code _ _ _ slots packages =>
    code.signature.servesApart kinds &&
      (fillersServeApart kinds slots && packagesServeApart kinds packages)

/-- Whether every package in the reach of the fillers of a list of slots holds those of the kinds
that it serves. -/
def fillersServeApart (kinds : List Key) : List (Resolved × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.servesApart kinds && fillersServeApart kinds rest

/-- Whether every package of a list, and in the reach of its fillers, holds those of the kinds that
it serves. -/
def packagesServeApart (kinds : List Key) : List (ResolvedPackage × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.servesApart kinds && packagesServeApart kinds rest

end

/-- Whether every package in the reach of the fillers of a package in hand holds those of the kinds
that it serves. It says nothing of the package itself, whose signature a body under it shows. -/
def ResolvedPackage.reachServesApart (kinds : List Key) : ResolvedPackage → Bool
  | .mk _ _ _ _ slots packages =>
    fillersServeApart kinds slots && packagesServeApart kinds packages

/-- The kinds that the packages of a header hold. -/
def Header.heldKinds (header : Header) : List Key :=
  (header.packages.map (·.holds)).flatten

/-- Whether what fills the slots and the packages of a header meets the kinds that the header's
packages hold in no package that serves one and does not hold it. A signature of a slot does not
show which packages the filler runs bodies under, so this is asked where the filler is in hand. Of a
header with no package that holds a kind nothing is asked. -/
def Header.fillersApart (header : Header) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size)) : Bool :=
  header.heldKinds.isEmpty || (fillersServeApart header.heldKinds slots &&
    packages.all (·.1.reachServesApart header.heldKinds))

/-- Whether an instance of a header fits in a vocabulary, that of whoever uses the instance:
as many families as the header has, each well formed there over the instance's naturals and
the family's own arguments, and of the family's class as that vocabulary declares its
primitive types; each parameter of an interface bound to keys within its bound, of operations
that the vocabulary or the core declares; and each filler, at leading naturals in scope, with the
type of its slot as the instance reads it. Where a package of the header holds a kind, no filler
reaches a package that serves the kind and does not hold it (`Header.fillersApart`).
Each filler is an instance, and is checked as one on its own.

A family and a binding are judged where they are supplied and not in the header's own vocabulary:
the item is written once over a parameter, and a type or an operation that fills it may name what
the item never mentions. -/
def Header.fits (vocabulary : Vocabulary) (header : Header) (naturals : Nat)
    (families : List Ty) (interfaces : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size)) :
    Bool :=
  header.fillersApart slots packages &&
  families.length == header.families.length &&
  (header.families.zip families).all
    (fun entry => vocabulary.forms naturals [] entry.1.arity entry.2 &&
      entry.1.bound.admitsWritten vocabulary.coinType (fun _ => none) entry.2) &&
  interfaces.length == header.interfaces.length &&
  (header.interfaces.zip interfaces).all (fun entry =>
    entry.2.all fun key => entry.1.admits key && vocabulary.declaresOperation key) &&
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
