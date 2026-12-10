module

public import Quod.Datum.Protocol
public import Quod.Datum.Resolved
public import Quod.Datum.Digest

/-!
# Linked items, the store, names

A definition, a package and a description are open: their families and slots are parameters.
A linked item is a datum of its own: an item by its digest, the families it is read at, and
for each slot the digest of the linked item that fills it. So an item's digest does not change
when what it calls changes, and nothing is numbered.

A linked item is an instance of its item, with naturals of its own that lead the item's
(`Quod.Datum.Resolved` says why). Its families are written over them, and a filler is a
linked item at leading naturals.

SKELETON: the data and `resolve` are real, and the check of an instance in hand is
`Resolved.fits`, of a whole tree of fillers `Resolved.linked`. Owed: canonical bytes; the check of a linked description, whose called
descriptions have no form in hand; `reach`, a hole.
-/

namespace Quod.Datum

public section

/-- What fills a slot: a linked item, at leading naturals that are written over the naturals
of the instance that holds the slot. -/
structure Filler where
  item : Digest
  leading : List NatExpr

/-- An item with its families and slots bound: an instance of the item. -/
structure Linked where
  item : Digest
  /-- The naturals of the instance itself, which lead the item's. -/
  naturals : Nat
  /-- Written types over the instance's naturals, with a family's own arguments as the
  innermost public naturals. -/
  families : List Ty
  /-- What each parameter of the item's interfaces is bound to. -/
  interfaces : List (List OperationKey)
  slots : List Filler
  packages : List Filler
  protocols : List Filler

/-- What a store holds under a digest. -/
inductive Item where
  | definition (value : Def)
  | package (value : Package)
  | description (value : Description)
  | linked (value : Linked)

/-- Items by digest. -/
structure Store where
  items : List (Digest × Item)

/-- Names of items; not part of any item's bytes. -/
structure Names where
  entries : List (String × Digest)

/-- The item under a digest. -/
def Store.find (store : Store) (digest : Digest) : Option Item :=
  (store.items.find? (·.1 == digest)).map (·.2)

mutual

/-- The linked definition under a digest, in hand; `depth` bounds how deep fillers are
followed. -/
def Store.resolveWithin (store : Store) : (depth : Nat) → Digest → Option Resolved
  | 0, _ => none
  | depth + 1, digest =>
    match store.find digest with
    | some (.linked linked) =>
      match store.find linked.item with
      | some (.definition code) => do
        let slots ← linked.slots.mapM fun filler =>
          (·, filler.leading) <$> store.resolveWithin depth filler.item
        let packages ← linked.packages.mapM fun filler =>
          (·, filler.leading) <$> store.resolvePackageWithin depth filler.item
        pure (.mk code linked.naturals linked.families linked.interfaces slots packages)
      | _ => none
    | _ => none

/-- The linked package under a digest, in hand. -/
def Store.resolvePackageWithin (store : Store) : (depth : Nat) → Digest → Option ResolvedPackage
  | 0, _ => none
  | depth + 1, digest =>
    match store.find digest with
    | some (.linked linked) =>
      match store.find linked.item with
      | some (.package code) => do
        let slots ← linked.slots.mapM fun filler =>
          (·, filler.leading) <$> store.resolveWithin depth filler.item
        let packages ← linked.packages.mapM fun filler =>
          (·, filler.leading) <$> store.resolvePackageWithin depth filler.item
        pure (.mk code linked.naturals linked.families linked.interfaces slots packages)
      | _ => none
    | _ => none

end

/-- The linked definition under a digest, in hand: none if the digest names no linked
definition of the store, or one that reaches an item that the store lacks. A chain of fillers
is no longer than the store. -/
def Store.resolve (store : Store) (digest : Digest) : Option Resolved :=
  store.resolveWithin store.items.length digest

set_option warn.sorry false in
/-- The digests of everything that a linked item reaches, itself first; none where the store
lacks an item that is reached.

HOLE(datum.link.reach): the body. -/
def Store.reach (store : Store) (entry : Digest) : Option (List Digest) := sorry

end

end Quod.Datum
