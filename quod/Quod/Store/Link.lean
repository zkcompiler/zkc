module

public import Quod.Description.Description
public import Quod.Datum.Resolved
public import Quod.Bytes.Digest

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
descriptions have no form in hand; that the walk of `reach` never runs out of steps, which
is argued where it is defined and proved nowhere.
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

/-- The digests that an item names: of a linked item, its item and what fills its slots, its
packages and its called descriptions, in that order; of any other item, none. -/
def Item.names : Item → List Digest
  | .linked value =>
    value.item :: (value.slots ++ value.packages ++ value.protocols).map (·.item)
  | _ => []

/-- How many steps a walk of the store takes at most: one for its entry, and one for each
digest that an item of the store names. -/
def Store.steps (store : Store) : Nat :=
  store.items.foldl (fun steps entry => steps + entry.2.names.length) 1

/-- The walk from the digests that are still to be visited, the first one next, with the
ones that were reached, the latest first. A digest is reached once, and what its item names
is visited before what was to be visited after it. None where a digest names no item of the
store. -/
def Store.reachFrom (store : Store) : (steps : Nat) → (pending reached : List Digest) →
    Option (List Digest)
  | _, [], reached => some reached.reverse
  | 0, _ :: _, _ => none
  | steps + 1, next :: pending, reached =>
    if reached.contains next then store.reachFrom steps pending reached
    else
      match store.find next with
      | none => none
      | some item => store.reachFrom steps (item.names ++ pending) (next :: reached)

/-- The digests of everything that an item reaches, itself first and each once; none where
the store lacks an item that is reached. The order is that of a walk which visits what an
item names before what follows the item: it is decided by the items that are reached, and
not by the order in which the store lists them.

The walk is given `Store.steps` steps. A step takes one digest from the ones to be visited,
and a digest is put there once as the entry or once for each time that a reached item names
it, and an item is reached once: so the steps do not run out before the walk ends. -/
def Store.reach (store : Store) (entry : Digest) : Option (List Digest) :=
  store.reachFrom store.steps [entry] []

end

end Quod.Datum
