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

SKELETON: the data and `resolve` are real. Owed: canonical bytes (HOLE(datum.link.bytes)); the
check that a filler has the slot's type at the families (HOLE(datum.link.check)); `reach`
(HOLE(datum.link.reach)).
-/

namespace Quod.Datum

public section

/-- An item with its families and slots bound. -/
structure Linked where
  item : Digest
  /-- Closed written types: only a family's own arguments are in scope. -/
  families : List Ty
  slots : List Digest
  packages : List Digest
  protocols : List Digest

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
        let slots ← linked.slots.mapM (store.resolveWithin depth)
        let packages ← linked.packages.mapM (store.resolvePackageWithin depth)
        pure (.mk code linked.families slots packages)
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
        let slots ← linked.slots.mapM (store.resolveWithin depth)
        let packages ← linked.packages.mapM (store.resolvePackageWithin depth)
        pure (.mk code linked.families slots packages)
      | _ => none
    | _ => none

end

/-- The linked definition under a digest, in hand: none if the digest names no linked
definition of the store, or one that reaches an item that the store lacks. A chain of fillers
is no longer than the store. -/
def Store.resolve (store : Store) (digest : Digest) : Option Resolved :=
  store.resolveWithin store.items.length digest

set_option warn.sorry false in
/-- The digests of everything that a linked item reaches, itself first. -/
def Store.reach (store : Store) (entry : Digest) : List Digest := sorry

end

end Quod.Datum
