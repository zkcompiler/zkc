module

public import Quod.Datum.Protocol
public import Quod.Datum.Digest

/-!
# Linked items, the store, names

A definition, a package and a description are open: their families and slots are parameters.
A linked item is a datum of its own: an item by its digest, the families it is read at, and
for each slot the digest of the linked item that fills it. So an item's digest does not change
when what it calls changes, and nothing is numbered.

SKELETON: the data is real. Owed: canonical bytes (HOLE(datum.link.bytes)); the check that a
filler has the slot's type at the families (HOLE(datum.link.check)); `reach`
(HOLE(datum.link.reach)).
-/

namespace Quod.Datum

@[expose] public section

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

set_option warn.sorry false in
/-- The digests of everything that a linked item reaches, itself first. -/
def Store.reach (store : Store) (entry : Digest) : List Digest := sorry

end

end Quod.Datum
