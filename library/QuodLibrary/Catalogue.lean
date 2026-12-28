module

public import QuodLibrary.Arithmetic.Unit
public import QuodLibrary.Arithmetic.Version2.Unit
public import QuodLibrary.Catalogue.Datum
public import QuodLibrary.Clear.Unit
public import QuodLibrary.Flat.Unit
public import QuodLibrary.HashTree.Unit
public import QuodLibrary.PrimeGroup.Unit
public import QuodLibrary.Transport.Unit

/-!
# The catalogue of the library

The versions of units that a published statement may speak of, each with its record and its meaning:
the transport of the line, the arithmetic of a field in two versions, a group of residues with its
scalars, and the three commitments, which are the tree of hashes, the flat hash and the payload in
the clear. Its records are the list that is data (`QuodLibrary.records`), and no two have one name.

No unit here declares a kind of oracle message, and none may where a deployment uses it: each
commitment of a deployment holds the kind that it serves (`Quod.Datum.CommitmentUse`). So a scheme
with a kind of its own is deployed at this catalogue with nothing beside it.
-/

namespace QuodLibrary

@[expose] public section

/-- **The catalogue.** -/
def catalogue : Demonstrandum.Catalogue :=
  [Transport.unit, Arithmetic.unit, Arithmetic.Version2.unit, PrimeGroup.unit, HashTree.unit,
    Flat.unit, Clear.unit]

/-- A name is that of one unit of the catalogue. -/
theorem catalogue_names : (catalogue.records.map (·.name)).Nodup := by decide +kernel

end

end QuodLibrary
