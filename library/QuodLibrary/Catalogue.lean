module

public import QuodLibrary.Arithmetic.Unit
public import QuodLibrary.Catalogue.Datum
public import QuodLibrary.Clear.Unit
public import QuodLibrary.Flat.Unit
public import QuodLibrary.HashTree.Unit
public import QuodLibrary.PrimeGroup.Unit
public import QuodLibrary.Transport.Unit

/-!
# The catalogue of the library

The versions of units that a published statement may speak of, each with its record and its meaning:
the transport of the line, the arithmetic of a field, a group of residues with its scalars, and the
three commitments, which are the tree of hashes, the flat hash and the payload in the clear. Its
records are the list that is data (`QuodLibrary.records`), and no two have one name.

No unit here declares a kind of oracle message (`kinds_of_declares`). A deployment closes where its
commitments are to the kinds that its units declare and to no other
(`Quod.Datum.DeploymentChoices.serves`). So what closes at this catalogue commits to nothing
(`uncommitted_of_serves`), and a deployment with a commitment closes at a catalogue that has a unit
with its kind beside these.
-/

namespace QuodLibrary

@[expose] public section

/-- **The catalogue.** -/
def catalogue : Demonstrandum.Catalogue :=
  [Transport.unit, Arithmetic.unit, PrimeGroup.unit, HashTree.unit, Flat.unit, Clear.unit]

/-- A name is that of one unit of the catalogue. -/
theorem catalogue_names : (catalogue.records.map (·.name)).Nodup := by decide +kernel

end

public section

open Quod.Datum

/-- No unit of the catalogue declares a kind of oracle message, at any key and at any settings. -/
theorem kinds_of_declares {record : UnitRecord} (inside : record ∈ catalogue.records) {use : Key}
    {arguments : List Nat} {capacity : Nat} {data : UnitData}
    (declares : record.declares use arguments capacity = some data) : data.owned.kinds = [] := by
  simp only [Demonstrandum.Catalogue.records, catalogue, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [Transport.unit, Transport.record, Arithmetic.unit, Arithmetic.record,
      PrimeGroup.unit, PrimeGroup.record, HashTree.unit, HashTree.record, Flat.unit, Flat.record,
      Clear.unit, Clear.record] at declares
    split at declares
    · try split at declares
      all_goals first | (cases declares; rfl) | cases declares
    · cases declares

/-- **Commitments that serve the kinds which units of the catalogue declare are none.** Closing asks
of a deployment that its commitments serve the kinds of its units, so what closes at the catalogue
commits to nothing. -/
theorem uncommitted_of_serves {choices : DeploymentChoices} {capacity : Nat}
    {found : List (UnitRecord × UnitData)}
    (finds : choices.found catalogue.records capacity = some found)
    (serves : choices.serves (found.flatMap (·.2.owned.kinds)) = true) :
    choices.commitments = [] := by
  have bare : found.flatMap (·.2.owned.kinds) = [] := by
    have each := List.mapM_eq_some_iff_forall₂.mp finds
    clear finds serves
    generalize choices.parts = parts at each
    induction each with
    | nil => rfl
    | cons finds _ others =>
      obtain ⟨record, named, finds⟩ := Option.bind_eq_some_iff.mp finds
      split at finds
      · obtain ⟨data, declares, rfl⟩ := Option.map_eq_some_iff.mp finds
        rw [List.flatMap_cons, others, List.append_nil]
        exact kinds_of_declares (List.mem_of_find?_eq_some named) declares
      · cases finds
  cases same : choices.commitments with
  | nil => rfl
  | cons first others => simp [bare, DeploymentChoices.serves, same] at serves

end

end QuodLibrary
