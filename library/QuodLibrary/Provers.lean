module

public import QuodLibrary.Catalogue
public import QuodLibrary.Transport.Proving

/-!
# What makes provers, beside the catalogue of the library

The transports of the library, each with what it makes of the program that speaks
(`Demonstrandum.Provers`). A published statement goes through the library's catalogue and names no
declaration of this module.

**What ties the two.** The unit of each version here is the one that the catalogue has under its
name (`provers_beside`), and at every use and every capacity the catalogue has what makes verifiers
exactly where this list has what makes provers (`proves_iff`). So no version has one and not the
other.

**What does not follow** is anything of the programs that the two make: not that a prover is one of
its verifier, at the same slot, purpose and format, and not that the one is made of every program of
which the other is. A statement of completeness says of an instance that its verifier takes what the
prover gives that the statement names.
-/

namespace QuodLibrary

open Quod.Datum Demonstrandum

@[expose] public section

/-- **What makes the provers of the library's transports.** -/
def provers : Provers := [Transport.proving]

end

public section

/-- The units that make provers are units of the catalogue, with the same records. -/
theorem provers_beside : provers.Beside catalogue := by
  intro entry inside
  obtain rfl := List.mem_singleton.mp inside
  rfl

/-- No unit of the catalogue but the transport makes verifiers. -/
private theorem wraps_of_catalogue {entry : CatalogueUnit} (inside : entry ∈ catalogue)
    (other : entry.record.name ≠ Transport.record.name) {use : UnitUse} {capacity : Nat}
    {placed : PlacedUnit} (means : entry.meaning use capacity = some placed) :
    placed.wraps = none := by
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl other
  · obtain ⟨_, _, _, _, -, rfl⟩ := Arithmetic.placed_of_meaning (capacity := capacity) means
    rfl
  · obtain ⟨_, _, _, _, _, _, _, -, rfl⟩ :=
      PrimeGroup.placed_of_meaning (capacity := capacity) means
    rfl
  · obtain ⟨_, -, -, rfl⟩ := HashTree.placed_of_meaning (capacity := capacity) means
    rfl
  · obtain ⟨_, -, -, rfl⟩ := Flat.placed_of_meaning (capacity := capacity) means
    rfl
  · obtain ⟨-, rfl⟩ := Clear.placed_of_meaning (capacity := capacity) means
    rfl

/-- **The catalogue has what makes verifiers exactly where the list has what makes provers**, at
every use and every capacity. -/
theorem proves_iff (use : UnitUse) (capacity : Nat) :
    (provers.place capacity use).isSome =
      ((catalogue.place capacity use).bind (·.wraps)).isSome := by
  by_cases named : Transport.record.name = use.unit
  · have here : catalogue.place capacity use = Transport.meaning use capacity := by
      simp [Demonstrandum.Catalogue.place, catalogue, Transport.unit, named]
    have there : provers.place capacity use = Transport.provesAt use capacity := by
      simp [Provers.place, provers, Transport.proving, named]
    rw [here, there, Transport.proves_iff]
  · have there : provers.place capacity use = none := by
      simp [Provers.place, provers, Transport.proving, named]
    have nowhere : (catalogue.place capacity use).bind (·.wraps) = none := by
      cases places : catalogue.place capacity use with
      | none => rfl
      | some placed =>
        obtain ⟨entry, here, means⟩ := Option.bind_eq_some_iff.mp places
        have found := List.find?_some here
        have same : entry.record.name = use.unit := of_decide_eq_true found
        exact wraps_of_catalogue (List.mem_of_find?_eq_some here) (fun is => named (is ▸ same))
          means
    rw [there, nowhere]
    rfl

end

end QuodLibrary
