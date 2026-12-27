module

public import QuodLibrary.Catalogue
public import QuodLibrary.Transport.Proving

/-!
# What makes provers, beside the catalogue of the library

The transports of the library, each with what it makes of the program that speaks
(`Demonstrandum.Provers`). A published statement goes through the library's catalogue and names no
declaration of this module.

**The two cannot drift apart.** The unit of each version here is the one that the catalogue has
under its name (`provers_beside`), and at every use and every capacity the catalogue makes verifiers
exactly where this list makes provers (`proves_iff`).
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
  rcases inside with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl other
  · obtain ⟨_, _, _, _, -, rfl⟩ := Arithmetic.placed_of_meaning means
    rfl
  · obtain ⟨_, -, -, rfl⟩ := HashTree.placed_of_meaning means
    rfl
  · obtain ⟨_, -, -, rfl⟩ := Flat.placed_of_meaning means
    rfl
  · obtain ⟨-, rfl⟩ := Clear.placed_of_meaning means
    rfl

/-- **The catalogue makes verifiers exactly where the list makes provers**, at every use and every
capacity. -/
theorem proves_iff (use : UnitUse) (capacity : Nat) :
    (provers.place capacity use).isSome =
      ((catalogue.place capacity use).bind (·.wraps)).isSome := by
  by_cases named : Transport.record.name = use.unit
  · have here : catalogue.place capacity use = Transport.meaning use capacity := by
      rw [Demonstrandum.Catalogue.place, catalogue, List.find?_cons_of_pos (decide_eq_true named)]
      rfl
    have there : provers.place capacity use = Transport.provesAt use capacity := by
      rw [Provers.place, provers, List.find?_cons_of_pos (decide_eq_true named)]
      rfl
    rw [here, there, Transport.proves_iff]
  · have there : provers.place capacity use = none := by
      rw [Provers.place, provers, List.find?_cons_of_neg (by simpa using named)]
      rfl
    rw [there]
    refine (Option.isNone_iff_eq_none.mpr ?_ |> Option.not_isSome_iff_eq_none.mpr ∘
      Option.isNone_iff_eq_none.mp |> Bool.eq_false_iff.mpr).symm
    cases places : catalogue.place capacity use with
    | none => rfl
    | some placed =>
      obtain ⟨entry, here, means⟩ := Option.bind_eq_some_iff.mp places
      have same : entry.record.name = use.unit := of_decide_eq_true (List.find?_some here)
      exact wraps_of_catalogue (List.mem_of_find?_eq_some here) (fun is => named (is ▸ same)) means

end

end QuodLibrary
