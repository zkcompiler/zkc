module

public import Quod.Description.Tally

/-!
# The demand of coins of the public verifiers

A tally of the public verifiers (`demandTally`, by the fold of `Quod.Description.Tally`): how many
coins they draw in a maximal run of coins at most, and of which types, at the naturals of a run,
with no program and no hearing. A run is closed by what the verifiers hear; a call continues the run
that is open, since a child's first coin is drawn where its parent's are and the child hears in the
parent's place; a branch is read at each of its arms and the arms are joined, the open run and the
widest one each at the most of the arms'; a public computation and a told check draw nothing. So the
demand is a bound of every path of the verifiers at those naturals: on each path no run has more
than `widest` coins, and each coin is of a type in `types`. It is exact on a view with no branch.

The demand is none where the verifiers of the description or of one that it links do not only hear
(`ResolvedDescription.passive`), and where the fold is none, since the tally refuses nothing.
-/

namespace Quod.Datum

@[expose] public section

/-- The demand of coins of the public verifiers so far. -/
structure Demand where
  /-- The coins of the run still open: drawn since the verifiers last heard. -/
  opened : Nat := 0
  /-- The most coins of one run so far, the open one among them. -/
  widest : Nat := 0
  /-- The types of the coins, each once, in the order in which each is first drawn. -/
  types : List GroundTy := []

/-- Whether a coin of a type is drawn so far. -/
def Demand.draws (demand : Demand) (type : GroundTy) : Bool := demand.types.any (·.same type)

/-- One coin more of a type in the open run. -/
def Demand.draw (type : GroundTy) (demand : Demand) : Demand :=
  { opened := demand.opened + 1, widest := max demand.widest (demand.opened + 1),
    types := if demand.draws type then demand.types else demand.types ++ [type] }

/-- The demand after one of two paths: the open run and the widest one each at the most of the two,
and the types of both. -/
def Demand.join (first second : Demand) : Demand :=
  { opened := max first.opened second.opened, widest := max first.widest second.widest,
    types := first.types ++ second.types.filter fun type => !first.draws type }

/-- A type that is drawn before a coin is drawn after it. -/
theorem Demand.mem_draw_of_mem {demand : Demand} {type other : GroundTy}
    (member : other ∈ demand.types) : other ∈ (demand.draw type).types := by
  unfold Demand.draw
  dsimp only
  split
  · exact member
  · exact List.mem_append_left _ member

/-- The type of a coin is drawn after the coin. -/
theorem Demand.mem_draw (demand : Demand) (type : GroundTy) : type ∈ (demand.draw type).types := by
  unfold Demand.draw
  dsimp only
  split
  · rename_i drawn
    obtain ⟨other, member, same⟩ := List.any_eq_true.mp drawn
    exact GroundTy.same_eq_true.mp same ▸ member
  · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- A type of the second of two paths is one of both. -/
theorem Demand.mem_join_of_mem_right (first : Demand) {second : Demand} {type : GroundTy}
    (member : type ∈ second.types) : type ∈ (first.join second).types := by
  unfold Demand.join
  dsimp only
  by_cases drawn : first.draws type = true
  · obtain ⟨other, there, same⟩ := List.any_eq_true.mp drawn
    exact List.mem_append_left _ (GroundTy.same_eq_true.mp same ▸ there)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨member, by simpa using drawn⟩)

/-- **The demand as a tally**: what is heard closes the open run, a coin is one more in it, and a
branch is the most of its arms'. -/
def demandTally : Tally Demand where
  hear _ demand := some { demand with opened := 0 }
  draw type demand := some (demand.draw type)
  join first second := some (first.join second)

/-- **The demand of coins** of the public verifiers of a linked description at its naturals, the
instance's and then its own: the fold from no coin. None where the verifiers do not only hear. -/
def ResolvedDescription.demand (root : ResolvedDescription) (naturals : List Nat) :
    Option Demand :=
  if root.passive then root.tally demandTally naturals {} else none

end

end Quod.Datum
