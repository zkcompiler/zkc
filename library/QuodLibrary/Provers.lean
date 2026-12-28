module

public import QuodLibrary.Catalogue
public import QuodLibrary.Clear.Proving
public import QuodLibrary.Flat.Proving
public import QuodLibrary.HashTree.Proving
public import QuodLibrary.Transport.Proving

/-!
# What a prover runs, beside the catalogue of the library

The units of the library of which a prover runs something, each with what it runs
(`Demonstrandum.Provers`): the transport with what it makes of the program that speaks, and the
three commitments with the programs that commit and present. A published statement goes through the
library's catalogue and names no declaration of this module.

**What ties the two.** The unit of each version here is the one that the catalogue has under its
name (`provers_beside`). At every use and every capacity the catalogue has what makes verifiers
exactly where this list has what makes provers (`proves_iff`), and it gives a verifier the code of a
commitment to a kind exactly where this list gives a prover what it runs of it (`commits_iff`). So
no version has one and not the other.

**What does not follow** is anything of the programs of the two: not that a prover is one of its
verifier, at the same slot, purpose and format, not that the one is made of every program of which
the other is, and not that a prover commits and presents as the check asks. A statement of
completeness says of an instance that its verifier takes what the prover gives that the statement
names.
-/

namespace QuodLibrary

open Quod.Datum Demonstrandum

@[expose] public section

/-- **What a prover runs of the units of the library.** -/
def provers : Provers := [Transport.proving, HashTree.proving, Flat.proving, Clear.proving]

end

public section

/-- The units of which a prover runs something are units of the catalogue, with the same records. -/
theorem provers_beside : provers.Beside catalogue := by
  intro entry inside
  simp only [provers, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl <;> rfl

/-- What a prover runs at a use goes with what the unit supplies there: it makes provers exactly
where the unit makes verifiers, and it runs a commitment to a kind exactly where a verifier has the
code of one. -/
private def Agree (runs : Option PlacedProver) (supplied : Option PlacedUnit) : Prop :=
  (runs.bind (·.proves)).isSome = (supplied.bind (·.wraps)).isSome ∧
    ∀ format types functions kind,
      (runs.bind (·.commits format types functions kind)).isSome =
        (supplied.bind (·.commits format types functions kind)).isSome

/-- Two options whose values give nothing agree. -/
private theorem both_none {α γ δ : Type} {β : Type 1} {one : Option α} {two : Option β}
    {first : α → Option γ} {second : β → Option δ} (left : ∀ a, one = some a → first a = none)
    (right : ∀ b, two = some b → second b = none) :
    (one.bind first).isSome = (two.bind second).isSome := by
  simp only [Option.bind_eq_none_iff.mpr left, Option.bind_eq_none_iff.mpr right, Option.isSome]

/-- At a use of a unit that is in both lists, each gives its own part of the unit. -/
private theorem places_of_name {unit : CatalogueUnit} {entry : ProvingUnit} {use : UnitUse}
    (named : unit.record.name = use.unit)
    (listed : catalogue.find? (·.record.name = unit.record.name) = some unit)
    (beside : provers.find? (·.record.name = unit.record.name) = some entry) (capacity : Nat) :
    catalogue.place capacity use = unit.meaning use capacity ∧
      provers.place capacity use = entry.runs use capacity := by
  rw [Demonstrandum.Catalogue.place, Provers.place, ← named, listed, beside]
  exact ⟨rfl, rfl⟩

/-- Of a unit of the catalogue that is not in the list a verifier has no transport and no
commitment, so a prover has nothing to run of it. -/
private theorem agree_unlisted {use : UnitUse} (other : ∀ entry ∈ provers,
    entry.record.name ≠ use.unit) (capacity : Nat) :
    Agree (provers.place capacity use) (catalogue.place capacity use) := by
  have nowhere : provers.place capacity use = none := by
    refine Option.bind_eq_none_iff.mpr fun entry found => ?_
    have named := List.find?_some found
    exact absurd (of_decide_eq_true named) (other entry (List.mem_of_find?_eq_some found))
  rw [nowhere]
  cases places : catalogue.place capacity use with
  | none => exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | some supplied =>
    obtain ⟨entry, here, means⟩ := Option.bind_eq_some_iff.mp places
    have found := List.find?_some here
    have named : entry.record.name = use.unit := of_decide_eq_true found
    have inside := List.mem_of_find?_eq_some here
    simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd named (other Transport.proving List.mem_cons_self)
    · obtain ⟨_, _, _, _, -, rfl⟩ := Arithmetic.placed_of_meaning (capacity := capacity) means
      exact ⟨rfl, fun _ _ _ _ => rfl⟩
    · obtain ⟨_, _, _, _, -, rfl⟩ :=
        Arithmetic.Version2.placed_of_meaning (capacity := capacity) means
      exact ⟨rfl, fun _ _ _ _ => rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, -, rfl⟩ :=
        PrimeGroup.placed_of_meaning (capacity := capacity) means
      exact ⟨rfl, fun _ _ _ _ => rfl⟩
    · exact absurd named (other HashTree.proving (by simp [provers]))
    · exact absurd named (other Flat.proving (by simp [provers]))
    · exact absurd named (other Clear.proving (by simp [provers]))

/-- What a prover runs at every use and every capacity goes with what the catalogue supplies
there. -/
private theorem agree (use : UnitUse) (capacity : Nat) :
    Agree (provers.place capacity use) (catalogue.place capacity use) := by
  by_cases other : ∀ entry ∈ provers, entry.record.name ≠ use.unit
  · exact agree_unlisted other capacity
  simp only [provers, List.mem_cons, List.not_mem_nil, or_false, not_forall, not_not] at other
  obtain ⟨entry, inside, named⟩ := other
  rcases inside with rfl | rfl | rfl | rfl
  · obtain ⟨there, here⟩ := places_of_name (unit := Transport.unit) named rfl rfl capacity
    rw [there, here]
    refine ⟨Transport.proves_iff use capacity, fun _ _ _ _ => both_none ?_ ?_⟩
    · intro _ runs
      obtain ⟨_, -, -, rfl⟩ := Transport.proves_of_provingAt runs
      rfl
    · intro _ means
      obtain ⟨_, -, -, rfl⟩ := Transport.placed_of_meaning means
      rfl
  · obtain ⟨there, here⟩ := places_of_name (unit := HashTree.unit) named rfl rfl capacity
    rw [there, here]
    refine ⟨both_none ?_ ?_, HashTree.commits_iff use capacity⟩
    · intro _ runs
      obtain ⟨_, -, -, rfl⟩ := HashTree.run_of_provingAt (capacity := capacity) runs
      rfl
    · intro _ means
      obtain ⟨_, -, -, rfl⟩ := HashTree.placed_of_meaning (capacity := capacity) means
      rfl
  · obtain ⟨there, here⟩ := places_of_name (unit := Flat.unit) named rfl rfl capacity
    rw [there, here]
    refine ⟨both_none ?_ ?_, Flat.commits_iff use capacity⟩
    · intro _ runs
      obtain ⟨_, -, -, rfl⟩ := Flat.run_of_provingAt (capacity := capacity) runs
      rfl
    · intro _ means
      obtain ⟨_, -, -, rfl⟩ := Flat.placed_of_meaning (capacity := capacity) means
      rfl
  · obtain ⟨there, here⟩ := places_of_name (unit := Clear.unit) named rfl rfl capacity
    rw [there, here]
    refine ⟨both_none ?_ ?_, Clear.commits_iff use capacity⟩
    · intro _ runs
      obtain ⟨-, rfl⟩ := Clear.run_of_provingAt (capacity := capacity) runs
      rfl
    · intro _ means
      obtain ⟨-, rfl⟩ := Clear.placed_of_meaning (capacity := capacity) means
      rfl

/-- **The catalogue has what makes verifiers exactly where the list has what makes provers**, at
every use and every capacity. -/
theorem proves_iff (use : UnitUse) (capacity : Nat) :
    ((provers.place capacity use).bind (·.proves)).isSome =
      ((catalogue.place capacity use).bind (·.wraps)).isSome :=
  (agree use capacity).1

/-- **The catalogue gives a verifier the code of a commitment to a kind exactly where the list gives
a prover what it runs of it**, at every use, every capacity and every format. -/
theorem commits_iff (use : UnitUse) (capacity format : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) :
    ((provers.place capacity use).bind (·.commits format types functions kind)).isSome =
      ((catalogue.place capacity use).bind (·.commits format types functions kind)).isSome :=
  (agree use capacity).2 format types functions kind

end

end QuodLibrary
