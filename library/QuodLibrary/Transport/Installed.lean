module

public import Demonstrandum.Bridge.Opening.Services
public import QuodLibrary.Transport.Line
public import QuodLibrary.Transport.Unit

/-!
# A deployment over the line is a table of services

A theorem about a verifier over the line is stated at a table of services
(`Demonstrandum.Opening.ServiceTable`): the hash of the line, and beside it a hash for each other
service. **Whatever a catalogue with the transport means by a deployment over the line is such a
table** (`table_of_means`), whichever commitments and other units the deployment uses, and the unit
of the line is installed there (`LineInstallation`). So such a theorem can be stated at what every
deployment means. This table counts the queries of each hash under the class at which they are
charged. A theorem that counts them under other classes is stated at another table of the same
services.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening

public section

variable {catalogue : Catalogue} {v : Vocabulary} {a : Assembly v} {choices : DeploymentChoices}
  {capacity : Nat}

/-- **Whatever a catalogue means by a deployment over the line is a table of services**: the hash of
the line at the key of its use, and a hash for every service of every other use, each counted under
the class at which it is charged. -/
theorem table_of_means
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    {purpose : List UInt8} {key : Key} {width : Nat} {implementations : List Implementation}
    (line : choices.carrier = .line purpose ⟨key, record.name, [width], implementations⟩)
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∃ (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
      (hashes : List (HashService a.library.interpretation)),
      (∀ hash ∈ hashes, hash.counted = hash.charge) ∧
      (ServiceTable.mk (X := ByteArray) (Seed := Seed width capacity)
        ⟨a.library, a.sampling, key, key.counted hashClass, [port width capacity],
          linePort a.library.interpretation found⟩ hashes).assembly = a ∧
      LineInstallation a.library.interpretation width capacity := by
  have valid := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Catalogue.valid_of_assembly means)).1).1
  have all : choices.all = ⟨key, record.name, [width], implementations⟩ ::
      (choices.commitments.map (·.use) ++ choices.uses) := by
    simp [DeploymentChoices.all, DeploymentChoices.parts, line, Carrier.transport?,
      Function.comp_def]
  obtain ⟨placed, here, together, rfl, services, supplied, rfl⟩ := Catalogue.exists_together means
  rw [all] at here
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at here
  obtain ⟨first, supplies, rest, -, rfl⟩ := here
  obtain ⟨entry, named, means⟩ := Option.bind_eq_some_iff.mp supplies
  cases carried.symm.trans named
  have means : meaning ⟨key, record.name, [width], implementations⟩ capacity = some first := means
  obtain ⟨_, given, -, rfl⟩ := placed_of_meaning means
  cases given
  unfold PlacedUnit.allServices at supplied
  split at supplied
  · next own others mine _ =>
    cases supplied
    obtain ⟨found, rfl⟩ := services_of_placed _ mine
    let hashes := others.map fun recipe => HashService.ofRecipe recipe.install.service.charge recipe
    have same : hashes.map HashService.service = others := by
      rw [List.map_map]
      exact (List.map_congr_left fun recipe _ => HashService.service_ofRecipe _ recipe).trans
        (List.map_id _)
    refine ⟨found, hashes, ?_, ?_, ?_⟩
    · intro hash inside
      obtain ⟨recipe, -, rfl⟩ := List.mem_map.mp inside
      cases recipe
      rfl
    · exact congrArg (Assembly.mk (PlacedUnit.library together) (PlacedUnit.sampling together)
        <| oracle _ found key (key.counted hashClass) :: ·) same
    · exact .ofLibrary _ valid found List.mem_cons_self
  · cases supplied

end

end QuodLibrary.Transport
