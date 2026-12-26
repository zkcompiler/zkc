module

public import Demonstrandum.Bridge.Opening.Cells
public import Demonstrandum.Bridge.Opening.Shares
public import Demonstrandum.Bridge.World.Ownership
public import Demonstrandum.Semantics.Checked.EffectBound
public import QuodLibrary.Transport.Opening.Datum

/-!
# What the programs of commitments ask

No service of a table answers a sample, for the model draws it (`sample_unserved`). The programs of
the kinds ask only what the commits and the presents of the uses declare, at every label that a use
serves (`programs_only`), where the package that commits is checked.

So where the commits and the presents declare no sample, the programs of the kinds are the same at
every tape of samples (`Demonstrandum.resolved_of_only`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment

/-- No service of a valid assembly answers a sample. -/
theorem sample_unserved {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
    (a : ServiceTable v X Seed) (valid : a.assembly.valid = true) :
    Core.sample.key ∉ a.served := by
  have none_ : ∀ service ∈ a.assembly.names.services, Core.sample.key ∉ service.operations := by
    intro service installed owns
    have available := Ownership.noncore (Assembly.routes valid) installed owns
    exact absurd available (by decide +kernel)
  intro member
  rcases List.mem_append.mp member with line | hashed
  · exact none_ _ (List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self)) line
  · obtain ⟨hash, inside, port⟩ := List.mem_flatMap.mp hashed
    exact none_ _ (List.mem_map_of_mem (List.mem_map_of_mem
      (List.mem_cons_of_mem _ (List.mem_map_of_mem inside)))) port

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use}

/-- **The programs of the kinds ask only what the commits and the presents of the uses declare**,
at every label. -/
theorem programs_only (programs : Programs I (groundsOf uses)) (setups : SetupsOf I uses)
    (commitShares : ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) programs entry.1 entry.2)
    (vocabulary : Vocabulary)
    (checked : (committingInHand vocabulary uses).checked v false = true) :
    (∀ label payload, Effects.Only (proversAsk uses) (programs.commit label payload)) ∧
      ∀ label payload kept index,
        Effects.Only (proversAsk uses) (programs.present label payload kept index) := by
  have each : ∀ use ∈ uses, use.code.commit.checked v false = true ∧
      use.code.present.checked v false = true := by
    intro use member
    simp only [committingInHand, ResolvedPackage.checked, Bool.and_eq_true] at checked
    have all := checkedAll_iff.mp checked.1.2
    exact ⟨all (use.code.commit, []) (List.mem_flatMap.mpr ⟨_, member, by simp⟩),
      all (use.code.present, []) (List.mem_flatMap.mpr ⟨_, member, by simp⟩)⟩
  constructor
  · intro label payload
    obtain ⟨entry, inside, kind⟩ := entry_of_served setups payload.property
    have member := (List.of_mem_zip inside).1
    have only := Effects.of_checked I false _ (each _ member).1 label.naturals
      [entry.2, encode I.carrier (label.payload v) payload.val]
    rw [(commitShares entry inside).commit label payload kind] at only
    exact only.of_map.mono fun _ asked => List.mem_flatMap.mpr
      ⟨_, member, List.mem_append_left _ asked⟩
  · intro label payload kept index
    obtain ⟨entry, inside, kind⟩ := entry_of_served setups payload.property
    have member := (List.of_mem_zip inside).1
    have only := Effects.of_checked I false _ (each _ member).2 label.naturals
      [entry.2, encode I.carrier (label.payload v) payload.val, encode I.carrier _ kept,
        encode I.carrier _ index.val]
    rw [(commitShares entry inside).present label payload kept index kind] at only
    exact only.of_map.mono fun _ asked => List.mem_flatMap.mpr
      ⟨_, member, List.mem_append_right _ asked⟩

end QuodLibrary.Transport

end
