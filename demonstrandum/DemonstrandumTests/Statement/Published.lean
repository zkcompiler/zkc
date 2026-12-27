module

public import Demonstrandum.Statement.Published
import Demonstrandum.Statement.Published.Laws

/-!
# A statement whose reading is the model's at every key

A published statement gives each primitive type a type of Lean, and says that the model gives it the
same where the claim or the witness names it. `SoundThroughout` and `CompleteThroughout` say this of
every primitive type, and all else as the published forms do.

- The published form and this clause are together the same as they (`soundThroughout_iff`,
  `completeThroughout_iff`). So a statement whose reading is the model's at every key gives these
  too. Those that the repeated round and equal ratio over the line publish are such, by definition,
  and their tests have them in both forms. Those of the opened entry are not, since its tree says a
  digest in a primitive type, which neither the claim nor the witness names. Its tests have both
  statements in this form at the model's reading.
- At any reading the published form is the same as one of these: at some reading that agrees with
  its own on the claim and on the witness, with the same relation of their values
  (`sound_iff_throughout`, `complete_iff_throughout`).
-/

namespace DemonstrandumTests.Statement.Published

open Demonstrandum Quod.Datum

@[expose] public section

/-- Soundness of an instance, where the reading of the primitive types is the model's at every
key. -/
structure SoundThroughout (catalogue : Catalogue) (deployed : Instance) (types : Carriers)
    (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) : Prop where
  /-- Some claim has no witness. -/
  unrelated : ∃ stated, ∀ known, ¬ relation stated known
  /-- The bound is below one for a player that asks nothing. -/
  below : bound (fun _ => 0) < 1
  /-- The instance runs at a model whose types the reading has at every key. Some code gives there
  the value true of the claims and the witnesses that are related, and of no others, and the bound
  holds of every player of the game at this code. -/
  bounded : ∃ (v : Vocabulary) (a : Assembly v), deployed.RunsAt catalogue claim a ∧
    ∃ (same : types = a.model.interpretation.carrier) (code : Resolved),
      (∀ stated known, inRelation a.model.interpretation code deployed.naturals claim witness
        (same ▸ stated) (same ▸ known) ↔ relation stated known) ∧
      (a.model.sound deployed.verifier code deployed.naturals claim .bytes witness).boundedBy bound

/-- Completeness of an instance and a prover, where the reading of the primitive types is the
model's at every key. -/
structure CompleteThroughout (catalogue : Catalogue) (deployed : Instance) (prover : Resolved)
    (types : Carriers) (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) : Prop where
  /-- Some claim has a witness. -/
  related : ∃ stated known, relation stated known
  /-- The bound is below one for a player that asks nothing. -/
  below : bound (fun _ => 0) < 1
  /-- The instance runs at a model whose types the reading has at every key, and the prover is a
  program of it. Some code gives there the value true of the claims and the witnesses that are
  related, and of no others, and the bound holds of every player of the game at this code. -/
  bounded : ∃ (v : Vocabulary) (a : Assembly v), deployed.RunsAt catalogue claim a ∧
    a.model.IsProgram prover deployed.naturals [.bytes, claim, witness] .bytes ∧
    ∃ (same : types = a.model.interpretation.carrier) (code : Resolved),
      (∀ stated known, inRelation a.model.interpretation code deployed.naturals claim witness
        (same ▸ stated) (same ▸ known) ↔ relation stated known) ∧
      (a.model.complete deployed.verifier prover code deployed.naturals claim .bytes
        witness).boundedBy bound

variable {v : Vocabulary} {a : Assembly v} {catalogue : Catalogue} {deployed : Instance}
  {prover : Resolved} {types : Carriers} {claim witness : GroundTy}
  {relation : Relates types claim witness} {bound : Budget → ENNReal}

/-- **This is soundness as it is published, with a reading that is the model's at every key.** -/
theorem soundThroughout_iff
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) :
    SoundThroughout catalogue deployed types claim witness relation bound ↔
      deployed.Sound catalogue types claim witness relation bound ∧
        types = a.model.interpretation.carrier := by
  constructor
  · rintro ⟨unrelated, below, w, b, runs, same, code, both, bounded⟩
    obtain ⟨rfl, alike⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (meant.symm.trans runs.meant))
    obtain rfl := eq_of_heq alike
    exact ⟨⟨unrelated, below, _, _, runs, code, (Computes.iff_of_same same).mpr both, bounded⟩,
      same⟩
  · rintro ⟨holds, same⟩
    obtain ⟨runs, code, computes, bounded⟩ := holds.at_meant meant
    exact ⟨holds.unrelated, holds.below, _, _, runs, same, code,
      (Computes.iff_of_same same).mp computes, bounded⟩

/-- **The same of completeness.** -/
theorem completeThroughout_iff
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) :
    CompleteThroughout catalogue deployed prover types claim witness relation bound ↔
      deployed.Complete catalogue prover types claim witness relation bound ∧
        types = a.model.interpretation.carrier := by
  constructor
  · rintro ⟨related, below, w, b, runs, program, same, code, both, bounded⟩
    obtain ⟨rfl, alike⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (meant.symm.trans runs.meant))
    obtain rfl := eq_of_heq alike
    exact ⟨⟨related, below, _, _, runs, program, code, (Computes.iff_of_same same).mpr both,
      bounded⟩, same⟩
  · rintro ⟨holds, same⟩
    obtain ⟨runs, program, code, computes, bounded⟩ := holds.at_meant meant
    exact ⟨holds.related, holds.below, _, _, runs, program, same, code,
      (Computes.iff_of_same same).mp computes, bounded⟩

/-- **Soundness as it is published is, at every reading, one that says it of every primitive type**:
at some reading with the same types for the claim and the witness, and with one relation of their
values. -/
theorem sound_iff_throughout : deployed.Sound catalogue types claim witness relation bound ↔
    ∃ (whole : Carriers) (stating : AgreeOn types whole claim)
      (knowing : AgreeOn types whole witness),
      SoundThroughout catalogue deployed whole claim witness (fun stated known =>
        relation (cast stating.el_eq.symm stated) (cast knowing.el_eq.symm known)) bound := by
  constructor
  · rintro ⟨⟨stated, none⟩, below, v, a, runs, code, computes, bounded⟩
    obtain ⟨whole, stating, knowing, same, both⟩ := Computes.iff_everywhere.mp computes
    refine ⟨whole, stating, knowing, ⟨cast stating.el_eq stated, fun known held =>
      none (cast knowing.el_eq.symm known) ?_⟩, below, v, a, runs, same, code, both, bounded⟩
    simpa only [cast_cast, cast_eq] using held
  · rintro ⟨whole, stating, knowing, ⟨stated, none⟩, below, v, a, runs, same, code, both, bounded⟩
    refine ⟨⟨cast stating.el_eq.symm stated, fun known held => none (cast knowing.el_eq known) ?_⟩,
      below, v, a, runs, code,
      Computes.iff_everywhere.mpr ⟨whole, stating, knowing, same, both⟩, bounded⟩
    simpa only [cast_cast, cast_eq] using held

/-- **The same of completeness.** -/
theorem complete_iff_throughout :
    deployed.Complete catalogue prover types claim witness relation bound ↔
      ∃ (whole : Carriers) (stating : AgreeOn types whole claim)
        (knowing : AgreeOn types whole witness),
        CompleteThroughout catalogue deployed prover whole claim witness (fun stated known =>
          relation (cast stating.el_eq.symm stated) (cast knowing.el_eq.symm known)) bound := by
  constructor
  · rintro ⟨⟨stated, known, held⟩, below, v, a, runs, program, code, computes, bounded⟩
    obtain ⟨whole, stating, knowing, same, both⟩ := Computes.iff_everywhere.mp computes
    refine ⟨whole, stating, knowing, ⟨cast stating.el_eq stated, cast knowing.el_eq known, ?_⟩,
      below, v, a, runs, program, same, code, both, bounded⟩
    simpa only [cast_cast, cast_eq] using held
  · rintro ⟨whole, stating, knowing, ⟨_, _, held⟩, below, v, a, runs, program, same, code, both,
      bounded⟩
    exact ⟨⟨_, _, held⟩, below, v, a, runs, program, code,
      Computes.iff_everywhere.mpr ⟨whole, stating, knowing, same, both⟩, bounded⟩

end

end DemonstrandumTests.Statement.Published
