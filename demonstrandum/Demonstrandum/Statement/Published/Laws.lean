module

public import Demonstrandum.Statement.Catalogue.Agree
public import Demonstrandum.Statement.Published.Verdict

/-!
# What a published statement says of an instance in hand

- A statement at a digest holds of every instance with that digest, or two different sequences of
  bytes, one hashed for each of two instances, have one SHA-256 (`Sound.holds_or_collides`,
  `Complete.holds_or_collides`). So whoever holds an instance and finds its digest in a theorem has
  the theorem of that instance, as far as no collision is known.
- What is said of an instance is said at the one assembly that the catalogue gives its deployment
  (`Instance.Sound.at_meant`, `Instance.Complete.at_meant`). Nothing is said of an instance that is
  not well formed (`Instance.not_sound_of_refused`, `Instance.not_complete_of_refused`).
- A statement about an instance is of the units that its deployment names, and of no other of the
  catalogue. It holds at every catalogue that has the same units under these names
  (`Instance.Sound.at_units`, `Instance.Complete.at_units`, over `Catalogue.Agree`), so whoever
  reads one may read it at these units alone. The verdict of the instance is one at both
  (`Instance.verdict_at_units`).
- The pins of an instance are of the units of that assembly (`Instance.pinned`): the digest
  of declarations in each is that of what the unit at its place declares there. So whoever knows
  what a pin is the digest of knows what that unit declares, or two sequences of bytes collide
  (`UnitData.eq_or_collide`).
- Which code computes the relation does not matter (`Computes.sound_eq`, `Computes.complete_eq`),
  and code computes one relation of the values of a claim and a witness (`Computes.unique`). So a
  statement for one that it computes is a statement for every other (`Instance.Sound.of_computes`,
  `Instance.Complete.of_computes`).
- What a statement takes a primitive type for says something of the model where the claim or the
  witness names this type, and there alone: with one relation of their values it holds at every
  reading that agrees on these two (`Instance.Sound.at_types`, `Instance.Complete.at_types`). What
  the model takes another type for, it does not say.
- At types that are the model's at every key code computes a relation exactly where it gives the
  value true of the claims and the witnesses that are related, and of no others
  (`Computes.iff_of_same`). At any types it computes one exactly where it computes, of the same
  values, a relation at such types (`Computes.iff_everywhere`).
- A verifier that accepts something of every claim is sound at no relation and no bound
  (`Instance.not_sound_of_accepts`), and with a prover whose proofs the verifier refuses an instance
  is complete at none (`Instance.not_complete_of_refuses`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {catalogue : Catalogue} {types : Carriers} {claim witness : GroundTy}
  {relation : Relates types claim witness} {bound : Budget → ENNReal}

/-! ## At a digest -/

/-- **A published soundness is that of the instance in hand**, where its digest is the one that the
statement names, or two of the sequences of bytes that are hashed collide. -/
theorem Sound.holds_or_collides {deployed : Instance}
    (holds : Sound catalogue deployed.digest types claim witness relation bound) :
    deployed.Sound catalogue types claim witness relation bound ∨
      ∃ other : Instance, CollisionIn other.inputs deployed.inputs := by
  obtain ⟨other, named, sound⟩ := holds
  rcases Instance.eq_or_collide named with rfl | collide
  · exact .inl sound
  · exact .inr ⟨other, collide⟩

/-- **A published completeness is that of the instance and the prover in hand**, where their digests
are the ones that the statement names, or two of the sequences of bytes that are hashed collide. -/
theorem Complete.holds_or_collides {deployed : Instance} {prover : Resolved}
    (holds : Complete catalogue deployed.digest prover.number types claim witness relation
      bound) :
    deployed.Complete catalogue prover types claim witness relation bound ∨
      (∃ other : Instance, CollisionIn other.inputs deployed.inputs) ∨
        ∃ other : Resolved, CollisionIn other.inputs prover.inputs := by
  obtain ⟨other, code, named, proves, complete⟩ := holds
  rcases Instance.eq_or_collide named with rfl | collide
  · rcases Resolved.eq_or_collide_of_number (congrArg Fin.val proves) with rfl | collide
    · exact .inl complete
    · exact .inr (.inr ⟨code, collide⟩)
  · exact .inr (.inl ⟨other, collide⟩)

/-! ## At an instance -/

variable {deployed : Instance} {prover : Resolved} {v : Vocabulary} {a : Assembly v}

/-- **Soundness of an instance is said at the assembly that the catalogue gives its deployment.** -/
theorem _root_.Quod.Datum.Instance.Sound.at_meant
    (holds : deployed.Sound catalogue types claim witness relation bound)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) :
    deployed.RunsAt catalogue claim a ∧
      ∃ code, Computes a.model.interpretation code deployed.naturals relation ∧
        (a.model.sound deployed.verifier code deployed.naturals claim .bytes
          witness).boundedBy bound := by
  obtain ⟨-, -, w, b, runs, holds⟩ := holds
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (meant.symm.trans runs.meant))
  obtain rfl := eq_of_heq same
  exact ⟨runs, holds⟩

/-- **Completeness of an instance and a prover is said at the assembly that the catalogue gives the
deployment.** -/
theorem _root_.Quod.Datum.Instance.Complete.at_meant
    (holds : deployed.Complete catalogue prover types claim witness relation bound)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) :
    deployed.RunsAt catalogue claim a ∧
      a.model.IsProgram prover deployed.naturals [.bytes, claim, witness] .bytes ∧
      ∃ code, Computes a.model.interpretation code deployed.naturals relation ∧
        (a.model.complete deployed.verifier prover code deployed.naturals claim .bytes
          witness).boundedBy bound := by
  obtain ⟨-, -, w, b, runs, holds⟩ := holds
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (meant.symm.trans runs.meant))
  obtain rfl := eq_of_heq same
  exact ⟨runs, holds⟩

/-- An instance that is not well formed is not sound, whatever is claimed of it. -/
theorem _root_.Quod.Datum.Instance.not_sound_of_refused
    (refused : deployed.wellFormed catalogue = false) :
    ¬ deployed.Sound catalogue types claim witness relation bound := by
  rintro ⟨-, -, _, _, runs, -⟩
  exact Bool.false_ne_true (refused.symm.trans runs.formed)

/-- An instance that is not well formed is not complete, whatever is claimed of it. -/
theorem _root_.Quod.Datum.Instance.not_complete_of_refused
    (refused : deployed.wellFormed catalogue = false) :
    ¬ deployed.Complete catalogue prover types claim witness relation bound := by
  rintro ⟨-, -, _, _, runs, -⟩
  exact Bool.false_ne_true (refused.symm.trans runs.formed)

/-! ## At the units that a deployment names -/

section Agree

variable {other : Catalogue} (agree : catalogue.Agree other deployed.deployment.choices.all)
include agree

/-- The hashes of the units that a deployment names are the same at both. -/
private theorem owned_of_agree :
    catalogue.owned deployed.deployment = other.owned deployed.deployment :=
  List.filterMap_congr fun use inside => by rw [agree.place _ inside]

/-- An instance is well formed at both of two catalogues that agree at the uses of its deployment,
or at neither. -/
theorem _root_.Quod.Datum.Instance.wellFormed_at_units :
    deployed.wellFormed catalogue = deployed.wellFormed other := by
  simp only [Quod.Datum.Instance.wellFormed, ClosedDeployment.closed, DeploymentChoices.close,
    agree.found, owned_of_agree agree, agree.carries]

/-- **An instance has one verdict at both.** -/
theorem _root_.Quod.Datum.Instance.verdict_at_units (claim proof : List UInt8) :
    deployed.verdict catalogue claim proof = deployed.verdict other claim proof := by
  simp only [Quod.Datum.Instance.verdict, Catalogue.answers, Instance.wellFormed_at_units agree,
    owned_of_agree agree, agree.assembly]

/-- An instance that runs at a catalogue runs at every one that agrees with it at the uses of its
deployment, at the same assembly. -/
theorem _root_.Quod.Datum.Instance.RunsAt.at_units (runs : deployed.RunsAt catalogue claim a) :
    deployed.RunsAt other claim a :=
  ⟨Instance.wellFormed_at_units agree ▸ runs.formed, agree.assembly _ ▸ runs.meant, runs.verifies,
    runs.total⟩

/-- **Soundness of an instance is a statement about the units that its deployment names**: it holds
at every catalogue that has the same units under their names. -/
theorem _root_.Quod.Datum.Instance.Sound.at_units
    (sound : deployed.Sound catalogue types claim witness relation bound) :
    deployed.Sound other types claim witness relation bound :=
  ⟨sound.unrelated, sound.below,
    let ⟨v, a, runs, bounded⟩ := sound.bounded
    ⟨v, a, runs.at_units agree, bounded⟩⟩

/-- **So is completeness.** -/
theorem _root_.Quod.Datum.Instance.Complete.at_units
    (complete : deployed.Complete catalogue prover types claim witness relation bound) :
    deployed.Complete other prover types claim witness relation bound :=
  ⟨complete.related, complete.below,
    let ⟨v, a, runs, bounded⟩ := complete.bounded
    ⟨v, a, runs.at_units agree, bounded⟩⟩

end Agree

/-! ## The pins -/

/-- **The pins of an instance are of the units of its model.** The digest of declarations in the pin
of each use is that of what the unit at the same place declares in the model. -/
theorem _root_.Quod.Datum.Instance.pinned (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) :
    deployed.deployment.pins.map (·.declarations) = a.library.declarations.map (·.digest) := by
  simp only [Quod.Datum.Instance.wellFormed, ClosedDeployment.closed, Bool.and_eq_true,
    beq_iff_eq] at formed
  obtain ⟨found, finds, same⟩ := DeploymentChoices.found_of_close formed.1.1.2
  rw [same, ← Catalogue.found_of_assembly meant finds]
  simp only [List.map_map]
  rfl

/-! ## The code of the relation -/

variable {naturals : List Nat} {first second : Resolved} {model : Model v}

/-- What the code of a relation says of a claim and a witness of the model's types. -/
theorem Computes.iff {I : Interpretation v} (computes : Computes I first naturals relation)
    (stated : El I.carrier claim) (known : El I.carrier witness) :
    inRelation I first naturals claim witness stated known ↔
      relation (cast computes.1.el_eq.symm stated) (cast computes.2.1.el_eq.symm known) := by
  simpa only [cast_cast, cast_eq] using computes.2.2 (cast computes.1.el_eq.symm stated)
    (cast computes.2.1.el_eq.symm known)

/-- Two pieces of code that compute one relation hold of the same claims and witnesses. -/
theorem Computes.inRelation_eq {I : Interpretation v} (one : Computes I first naturals relation)
    (other : Computes I second naturals relation) :
    inRelation I first naturals claim witness = inRelation I second naturals claim witness :=
  funext fun stated => funext fun known =>
    propext ((one.iff stated known).trans (other.iff stated known).symm)

/-- **The game of soundness is one, whichever code computes the relation.** -/
theorem Computes.sound_eq (one : Computes model.interpretation first naturals relation)
    (other : Computes model.interpretation second naturals relation) (verify : Resolved)
    (proof : GroundTy) :
    model.sound verify first naturals claim proof witness =
      model.sound verify second naturals claim proof witness := by
  unfold Model.sound
  rw [one.inRelation_eq other]

/-- **The game of completeness is one, whichever code computes the relation.** -/
theorem Computes.complete_eq (one : Computes model.interpretation first naturals relation)
    (other : Computes model.interpretation second naturals relation) (verify prove : Resolved)
    (proof : GroundTy) :
    model.complete verify prove first naturals claim proof witness =
      model.complete verify prove second naturals claim proof witness := by
  unfold Model.complete
  rw [one.inRelation_eq other]

/-! ## The types of a claim and a witness -/

variable {others : Carriers} {other : Relates others claim witness}

mutual

/-- Two readings of the primitive types agree on a ground type where a third agrees with both. -/
theorem AgreeOn.of_both {one two : Carriers} : ∀ {type : GroundTy}, AgreeOn types one type →
    AgreeOn types two type → AgreeOn one two type
  | .bool, _, _ | .nat, _, _ | .bounded _, _, _ | .bytes, _, _ => trivial
  | .primitive _, same, same' => same.symm.trans same'
  | .sequence _ _, same, same' => fun position => (same position).of_both (same' position)
  | .tuple _, same, same' => AgreeOnAll.of_both same same'
  | .variant _, same, same' => AgreeOnAll.of_both same same'
  | .handle _ _ _, same, same' => AgreeOnAll.of_both same same'
termination_by structural type => type

/-- The same of a list of ground types. -/
theorem AgreeOnAll.of_both {one two : Carriers} : ∀ {items : List GroundTy},
    AgreeOnAll types one items → AgreeOnAll types two items → AgreeOnAll one two items
  | [], _, _ => trivial
  | _ :: _, same, same' => ⟨same.1.of_both same'.1, same.2.of_both same'.2⟩
termination_by structural items => items

end

mutual

/-- A reading of the primitive types agrees with itself on every ground type. -/
theorem AgreeOn.refl (types : Carriers) : ∀ type : GroundTy, AgreeOn types types type
  | .bool | .nat | .bounded _ | .bytes => trivial
  | .primitive _ => rfl
  | .sequence _ item => fun position => AgreeOn.refl types (item position)
  | .tuple items => AgreeOnAll.refl types items
  | .variant cases => AgreeOnAll.refl types cases
  | .handle _ _ held => AgreeOnAll.refl types held
termination_by structural type => type

/-- The same of a list of ground types. -/
theorem AgreeOnAll.refl (types : Carriers) : ∀ items : List GroundTy, AgreeOnAll types types items
  | [] => trivial
  | type :: rest => ⟨AgreeOn.refl types type, AgreeOnAll.refl types rest⟩
termination_by structural items => items

end

/-- Two readings agree in both directions. -/
theorem AgreeOn.symm {type : GroundTy} (same : AgreeOn types others type) :
    AgreeOn others types type :=
  same.of_both (.refl types type)

/-- **Code computes one relation**: two that it computes, at whatever types each is written, are of
the same types where the claim and the witness name one, and hold of the same claims and
witnesses. -/
theorem Computes.unique {I : Interpretation v} (one : Computes I first naturals relation)
    (two : Computes I first naturals other) :
    ∃ (stating : AgreeOn types others claim) (knowing : AgreeOn types others witness),
      ∀ stated known, relation stated known ↔
        other (cast stating.el_eq stated) (cast knowing.el_eq known) :=
  ⟨one.1.symm.of_both two.1.symm, one.2.1.symm.of_both two.2.1.symm, fun stated known => by
    rw [← one.2.2, two.iff]
    simp only [cast_cast]⟩

/-- So a statement of soundness for a relation that the code computes is one for every other that it
computes. -/
theorem _root_.Quod.Datum.Instance.Sound.of_computes
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (one : Computes a.model.interpretation first deployed.naturals relation)
    (two : Computes a.model.interpretation first deployed.naturals other)
    (sound : deployed.Sound catalogue types claim witness relation bound) :
    deployed.Sound catalogue others claim witness other bound := by
  obtain ⟨runs, code, computes, bounded⟩ := sound.at_meant meant
  obtain ⟨stated, none⟩ := sound.unrelated
  obtain ⟨stating, knowing, both⟩ := one.unique two
  exact ⟨⟨cast stating.el_eq stated, fun known related => none (cast knowing.el_eq.symm known)
      ((both _ _).mpr (by simpa only [cast_cast, cast_eq] using related))⟩, sound.below,
    v, a, runs, first, two, one.sound_eq computes deployed.verifier .bytes ▸ bounded⟩

/-- **The same of completeness.** -/
theorem _root_.Quod.Datum.Instance.Complete.of_computes
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (one : Computes a.model.interpretation first deployed.naturals relation)
    (two : Computes a.model.interpretation first deployed.naturals other)
    (complete : deployed.Complete catalogue prover types claim witness relation bound) :
    deployed.Complete catalogue prover others claim witness other bound := by
  obtain ⟨runs, proves, code, computes, bounded⟩ := complete.at_meant meant
  obtain ⟨stated, known, related⟩ := complete.related
  obtain ⟨stating, knowing, both⟩ := one.unique two
  exact ⟨⟨cast stating.el_eq stated, cast knowing.el_eq known, (both _ _).mp related⟩,
    complete.below, v, a, runs, proves, first, two,
    one.complete_eq computes deployed.verifier prover .bytes ▸ bounded⟩

/-- **At types that are the model's at every key** code computes a relation where it gives the value
true of a claim and a witness that are related, and of no others. -/
theorem Computes.iff_of_same {I : Interpretation v} (same : types = I.carrier) :
    Computes I first naturals relation ↔ ∀ stated known,
      inRelation I first naturals claim witness (same ▸ stated) (same ▸ known) ↔
        relation stated known := by
  subst same
  exact ⟨Computes.iff, fun both => ⟨.refl _ _, .refl _ _, both⟩⟩

/-- **Code computes a relation exactly where it computes it at types that are the model's at every
key**: where, at some reading of the primitive types that agrees with that of the relation on the
claim and on the witness and is the model's at every key, it gives the value true of a claim and a
witness where the relation holds of the same two, and of no others. -/
theorem Computes.iff_everywhere {I : Interpretation v} :
    Computes I first naturals relation ↔
      ∃ (whole : Carriers) (stating : AgreeOn types whole claim)
        (knowing : AgreeOn types whole witness) (same : whole = I.carrier), ∀ stated known,
        inRelation I first naturals claim witness (same ▸ stated) (same ▸ known) ↔
          relation (cast stating.el_eq.symm stated) (cast knowing.el_eq.symm known) := by
  constructor
  · exact fun computes => ⟨_, computes.1, computes.2.1, rfl, computes.iff⟩
  · rintro ⟨_, stating, knowing, rfl, both⟩
    exact ⟨stating, knowing, fun stated known => by
      simpa only [cast_cast, cast_eq] using both (cast stating.el_eq stated)
        (cast knowing.el_eq known)⟩

/-- Code that computes a relation computes it at every other reading of the primitive types that
agrees on the claim and on the witness. -/
theorem Computes.at_types {I : Interpretation v} (computes : Computes I first naturals relation)
    (stating : AgreeOn types others claim) (knowing : AgreeOn types others witness) :
    Computes I first naturals (types := others) fun stated known =>
      relation (cast stating.el_eq.symm stated) (cast knowing.el_eq.symm known) :=
  ⟨stating.of_both computes.1, knowing.of_both computes.2.1, fun stated known => by
    simpa only [cast_cast] using computes.2.2 (cast stating.el_eq.symm stated)
      (cast knowing.el_eq.symm known)⟩

/-- **What a statement of soundness takes a primitive type for matters where the claim or the
witness names it**: the statement holds at every reading that agrees with its own on these two. -/
theorem _root_.Quod.Datum.Instance.Sound.at_types
    (sound : deployed.Sound catalogue types claim witness relation bound)
    (stating : AgreeOn types others claim) (knowing : AgreeOn types others witness) :
    deployed.Sound catalogue others claim witness
      (fun stated known => relation (cast stating.el_eq.symm stated)
        (cast knowing.el_eq.symm known)) bound :=
  let ⟨_, _, runs, _, computes, _⟩ := sound.bounded
  sound.of_computes runs.meant computes (computes.at_types stating knowing)

/-- **The same of completeness.** -/
theorem _root_.Quod.Datum.Instance.Complete.at_types
    (complete : deployed.Complete catalogue prover types claim witness relation bound)
    (stating : AgreeOn types others claim) (knowing : AgreeOn types others witness) :
    deployed.Complete catalogue prover others claim witness
      (fun stated known => relation (cast stating.el_eq.symm stated)
        (cast knowing.el_eq.symm known)) bound :=
  let ⟨_, _, runs, _, _, computes, _⟩ := complete.bounded
  complete.of_computes runs.meant computes (computes.at_types stating knowing)

/-! ## Trivial programs -/

/-- A search that a player wins always by giving one thing and asking nothing is bounded by nothing
that is below one where nothing is asked. -/
theorem Model.not_boundedBy_of_always {Output : Type}
    {referee : Output → StateT model.world.State ProbComp Bool} (given : Output)
    (always : ∀ ended ∈ support ((referee given).run model.world.initial), ended.1 = true)
    (below : bound (fun _ => 0) < 1) : ¬ (model.search referee).boundedBy bound := by
  intro bounded
  have most := bounded (fun _ => 0) (fun _ => pure given) fun _ _ _ =>
    OracleComp.isQueryBoundP_pure _ _ _
  have won : (model.search referee).advantage (fun _ => pure given) =
      Pr{let won ← (referee given).run' model.world.initial}[won = true] - 0 := rfl
  rw [won, tsub_zero, (OracleComp.prEvent_eq_one_iff _ _).mpr fun said member => ?_] at most
  · exact absurd (most.trans_lt below) (lt_irrefl 1)
  · rw [StateT.run'_eq, support_map] at member
    obtain ⟨ended, here, rfl⟩ := member
    exact always ended here

/-- **A verifier that accepts something of every claim is not sound**, whatever relation and bound
are claimed of it. -/
theorem _root_.Quod.Datum.Instance.not_sound_of_accepts
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (accepted : ∀ stated : El a.model.interpretation.carrier claim, ∃ tag proof,
      ∀ ended ∈ support ((a.model.runs deployed.verifier deployed.naturals
          (encodeAll a.model.interpretation.carrier [.bytes, claim, .bytes]
            (tag, stated, proof, ()))).run a.model.world.initial),
        accepts ended.1 = true) :
    ¬ deployed.Sound catalogue types claim witness relation bound := by
  intro holds
  obtain ⟨-, code, computed, bounded⟩ := holds.at_meant meant
  obtain ⟨stated, none⟩ := holds.unrelated
  obtain ⟨tag, proof, accepted⟩ := accepted (cast computed.1.el_eq stated)
  refine Model.not_boundedBy_of_always (tag, cast computed.1.el_eq stated, proof, ()) ?_
    holds.below bounded
  intro ended member
  simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at member
  obtain ⟨outcome, ran, rfl⟩ := member
  simp only [accepted outcome ran, Bool.true_and, decide_eq_true_eq]
  exact fun ⟨known, held⟩ => none (cast computed.2.1.el_eq.symm known)
    (by simpa only [cast_cast, cast_eq] using (computed.iff _ known).mp held)

/-- **An instance is not complete with a prover whose proofs its verifier refuses**, whatever
relation and bound are claimed of the two. -/
theorem _root_.Quod.Datum.Instance.not_complete_of_refuses
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (refused : ∀ (stated : El a.model.interpretation.carrier claim)
      (known : El a.model.interpretation.carrier witness), ∃ tag,
      ∀ ended ∈ support ((a.model.honest deployed.verifier prover deployed.naturals .bytes
          [encode a.model.interpretation.carrier .bytes tag,
            encode a.model.interpretation.carrier claim stated]
          (encode a.model.interpretation.carrier witness known)).run a.model.world.initial),
        ended.1 = false) :
    ¬ deployed.Complete catalogue prover types claim witness relation bound := by
  intro holds
  obtain ⟨-, -, code, computed, bounded⟩ := holds.at_meant meant
  obtain ⟨stated, known, related⟩ := holds.related
  obtain ⟨tag, refused⟩ := refused (cast computed.1.el_eq stated) (cast computed.2.1.el_eq known)
  refine Model.not_boundedBy_of_always
    (tag, cast computed.1.el_eq stated, cast computed.2.1.el_eq known, ()) ?_ holds.below bounded
  intro ended member
  simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at member
  obtain ⟨outcome, ran, rfl⟩ := member
  simp only [refused outcome ran, Bool.not_false, Bool.and_true, decide_eq_true_eq]
  exact (computed.2.2 stated known).mpr related

end

end Demonstrandum
