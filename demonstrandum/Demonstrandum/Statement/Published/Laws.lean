module

public import Demonstrandum.Statement.Published

/-!
# What a published statement says of an instance in hand

- A statement at a digest holds of every instance with that digest, or two different sequences of
  bytes, one hashed for each of two instances, have one SHA-256 (`Sound.holds_or_collides`,
  `Complete.holds_or_collides`). So whoever holds an instance and finds its digest in a theorem has
  the theorem of that instance, as far as no collision is known.
- What is said of an instance is said at the one assembly that the catalogue gives its deployment
  (`Instance.Sound.at_meant`, `Instance.Complete.at_meant`). Nothing is said of an instance that is
  not well formed (`Instance.not_sound_of_refused`, `Instance.not_complete_of_refused`).
- The pins of an instance are of the units of that assembly (`Instance.pinned`): the digest
  of declarations in each is that of what the unit at its place declares there. So whoever knows
  what a pin is the digest of knows what that unit declares, or two sequences of bytes collide
  (`UnitData.eq_or_collide`).
- Which code computes the relation does not matter (`Computes.sound_eq`, `Computes.complete_eq`),
  and code computes one relation (`Computes.unique`).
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

/-! ## The pins -/

/-- What the units of an assembly of units placed declare. -/
theorem PlacedUnit.declarations_specs {carrier : Carriers} : (placed : List PlacedUnit) →
    (held : ∀ type ∈ PlacedUnit.supplied placed, type.carrier = carrier type.key) →
    (PlacedUnit.specs carrier placed held).map UnitSpec.declarations =
      placed.map (·.declarations)
  | [], _ => rfl
  | unit :: rest, _ => by
    rw [PlacedUnit.specs, List.map_cons, List.map_cons, unit.specified,
      PlacedUnit.declarations_specs rest]

/-- The units of what a deployment means declare what its uses place. -/
theorem Catalogue.placed_of_assembly {choices : DeploymentChoices} {capacity : Nat}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∃ placed, choices.all.mapM (catalogue.place capacity) = some placed ∧
      a.library.declarations = placed.map (·.declarations) := by
  unfold Catalogue.assembly at means
  split at means
  · cases means
  · rename_i placed here
    refine ⟨placed, here, ?_⟩
    split at means
    · cases means
    · rename_i made
      split at means <;> cases means
      unfold PlacedUnit.assembly? at made
      split at made
      · cases made
      · split at made <;> cases made
        exact PlacedUnit.declarations_specs placed _

/-- What closing finds of a use is what the catalogue places there. -/
theorem Catalogue.found_place {use : UnitUse} {capacity : Nat} {part : UnitPart}
    {found : UnitRecord × UnitData} {placed : PlacedUnit}
    (finds : use.find catalogue.records capacity part = some found)
    (places : catalogue.place capacity use = some placed) : found.2 = placed.declarations := by
  obtain ⟨entry, here, means⟩ := Option.bind_eq_some_iff.mp places
  have record : UnitRecord.find? catalogue.records use.unit = some entry.record := by
    rw [UnitRecord.find?, Catalogue.records, List.find?_map]
    exact congrArg (Option.map _) here
  rw [UnitUse.find, record, Option.bind_some] at finds
  split at finds
  · obtain ⟨data, declares, rfl⟩ := Option.map_eq_some_iff.mp finds
    exact Option.some.inj (declares.symm.trans (entry.declared use capacity placed means))
  · cases finds

/-- What closing finds of the uses is what the catalogue places at them, in their order. -/
theorem Catalogue.found_placed {capacity : Nat} : (parts : List (UnitPart × UnitUse)) →
    {found : List (UnitRecord × UnitData)} → {placed : List PlacedUnit} →
    parts.mapM (fun (part, use) => use.find catalogue.records capacity part) = some found →
    (parts.map (·.2)).mapM (catalogue.place capacity) = some placed →
    found.map (·.2) = placed.map (·.declarations)
  | [], _, _, finds, places => by
    cases finds
    cases places
    rfl
  | (part, use) :: rest, _, _, finds, places => by
    simp only [List.map_cons, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at finds places
    obtain ⟨first, finds, others, later, same⟩ := finds
    obtain ⟨unit, places, units, after, equal⟩ := places
    cases same
    cases equal
    rw [List.map_cons, List.map_cons, Catalogue.found_place finds places,
      Catalogue.found_placed rest later after]

/-- **The pins of an instance are of the units of its model.** The digest of declarations in the pin
of each use is that of what the unit at the same place declares in the model. -/
theorem _root_.Quod.Datum.Instance.pinned (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) :
    deployed.deployment.pins.map (·.declarations) = a.library.declarations.map (·.digest) := by
  obtain ⟨placed, places, declared⟩ := Catalogue.placed_of_assembly meant
  simp only [Quod.Datum.Instance.wellFormed, ClosedDeployment.closed, Bool.and_eq_true,
    beq_iff_eq] at formed
  obtain ⟨found, finds, same⟩ := DeploymentChoices.found_of_close formed.1.1.2
  have equal := Catalogue.found_placed _ finds places
  rw [same, declared, ← equal]
  simp only [List.map_map]
  rfl

/-! ## The code of the relation -/

variable {naturals : List Nat} {first second : Resolved} {model : Model v}

/-- Two pieces of code that compute one relation hold of the same claims and witnesses. -/
theorem Computes.inRelation_eq {I : Interpretation v} (one : Computes I first naturals relation)
    (other : Computes I second naturals relation) :
    inRelation I first naturals claim witness = inRelation I second naturals claim witness := by
  obtain ⟨rfl, one⟩ := one
  obtain ⟨_, other⟩ := other
  exact funext fun stated => funext fun known =>
    propext ((one stated known).trans (other stated known).symm)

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

/-- Code computes one relation at the types of a claim and of a witness. -/
theorem Computes.unique {I : Interpretation v} {code : Resolved} {naturals : List Nat}
    {claim witness : GroundTy} {types others : Carriers} {relation : Relates types claim witness}
    {other : Relates others claim witness} (one : Computes I code naturals relation)
    (two : Computes I code naturals other) :
    (⟨types, relation⟩ : (types : Carriers) × Relates types claim witness) = ⟨others, other⟩ := by
  obtain ⟨rfl, one⟩ := one
  obtain ⟨rfl, two⟩ := two
  exact congrArg _ (funext fun stated => funext fun known =>
    propext ((one stated known).symm.trans (two stated known)))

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
  obtain ⟨-, code, ⟨rfl, computed⟩, bounded⟩ := holds.at_meant meant
  obtain ⟨stated, none⟩ := holds.unrelated
  obtain ⟨tag, proof, accepted⟩ := accepted stated
  refine Model.not_boundedBy_of_always (tag, stated, proof, ()) ?_ holds.below bounded
  intro ended member
  simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at member
  obtain ⟨outcome, ran, rfl⟩ := member
  simp only [accepted outcome ran, Bool.true_and, decide_eq_true_eq]
  exact fun ⟨known, held⟩ => none known ((computed stated known).mp held)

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
  obtain ⟨-, -, code, ⟨rfl, computed⟩, bounded⟩ := holds.at_meant meant
  obtain ⟨stated, known, related⟩ := holds.related
  obtain ⟨tag, refused⟩ := refused stated known
  refine Model.not_boundedBy_of_always (tag, stated, known, ()) ?_ holds.below bounded
  intro ended member
  simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at member
  obtain ⟨outcome, ran, rfl⟩ := member
  simp only [refused outcome ran, Bool.not_false, Bool.and_true, decide_eq_true_eq]
  exact (computed stated known).mpr related

end

end Demonstrandum
