module

public import Demonstrandum.Statement.Games

/-!
The replay of a signature in the game of forgery. A player that asks the signing oracle at a
message and gives that message, with whatever proof the oracle gave, wins nothing, whatever the
model, the keys, the verifier and the prover: the oracle notes every message that it is asked,
and the referee counts no noted message.
-/

namespace DemonstrandumTests

open Demonstrandum Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (model : Model v) (keyed : KeysAt) (verify prove : Resolved)
  (naturals : List Nat) (statement proof : GroundTy)

/-- The player that asks the signing oracle at a tag and a message, and gives the message at
another tag with the proof that the oracle gave, or a fallback where it gave none. -/
noncomputable def replay (tag other : ByteArray) (message : El model.interpretation.carrier statement)
    (fallback : El model.interpretation.carrier proof) :
    (model.forgery keyed verify prove naturals statement proof).Player := fun _ =>
  (fun given : Option (El model.interpretation.carrier proof) =>
      ((other, message, given.getD fallback, ()) :
        ElAll model.interpretation.carrier [.bytes, statement, proof])) <$>
    (liftM ((model.signingOracles statement proof).query (.inr (tag, message, ()))) :
      OracleComp (model.signingOracles statement proof) _)

/-- The setup notes no statement. -/
theorem setup_notes_nothing (state : model.world.State)
    (signing : Signing model.interpretation.carrier keyed.output keyed.secret) :
    ∀ made ∈ support ((model.signingSetup keyed naturals).run (state, signing)),
      made.2.2.asked = signing.asked := by
  intro made mem
  dsimp only [Model.signingSetup, StateT.run, StateT.mk] at mem
  rw [mem_support_bind_iff] at mem
  obtain ⟨_, -, mem⟩ := mem
  rw [support_pure, Set.mem_singleton_iff] at mem
  subst mem
  rfl

/-- After the replay asks, the message is noted where the setup gave the keys, the keys are
the same, and the message is the one given. -/
theorem replay_notes (tag other : ByteArray) (message : El model.interpretation.carrier statement)
    (fallback : El model.interpretation.carrier proof)
    (input : Option (El model.interpretation.carrier keyed.output))
    (held : model.world.State × Signing model.interpretation.carrier keyed.output keyed.secret) :
    ∀ played ∈ support ((simulateQ
        (model.signingWorld prove naturals keyed.output keyed.secret statement proof)
        (replay model keyed verify prove naturals statement proof tag other message fallback
          input)).run held),
      played.1.2.1 = message ∧ played.2.2.keys = held.2.keys ∧
        (held.2.keys = none ∨ encode model.interpretation.carrier statement message ∈
          played.2.2.asked) := by
  intro played mem
  unfold replay at mem
  erw [simulateQ_map, StateT.run_map, simulateQ_spec_query, support_map] at mem
  obtain ⟨answered, asked, rfl⟩ := mem
  obtain ⟨state, ⟨keyed, noted⟩⟩ := held
  dsimp only [Model.signingWorld, StateT.run, StateT.mk] at asked
  cases keyed with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at asked
    subst asked
    exact ⟨rfl, rfl, .inl rfl⟩
  | some pair =>
    obtain ⟨output, secret⟩ := pair
    dsimp only at asked
    rw [mem_support_bind_iff] at asked
    obtain ⟨_, -, asked⟩ := asked
    rw [support_pure, Set.mem_singleton_iff] at asked
    subst asked
    exact ⟨rfl, rfl, .inr (List.mem_append_right _ (List.mem_singleton_self _))⟩

/-- **The replay wins nothing.** -/
theorem replay_loses (tag other : ByteArray) (message : El model.interpretation.carrier statement)
    (fallback : El model.interpretation.carrier proof) :
    (model.forgery keyed verify prove naturals statement proof).advantage
      (replay model keyed verify prove naturals statement proof tag other message fallback) =
      0 := by
  simp only [Model.forgery, Game.search, play, tsub_zero]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won mem winning => ?_
  erw [StateT.run'_eq, StateT.run_bind, map_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨⟨⟨⟩, given⟩, held⟩, set, mem⟩ := mem
  have fresh := setup_notes_nothing model keyed naturals _ _ _ set
  erw [StateT.run_bind, map_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨given', after⟩, played, mem⟩ := mem
  obtain ⟨said, kept, noted⟩ := replay_notes model keyed verify prove naturals statement proof tag
    other message fallback _ _ _ played
  dsimp only [StateT.run, StateT.mk] at mem
  dsimp only at said kept noted fresh
  subst said
  obtain ⟨state, ⟨keyed, asked⟩⟩ := after
  dsimp only at mem kept noted
  cases keyed with
  | none =>
    rw [support_map, support_pure, Set.image_singleton, Set.mem_singleton_iff] at mem
    exact Bool.false_ne_true (mem.symm.trans winning)
  | some pair =>
    obtain ⟨output, secret⟩ := pair
    have noted : encode model.interpretation.carrier statement given'.2.1 ∈ asked :=
      noted.resolve_left (kept ▸ Option.some_ne_none _)
    dsimp only at mem
    rw [support_map, Set.mem_image] at mem
    obtain ⟨ended, ran, rfl⟩ := mem
    rw [mem_support_bind_iff] at ran
    obtain ⟨_, -, ran⟩ := ran
    rw [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    simp [noted] at winning

end

end DemonstrandumTests
