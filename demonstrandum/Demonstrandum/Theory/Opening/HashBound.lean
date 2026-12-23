module

public import Demonstrandum.Theory.Opening.HashRules

/-!
# The hash potential and the bound of the provider's game over a hash

The provider's game of the rules of a hash (`Hash.rules`, in `Opening.HashRules`) is bounded by a
potential argument over the state of the hash (`Hashed.State`, in `Provider.Hashed`), with the
invariant `Hashed.Kept` and the potential `Hashed.potential` (in `Provider.HashedKept`).
`Hash.ceiling` is the potential of a state with at most a given number of further queries logged
and of further roots noted; it is never below the potential of the state (`Hash.potential_le`).

**The referee** (`Hash.referee_le`). Where the hash is sound (`Hash.Sound`, in `Opening.HashRules`)
and the state keeps the invariant, the referee at a submission wins with probability at most a
finite limit less the potential of the state, for any limit at or above the ceiling. A
submission with more items than the count or more cost than the work does not win. Otherwise the
roots of the submission are noted at the log, and the check under the random oracle is the check
under the logged hash (`Hashed.logged`) from the state with those roots noted. The check charges
both its failed and its successful queries: the log grows by at most the cost
(`Hash.check_logged`, in `Opening.HashRules`), and a run that ends in a state that keeps the
invariant has no broken claim (`Hash.unbroken`, in `Opening.HashRules`). So a win breaks the
invariant within the ceiling, and each query of the logged hash is a step of the potential
(`Hashed.logged_potentialStep`).

**The game** (`Hash.bounded`). The game is bounded by `Hash.loss` (in `Opening.HashRules`): a player
within a budget logs at most its budget of queries of the hash and notes at most its budget of
declarations, so the ceiling at the end of its run is at most the loss at the budget. Each step
of the player's world (`Hashed.world`) is a step of the potential
(`Hashed.world_potentialStep`), the empty state keeps the invariant, and the referee's bound
pays for the rest. `Hash.certificate` is the certificate of the game (`Certificate`, in
`Opening.Games`) with no problems: the route of the bound (`Route.ofBounded`, in
`Theory.Route`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable {Query Digest : Type}

namespace Hash

variable (H : Hash Query Digest Payload Position Reply Evidence)

open Hashed

variable [DecidableEq Query] [DecidableEq Digest] [Fintype Digest]
  [SampleableType Digest] [DecidableEq Label]

/-- The potential (`Hashed.potential`) of a state after at most `work` more queries logged and
at most `count` more roots noted. -/
noncomputable def ceiling {Query Digest Label : Type} [Fintype Digest]
    (weight count work : Nat) (state : State Query Digest Label) : ENNReal :=
  let asked := state.2.1.length + work
  let noted := state.2.2.length + count
  ((asked * (weight * asked + noted) : Nat) : ENNReal) / Fintype.card Digest

omit [DecidableEq Query] [DecidableEq Digest] [SampleableType Digest] [DecidableEq Label] in
/-- The potential of a state is at most its ceiling. -/
theorem potential_le (weight count work : Nat) (state : State Query Digest Label) :
    potential weight state ≤ ceiling weight count work state := by
  unfold potential ceiling
  dsimp only
  gcongr <;> omega

/-- A check spends at most the remaining potential, charging both its
failed and its successful queries. -/
theorem referee_le (sound : H.Sound) (count work : Nat) (state : State Query Digest Label)
    (kept : Kept H.children state) (items : List (HashAssertion Digest Position Reply Evidence))
    (limit : ENNReal) (finite : limit ≠ ⊤) (room : ceiling H.weight count work state ≤ limit) :
    Pr{let won ← H.rules.referee H.tariff count work
        (Query →ₒ Digest).randomOracle state items}[won = true] ≤
      limit - potential H.weight state := by
  classical
  unfold Rules.referee
  by_cases fits : items.length ≤ count ∧ cost H.tariff items ≤ work
  · rw [ite_eq_left fits]
    let noted : State Query Digest Label :=
      (state.1, state.2.1, state.2.2.note state.2.1 (roots items))
    let check := H.rules.check items
    have forget : (simulateQ (Query →ₒ Digest).randomOracle check).run' state.1 =
        (simulateQ (logged Query Digest Label) check).run' noted := by
      simp only [StateT.run'_eq]
      rw [← CommitmentPackage.logged_run_forget (Query →ₒ Digest).randomOracle check noted,
        Functor.map_map]
      rfl
    rw [forget, StateT.run'_eq, prEvent_map, prEvent_map]
    have steps := logged_potentialStep (Label := Label) sound.children_le
    have rare := prEvent_and_le_of_potential _ _ _ steps.mono steps.step check limit finite noted
      (not_not.mpr (Kept.note kept (roots items)))
    refine le_trans ?_ (rare.trans (tsub_le_tsub_left ?_ limit))
    · refine prEvent_mono_of_support _ _ _ ?_
      rintro ⟨result, after⟩ ran won
      have grows := (H.check_logged sound items (before := noted) (after := after)
        (result := result) ran).1
      have broke : H.rules.Broken noted.2.2 (result.accepted items) := of_decide_eq_true won
      constructor
      · intro good
        exact H.unbroken sound items (before := noted) (after := after) (result := result) ran
          (fun _ h => Hashed.Checking.seen_logOf_note_mem _ _ _ h) good broke
      · have loggedBound : after.2.1.length ≤ state.2.1.length + work :=
          grows.bound.trans (Nat.add_le_add_left fits.2 _)
        have seenBound : after.2.2.length ≤ state.2.2.length + count := by
          rw [grows.seen]
          exact (Seen.length_note_le state.2.1 state.2.2 (roots items)).trans
            (Nat.add_le_add_left (by simpa [roots] using fits.1) _)
        refine le_trans ?_ room
        change potential H.weight after ≤ _
        unfold potential ceiling
        dsimp only
        gcongr
    · have more : state.2.2.length ≤ noted.2.2.length := Seen.length_le_note _ _ _
      unfold potential
      gcongr
  · rw [ite_eq_right fits]
    exact prEvent_pure_false_le _

/-- **The provider's game of a sound hash is bounded by `loss`**, at the classes that count
every query of the hash by one key. -/
theorem bounded (sound : H.Sound) (key : Key) (count work : Nat) :
    (H.rules.game H.tariff count work (Query →ₒ Digest).randomOracle ∅
      (Hashed.classes Query key)).bounded (loss Digest key H.weight count work) := by
  intro budget player held
  let limit := loss Digest key H.weight count work budget
  by_cases infinite : limit = ⊤
  · change _ ≤ limit
    rw [infinite]
    exact le_top
  have hashes := held () _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have declares := held () _ List.mem_cons_self
  let start : State Query Digest Label := (∅, [], [])
  let verdict := fun played : List (HashAssertion Digest Position Reply Evidence) ×
      State Query Digest Label =>
    H.rules.referee H.tariff count work (Query →ₒ Digest).randomOracle played.2 played.1
  have room : ∀ played ∈ support ((simulateQ (world Query Digest Label) (player ())).run start),
      ceiling H.weight count work played.2 ≤ limit := by
    intro played member
    have asked := CommitmentPackage.length_log_le (Query →ₒ Digest).randomOracle
      (fun _ => rfl) hashes start played member
    have noted := CommitmentPackage.length_seen_le (Query →ₒ Digest).randomOracle
      (fun _ => rfl) declares start played member
    simp only [start, List.length_nil, zero_add] at asked noted
    unfold limit ceiling loss
    dsimp only
    gcongr
  have steps := world_potentialStep (Label := Label) sound.children_le
  have bound := prEvent_bind_and_le_of_potential steps
    (fun played => (fun won => (won, played.2)) <$> verdict played)
    (fun outcome => outcome.1 = true)
    (fun outcome => ceiling H.weight count work outcome.2) limit infinite
    (fun played outcome member => ?_) (fun played unbroken => ?_) (player ()) start
    (not_not.mpr (kept_empty H.children))
  · change Pr{let won ← (simulateQ (world Query Digest Label) (player ())).run start >>=
      verdict}[won = true] ≤ limit
    refine le_trans ?_ (bound.trans tsub_le_self)
    rw [← map_bind]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun played member => ?_
    rw [prEvent_map]
    exact (prEvent_congr _ _ _ fun won => (and_iff_left (room played member)).symm).le
  · rw [support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact potential_le _ _ _ _
  · rw [prEvent_map]
    by_cases fits : ceiling H.weight count work played.2 ≤ limit
    · refine (prEvent_mono _ _ (fun won => won = true) (fun won both => both.1)).trans ?_
      exact H.referee_le sound count work played.2 (not_not.mp unbroken) played.1
        limit infinite fits
    · refine le_trans (prEvent_mono _ _ (fun _ => False) fun won both => fits both.2) ?_
      simp

/-- The certificate of the provider's game of a sound hash: no problems, and the route of its
bound (`Hash.bounded`). -/
noncomputable def certificate (sound : H.Sound) (key : Key) (count work : Nat) :
    Certificate (H.rules.game H.tariff count work (Query →ₒ Digest).randomOracle ∅
      (Hashed.classes Query key)) :=
  ⟨[], Route.ofBounded (H.bounded sound key count work)⟩

end Hash

end

end Demonstrandum.Opening
