module

public import Demonstrandum.Theory.Commitment.Notes
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# The world of a game of commitments, step by step

In the world of a game of commitments (`CommitmentPackage.extractionWorld`) a draw is passed on, the
hash is asked and logged, and a declaration takes note of a commitment. A step adds at most one
entry to the log, for a query of the hash, and at most one commitment to those noted, for a
declaration, so a player within a budget leaves no more of either than the budget says
(`CommitmentPackage.length_log_le`, `CommitmentPackage.length_seen_le`). The hash drawn as it is
asked answers an input asked before from its cache, and a new one by a uniform draw, and either is
logged.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Label : Type} {Com : Label → Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]

/-- A draw in a game of commitments is a sample that leaves the state as it was. -/
theorem CommitmentPackage.extractionWorld_draw (world : QueryImpl hash (StateT τ ProbComp)) (asked
    : ℕ)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∃ sample : ProbComp (Fin (asked + 1)),
      ((CommitmentPackage.extractionWorld world) (.inl asked)).run state =
        (fun drawn => (drawn, state)) <$> sample :=
  ⟨liftM (unifSpec.query asked), by simp [CommitmentPackage.extractionWorld]⟩

/-- A query of the hash in a game of commitments is the logged world's. -/
theorem CommitmentPackage.extractionWorld_hash (world : QueryImpl hash (StateT τ ProbComp)) (asked
    : ι)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ((CommitmentPackage.extractionWorld world) (.inr (.inl asked))).run state =
      (CommitmentPackage.logged world asked).run state := rfl

/-- A declaration in a game of commitments takes note of the commitment at what has been
asked, and draws nothing. -/
theorem CommitmentPackage.extractionWorld_declare (world : QueryImpl hash (StateT τ ProbComp))
    (entry : (label : Label) × Com label) (state : CommitmentPackage.Trace τ hash Label Com) :
    ((CommitmentPackage.extractionWorld world) (.inr (.inr entry))).run state =
      pure ((), (state.1, state.2.1, state.2.2.note state.2.1 [entry])) := rfl

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] in
/-- The logged hash drawn as it is asked, at an input already drawn: the answer of the cache,
logged again. -/
theorem CommitmentPackage.logged_randomOracle_of_some [DecidableEq ι] [∀ t,
    SampleableType (hash.Range t)]
    {asked : ι} {cache : hash.QueryCache} {reply : hash.Range asked}
    (cached : cache asked = some reply) (log : QueryLog hash) (seen : Seen hash Label Com) :
    ((CommitmentPackage.logged hash.randomOracle) asked).run (cache, log, seen) =
      pure (reply, (cache, log ++ [⟨asked, reply⟩], seen)) := by
  simp only [CommitmentPackage.logged, StateT.run_mk]
  rw [QueryImpl.withCaching_run_some _ cached, pure_bind]

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] in
/-- The logged hash drawn as it is asked, at a new input: a uniform answer, cached and
logged. -/
theorem CommitmentPackage.logged_randomOracle_of_none [DecidableEq ι] [∀ t,
    SampleableType (hash.Range t)]
    {asked : ι} {cache : hash.QueryCache} (fresh : cache asked = none) (log : QueryLog hash)
    (seen : Seen hash Label Com) :
    ((CommitmentPackage.logged hash.randomOracle) asked).run (cache, log, seen) =
      (fun reply => (reply, (cache.cacheQuery asked reply, log ++ [⟨asked, reply⟩], seen))) <$>
        ($ᵗ hash.Range asked) := by
  simp only [CommitmentPackage.logged, StateT.run_mk]
  rw [QueryImpl.withCaching_run_none _ fresh, bind_map_left, uniformSampleImpl_apply]
  simp only [bind_pure_comp]

/-- No step of a game of commitments shortens what has been asked or what has been noted. -/
theorem CommitmentPackage.extractionWorld_lengths (world : QueryImpl hash (StateT τ ProbComp))
    (asked : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support (((CommitmentPackage.extractionWorld world) asked).run state),
      state.2.1.length ≤ after.2.2.1.length ∧ state.2.2.length ≤ after.2.2.2.length := by
  rcases asked with asked | asked | entry
  · obtain ⟨sample, run⟩ := CommitmentPackage.extractionWorld_draw world asked state
    intro after member
    rw [run, support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact ⟨le_rfl, le_rfl⟩
  · intro after member
    rw [CommitmentPackage.extractionWorld_hash] at member
    simp only [CommitmentPackage.logged, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    simp
  · intro after member
    rw [CommitmentPackage.extractionWorld_declare, support_pure, Set.mem_singleton_iff] at member
    subst member
    exact ⟨le_rfl, Seen.length_le_note _ _ _⟩

/-- What one step of a game of commitments adds to what has been asked and to what has been
noted: an entry of the log for a query of the hash, and a commitment noted for a declaration,
and nothing else. -/
theorem CommitmentPackage.extractionWorld_grows (world : QueryImpl hash (StateT τ ProbComp))
    (asked : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support (((CommitmentPackage.extractionWorld world) asked).run state),
      after.2.2.1.length ≤ state.2.1.length + (match asked with | .inr (.inl _) => 1 | _ => 0) ∧
      after.2.2.2.length ≤ state.2.2.length + (match asked with | .inr (.inr _) => 1 | _ => 0) := by
  rcases asked with asked | asked | entry
  · obtain ⟨sample, run⟩ := CommitmentPackage.extractionWorld_draw world asked state
    intro after member
    rw [run, support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    simp
  · intro after member
    rw [CommitmentPackage.extractionWorld_hash] at member
    simp only [CommitmentPackage.logged, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    simp
  · intro after member
    rw [CommitmentPackage.extractionWorld_declare, support_pure, Set.mem_singleton_iff] at member
    subst member
    simpa using Seen.length_note_le state.2.1 state.2.2 [entry]

/-- In a game of commitments, a player that asks the hash at most `count` times, in a class
that counts every query of the hash, adds at most `count` entries to the log. -/
theorem CommitmentPackage.length_log_le (world : QueryImpl hash (StateT τ ProbComp)) {α : Type}
    {counted : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain → Bool}
    (hashes : ∀ asked, counted (.inr (.inl asked)) = true)
    {player : OracleComp (unifSpec + (hash + CommitmentPackage.Declares Label Com)) α} {count : ℕ}
    (bounded : player.IsQueryBoundP (fun index => counted index = true) count)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support ((simulateQ (CommitmentPackage.extractionWorld world) player).run state),
      after.2.2.1.length ≤ state.2.1.length + count :=
  bounded.cost_le_of_mem_support_run_simulateQ (fun state => state.2.1.length)
    (fun asked _ state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).1
      rcases asked with _ | _ | _ <;> simp at grows <;> omega)
    (fun asked uncounted state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).1
      rcases asked with _ | asked | _
      · simpa using grows
      · exact absurd (hashes asked) uncounted
      · simpa using grows)
    state

/-- In a game of commitments, a player that declares at most `count` commitments, in a class
that counts every declaration, adds at most `count` commitments to those noted. -/
theorem CommitmentPackage.length_seen_le (world : QueryImpl hash (StateT τ ProbComp)) {α : Type}
    {counted : (unifSpec + (hash + CommitmentPackage.Declares Label Com)).Domain → Bool}
    (declares : ∀ entry, counted (.inr (.inr entry)) = true)
    {player : OracleComp (unifSpec + (hash + CommitmentPackage.Declares Label Com)) α} {count : ℕ}
    (bounded : player.IsQueryBoundP (fun index => counted index = true) count)
    (state : CommitmentPackage.Trace τ hash Label Com) :
    ∀ after ∈ support ((simulateQ (CommitmentPackage.extractionWorld world) player).run state),
      after.2.2.2.length ≤ state.2.2.length + count :=
  bounded.cost_le_of_mem_support_run_simulateQ (fun state => state.2.2.length)
    (fun asked _ state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).2
      rcases asked with _ | _ | _ <;> simp at grows <;> omega)
    (fun asked uncounted state after member => by
      have grows := (CommitmentPackage.extractionWorld_grows world asked state after member).2
      rcases asked with _ | _ | entry
      · simpa using grows
      · simpa using grows
      · exact absurd (declares entry) uncounted)
    state

end

end Demonstrandum
