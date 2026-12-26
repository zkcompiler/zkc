module

public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Hash.Logged

/-!
# What a step of a hash keeps

The bound of the game of a commitment over a hash is a potential argument over the state of the
hash (`Hashed.State`): the invariant `Hashed.Kept` holds at the start, and a step keeps it
unless a digest drawn afresh is one of few. This module proves the steps, for any queries and
any digests that a query takes.

The digests that a draw must miss are the targets of the state (`Hashed.targets`): every answer
of the log, the digests that every query of the log takes, and every root noted, so at most the
weight for an entry of the log and one for a root (`Hashed.targets_length_le`). A query answered
from the cache, a query drawn afresh away from the targets and a note of commitments keep the
invariant (`Hashed.Kept.cached`, `Hashed.Kept.fresh`, `Hashed.Kept.note`). So the hash that logs
its queries (`Hashed.logged`), and the world of the player (`Hashed.world`), which also draws
and declares, make steps of the potential `Hashed.potential`: a step breaks the invariant with
at most the increase of the potential (`Hashed.logged_potentialStep`,
`Hashed.world_potentialStep`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

namespace Hashed

/-! ## The invariant of the hash's state and its steps -/

section Kept

variable {Query Digest Label : Type}

/-- What the state of the hash keeps while no draw of the hash has given a digest of the log, a
digest taken by a query of the log, or a root noted. Under it, an opening verified against a
noted root at the end agrees with the payload extracted at the root's log: each query that the
extraction follows answers a digest taken by a query of that log, so it was asked before the
root was noted. -/
structure Kept (children : Query → List Digest) (state : State Query Digest Label) : Prop where
  /-- Every answer of the cache is in the log. -/
  logged : ∀ asked reply, state.1 asked = some reply → ⟨asked, reply⟩ ∈ state.2.1
  /-- Two entries of the log with one answer have the same query. -/
  apart : Apart state.2.1
  /-- The log of a root noted is part of the log. -/
  within : ∀ noted ∈ state.2.2, ∀ entry ∈ noted.2, entry ∈ state.2.1
  /-- An entry of the log that answers a root noted is in the root's own log. -/
  rooted : ∀ noted ∈ state.2.2, Rooted noted.1.2 state.2.1 noted.2
  /-- An entry of the log that answers a digest taken by a query in the log of a root noted is
  in that log too. -/
  closed : ∀ noted ∈ state.2.2, Closed children state.2.1 noted.2

/-- Nothing asked and nothing noted is kept. -/
theorem kept_empty (children : Query → List Digest) :
    Kept children ((∅ : (Query →ₒ Digest).QueryCache), ([] : QueryLog (Query →ₒ Digest)),
      ([] : Seen (Query →ₒ Digest) Label fun _ => Digest)) where
  logged := by simp
  apart := by simp [Apart]
  within := by simp
  rooted := by simp
  closed := by simp

/-- The digests that a draw must miss: every answer of the log, the digests taken by every
query of the log, and every root noted. -/
def targets (children : Query → List Digest) (log : QueryLog (Query →ₒ Digest))
    (seen : Seen (Query →ₒ Digest) Label fun _ => Digest) : List Digest :=
  (log.flatMap fun entry => (entry.2 : Digest) :: children entry.1) ++
    seen.map fun noted => noted.1.2

/-- The targets are at most the weight for an entry of the log and one for a root noted. -/
theorem targets_length_le {children : Query → List Digest} {weight : Nat}
    (bounded : ∀ asked, (children asked).length + 1 ≤ weight) (log : QueryLog (Query →ₒ Digest))
    (seen : Seen (Query →ₒ Digest) Label fun _ => Digest) :
    (targets children log seen).length ≤ weight * log.length + seen.length := by
  unfold targets
  rw [List.length_append, List.length_map]
  apply Nat.add_le_add_right
  induction log with
  | nil => simp
  | cons entry rest step =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := bounded entry.1
    omega

variable {children : Query → List Digest} {cache : (Query →ₒ Digest).QueryCache}
  {log : QueryLog (Query →ₒ Digest)} {seen : Seen (Query →ₒ Digest) Label fun _ => Digest}

/-- A query answered from the cache, logged again, keeps what the state keeps. -/
theorem Kept.cached (kept : Kept children (cache, log, seen)) {asked : Query} {reply : Digest}
    (found : cache asked = some reply) : Kept children (cache, log ++ [⟨asked, reply⟩], seen) := by
  have older : ∀ entry ∈ log ++ [⟨asked, reply⟩], entry ∈ log := by
    intro entry member
    rcases List.mem_append.mp member with member | member
    · exact member
    · rw [List.mem_singleton.mp member]
      exact kept.logged asked reply found
  exact ⟨fun query answer held => List.mem_append_left _ (kept.logged query answer held),
    fun first inFirst second inSecond =>
      kept.apart first (older _ inFirst) second (older _ inSecond),
    fun noted isNoted entry member =>
      List.mem_append_left _ (kept.within noted isNoted entry member),
    fun noted isNoted entry member => kept.rooted noted isNoted entry (older _ member),
    fun noted isNoted node inNode entry member =>
      kept.closed noted isNoted node inNode entry (older _ member)⟩

/-- A query drawn afresh, cached and logged, keeps what the state keeps where its digest is
none of the targets: it is no answer of the log, so answers stay apart; it is no root noted, so
it is in no root's log; and no query of the log takes it, so no root's log is opened. -/
theorem Kept.fresh [DecidableEq Query] (kept : Kept children (cache, log, seen)) (asked : Query)
    {reply : Digest} (missed : reply ∉ targets children log seen) :
    Kept children (cache.cacheQuery asked reply, log ++ [⟨asked, reply⟩], seen) := by
  have away : ∀ entry ∈ log, (entry.2 : Digest) ≠ reply := by
    rintro entry member same
    exact missed (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨entry, member, List.mem_cons.mpr (Or.inl same.symm)⟩))
  refine ⟨fun query answer held => ?_, fun first inFirst second inSecond same => ?_,
    fun noted isNoted entry member =>
      List.mem_append_left _ (kept.within noted isNoted entry member),
    fun noted isNoted entry member same => ?_,
    fun noted isNoted node inNode entry member child => ?_⟩
  · by_cases here : query = asked
    · subst query
      rw [QueryCache.cacheQuery_self] at held
      cases held
      exact List.mem_append_right _ List.mem_cons_self
    · rw [QueryCache.cacheQuery_of_ne _ _ here] at held
      exact List.mem_append_left _ (kept.logged _ _ held)
  · simp only [List.mem_append, List.mem_singleton] at inFirst inSecond
    rcases inFirst with inFirst | rfl <;> rcases inSecond with inSecond | rfl
    · exact kept.apart first inFirst second inSecond same
    · exact (away first inFirst same).elim
    · exact (away second inSecond same.symm).elim
    · rfl
  · simp only [List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact kept.rooted noted isNoted entry member same
    · exact (missed (List.mem_append_right _
        (List.mem_map.mpr ⟨noted, isNoted, same.symm⟩))).elim
  · simp only [List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact kept.closed noted isNoted node inNode entry member child
    · exact (missed (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨node, kept.within noted isNoted node inNode, List.mem_cons_of_mem _ child⟩))).elim

/-- A note of commitments at the log keeps what the state keeps: a root noted now has the
whole log as its own. -/
theorem Kept.note [DecidableEq Label] [DecidableEq Digest] (kept : Kept children (cache, log, seen))
    (handles : Handles Label fun _ => Digest) :
    Kept children (cache, log, seen.note log handles) := by
  refine ⟨kept.logged, kept.apart, fun noted isNoted entry member => ?_,
    fun noted isNoted entry member same => ?_,
    fun noted isNoted node inNode entry member child => ?_⟩
  · rcases Seen.mem_note log seen handles isNoted with old | ⟨_, atLog⟩
    · exact kept.within noted old entry member
    · rwa [atLog] at member
  · rcases Seen.mem_note log seen handles isNoted with old | ⟨_, atLog⟩
    · exact kept.rooted noted old entry member same
    · rwa [atLog]
  · rcases Seen.mem_note log seen handles isNoted with old | ⟨_, atLog⟩
    · exact kept.closed noted old node inNode entry member child
    · rwa [atLog]

end Kept

/-! ## The steps of the potential -/

section Steps

variable {Query Digest Label : Type} [DecidableEq Query] [DecidableEq Digest]
  [SampleableType Digest]

/-- The potential of a state of the hash: what its draws so far may have cost, at most the
size of its log times the weight times the log and the roots noted, over the size of the
range. -/
noncomputable def potential [Fintype Digest] (weight : Nat) (state : State Query Digest Label) :
    ENNReal :=
  ((state.2.1.length * (weight * state.2.1.length + state.2.2.length) : Nat) : ENNReal) /
    Fintype.card Digest

/-- **A query of the logged hash is a step of the potential.** A query answered from the cache
keeps what the state keeps. A query drawn afresh breaks it only at a digest of the targets,
with at most the weight times the log and the roots noted over the size of the range, which the
potential of the longer log pays. -/
theorem logged_potentialStep [Fintype Digest] {children : Query → List Digest} {weight : Nat}
    (bounded : ∀ asked, (children asked).length + 1 ≤ weight) :
    IsPotentialStep (logged Query Digest Label) (fun state => ¬ Kept children state)
      (potential weight) where
  mono := by
    rintro asked ⟨cache, log, seen⟩ after member
    simp only [logged, CommitmentPackage.logged, StateT.run_mk, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    simp only [potential, List.length_append, List.length_singleton]
    gcongr <;> omega
  step := by
    rintro asked ⟨cache, log, seen⟩ unbroken
    have kept : Kept children (cache, log, seen) := not_not.mp unbroken
    rcases found : cache asked with _ | reply
    · refine Or.inr ⟨_, fun reply => (cache.cacheQuery asked reply, log ++ [⟨asked, reply⟩], seen),
        ((weight * log.length + seen.length : Nat) : ENNReal) / Fintype.card Digest,
        CommitmentPackage.logged_randomOracle_of_none found log seen, ?_, fun reply => ?_⟩
      · refine (prEvent_mono _ _ (fun reply => reply ∈ targets children log seen)
          fun reply broken => ?_).trans ?_
        · by_contra missed
          exact broken (kept.fresh asked missed)
        · refine (SampleableType.prEvent_uniformSample_mem_le _).trans ?_
          simpa only [Nat.card_eq_fintype_card] using
            ENNReal.div_le_div_right (Nat.cast_le.mpr (targets_length_le bounded log seen) :
              ((targets children log seen).length : ENNReal) ≤ _) (Fintype.card Digest : ENNReal)
      · simp only [potential, List.length_append, List.length_singleton]
        rw [ENNReal.div_add_div_same, ← Nat.cast_add]
        refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
        nlinarith
    · exact Or.inl ⟨reply, (cache, log ++ [⟨asked, reply⟩], seen),
        CommitmentPackage.logged_randomOracle_of_some found log seen,
        not_not.mpr (kept.cached found)⟩

variable [DecidableEq Label]

/-- The world of the player of the game of a commitment: its own draws, the logged hash, and
declarations, which note a commitment at the log. -/
abbrev world (Query Digest Label : Type) [DecidableEq Query] [DecidableEq Digest]
    [SampleableType Digest] [DecidableEq Label] :=
  CommitmentPackage.extractionWorld (Label := Label) (Com := fun _ => Digest)
    (Query →ₒ Digest).randomOracle

/-- **A step of the player's world is a step of the potential.** A draw of the player leaves
the state as it was, a query of the hash is the logged hash's step, and a declaration is a note
of one commitment. -/
theorem world_potentialStep [Fintype Digest] {children : Query → List Digest} {weight : Nat}
    (bounded : ∀ asked, (children asked).length + 1 ≤ weight) :
    IsPotentialStep (world Query Digest Label) (fun state => ¬ Kept children state)
      (potential weight) where
  mono := by
    intro asked state after member
    obtain ⟨longer, more⟩ := CommitmentPackage.extractionWorld_lengths
      (Query →ₒ Digest).randomOracle asked state after member
    unfold potential
    gcongr
  step := by
    rintro (asked | asked | entry) state unbroken
    · obtain ⟨sample, run⟩ := CommitmentPackage.extractionWorld_draw
        (Query →ₒ Digest).randomOracle asked state
      exact Or.inr ⟨sample, fun _ => state, 0, run, by simp [unbroken], fun _ => by simp⟩
    · exact (logged_potentialStep (Label := Label) bounded).step asked state unbroken
    · exact Or.inl ⟨(), _, CommitmentPackage.extractionWorld_declare
        (Query →ₒ Digest).randomOracle entry state,
        not_not.mpr (Kept.note (not_not.mp unbroken) [entry])⟩

end Steps

end Hashed

end

end Demonstrandum
