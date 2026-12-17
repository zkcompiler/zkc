module

public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Line.Route
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# What a step of the tree's hash keeps

The bound of the tree provider's game is a potential argument over the state of the hash
(`TreeState`): the invariant `TreeKept` holds at the start, and a step keeps it unless a digest
drawn afresh is one of few. This module proves the steps.

The digests that a draw must miss are the targets of the state (`treeTargets`): every answer of
the log, the two children of every node of the log, and every root noted, so at most three for
an entry of the log and one for a root (`treeTargets_length_le`). A query answered from the
cache, a query drawn afresh away from the targets and a note of commitments keep the invariant
(`TreeKept.cached`, `TreeKept.fresh`, `TreeKept.note`). So the hash that logs its queries
(`treeLogged`), and the world of the player (`treeWorld`), which also draws and declares, make
steps of the potential `treePotential`: a step breaks the invariant with at most the increase
of the potential (`treeLogged_potentialStep`, `treeWorld_potentialStep`).

The player also reads the cells of a table beside the hash. A table beside a world keeps the
world's steps (`tableWorld_potentialStep`), and a count of the world's state grows only at the
world's counted queries (`treeWorld_cost_le`), so the log and the roots noted are within the
player's budget (`treeWorld_log_le`, `treeWorld_seen_le`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Leaf Digest Label : Type}

/-! ## The digests that a draw must miss -/

/-- The digests that a query of the hash of the trees takes: none for a leaf, and the two
children for a node. -/
def treeChildren (asked : Leaf ⊕ Digest × Digest) : List Digest :=
  match asked with
  | .inl _ => []
  | .inr (left, right) => [left, right]

/-- The digests that a draw of the hash must miss for the state to keep what it keeps: every
answer of the log, the children of every node of the log, and every root noted. -/
def treeTargets (log : QueryLog (TreeHash Leaf Digest))
    (seen : Seen (TreeHash Leaf Digest) Label fun _ => Digest) : List Digest :=
  (log.flatMap fun entry => (entry.2 : Digest) :: treeChildren entry.1) ++
    seen.map fun noted => noted.1.2

/-- The targets are at most three for an entry of the log and one for a root noted. -/
theorem treeTargets_length_le (log : QueryLog (TreeHash Leaf Digest))
    (seen : Seen (TreeHash Leaf Digest) Label fun _ => Digest) :
    (treeTargets log seen).length ≤ 3 * log.length + seen.length := by
  unfold treeTargets
  rw [List.length_append, List.length_map]
  apply Nat.add_le_add_right
  induction log with
  | nil => simp
  | cons entry rest step =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have two : (treeChildren entry.1).length ≤ 2 := by cases entry.1 <;> simp [treeChildren]
    omega

/-! ## The steps that keep the invariant -/

section Kept

variable {cache : (TreeHash Leaf Digest).QueryCache} {log : QueryLog (TreeHash Leaf Digest)}
  {seen : Seen (TreeHash Leaf Digest) Label fun _ => Digest}

/-- A query answered from the cache, logged again, keeps what the state keeps. -/
theorem TreeKept.cached (kept : TreeKept (cache, log, seen)) {asked : Leaf ⊕ Digest × Digest}
    {reply : Digest} (found : cache asked = some reply) :
    TreeKept (cache, log ++ [⟨asked, reply⟩], seen) := by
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
    fun noted isNoted node inNode left right split entry member =>
      kept.closed noted isNoted node inNode left right split entry (older _ member)⟩

/-- A query drawn afresh, cached and logged, keeps what the state keeps where its digest is
none of the targets: it is no answer of the log, so answers stay apart; it is no root noted, so
it is in no root's log; and it is no child of a node of the log, so no root's log is opened. -/
theorem TreeKept.fresh [DecidableEq Leaf] [DecidableEq Digest] (kept : TreeKept (cache, log, seen))
    (asked : Leaf ⊕ Digest × Digest) {reply : Digest} (missed : reply ∉ treeTargets log seen) :
    TreeKept (cache.cacheQuery asked reply, log ++ [⟨asked, reply⟩], seen) := by
  have away : ∀ entry ∈ log, entry.2 ≠ reply := by
    rintro entry member same
    exact missed (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨entry, member, List.mem_cons.mpr (Or.inl same.symm)⟩))
  refine ⟨fun query answer held => ?_, fun first inFirst second inSecond same => ?_,
    fun noted isNoted entry member =>
      List.mem_append_left _ (kept.within noted isNoted entry member),
    fun noted isNoted entry member same => ?_,
    fun noted isNoted node inNode left right split entry member same => ?_⟩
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
    · exact kept.closed noted isNoted node inNode left right split entry member same
    · apply False.elim
      apply missed
      refine List.mem_append_left _
        (List.mem_flatMap.mpr ⟨node, kept.within noted isNoted node inNode, ?_⟩)
      apply List.mem_cons_of_mem
      rw [split]
      simpa [treeChildren] using (show reply = left ∨ reply = right from same)

/-- A note of commitments at the log keeps what the state keeps: a root noted now has the
whole log as its own. -/
theorem TreeKept.note [DecidableEq Label] [DecidableEq Digest]
    (kept : TreeKept (cache, log, seen)) (handles : Handles Label fun _ => Digest) :
    TreeKept (cache, log, seen.note log handles) := by
  refine ⟨kept.logged, kept.apart, fun noted isNoted entry member => ?_,
    fun noted isNoted entry member same => ?_,
    fun noted isNoted node inNode left right split entry member same => ?_⟩
  · rcases Seen.mem_note log seen handles isNoted with old | ⟨_, atLog⟩
    · exact kept.within noted old entry member
    · rwa [atLog] at member
  · rcases Seen.mem_note log seen handles isNoted with old | ⟨_, atLog⟩
    · exact kept.rooted noted old entry member same
    · rwa [atLog]
  · rcases Seen.mem_note log seen handles isNoted with old | ⟨_, atLog⟩
    · exact kept.closed noted old node inNode left right split entry member same
    · rwa [atLog]

end Kept

/-! ## The steps of the potential -/

section Steps

variable [DecidableEq Leaf] [DecidableEq Digest] [SampleableType Digest]

/-- The hash of the trees drawn as it is asked, logging its queries, over the state of the tree
provider's game. -/
abbrev treeLogged (Leaf Digest Label : Type) [DecidableEq Leaf] [DecidableEq Digest]
    [SampleableType Digest] :
    QueryImpl (TreeHash Leaf Digest) (StateT (TreeState Leaf Digest Label) ProbComp) :=
  CommitmentPackage.logged (TreeHash Leaf Digest).randomOracle

/-- **A query of the logged hash is a step of the potential.** A query answered from the cache
keeps what the state keeps. A query drawn afresh breaks it only at a digest of the targets,
with at most three times the log and the roots noted over the size of the range, which the
potential of the longer log pays. -/
theorem treeLogged_potentialStep [Fintype Digest] :
    IsPotentialStep (treeLogged Leaf Digest Label) (fun state => ¬ TreeKept state)
      treePotential where
  mono := by
    rintro asked ⟨cache, log, seen⟩ after member
    simp only [treeLogged, CommitmentPackage.logged, StateT.run_mk, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at member
    obtain ⟨_, _, rfl⟩ := member
    simp only [treePotential, List.length_append, List.length_singleton]
    gcongr <;> omega
  step := by
    rintro asked ⟨cache, log, seen⟩ unbroken
    have kept : TreeKept (cache, log, seen) := not_not.mp unbroken
    rcases found : cache asked with _ | reply
    · refine Or.inr ⟨_, fun reply => (cache.cacheQuery asked reply, log ++ [⟨asked, reply⟩], seen),
        ((3 * log.length + seen.length : Nat) : ENNReal) / Fintype.card Digest,
        CommitmentPackage.logged_randomOracle_of_none found log seen, ?_, fun reply => ?_⟩
      · refine (prEvent_mono _ _ (fun reply => reply ∈ treeTargets log seen)
          fun reply broken => ?_).trans ?_
        · by_contra missed
          exact broken (kept.fresh asked missed)
        · refine (SampleableType.prEvent_uniformSample_mem_le _).trans ?_
          simpa only [Nat.card_eq_fintype_card] using
            ENNReal.div_le_div_right (Nat.cast_le.mpr (treeTargets_length_le log seen) :
              ((treeTargets log seen).length : ENNReal) ≤ _) (Fintype.card Digest : ENNReal)
      · simp only [treePotential, List.length_append, List.length_singleton]
        rw [ENNReal.div_add_div_same, ← Nat.cast_add]
        refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
        nlinarith
    · exact Or.inl ⟨reply, (cache, log ++ [⟨asked, reply⟩], seen),
        CommitmentPackage.logged_randomOracle_of_some found log seen,
        not_not.mpr (kept.cached found)⟩

variable [DecidableEq Label]

/-- The world of the player of the tree provider's game: its own draws, the logged hash, and
declarations, which note a commitment at the log. -/
abbrev treeWorld (Leaf Digest Label : Type) [DecidableEq Leaf] [DecidableEq Digest]
    [SampleableType Digest] [DecidableEq Label] :=
  CommitmentPackage.extractionWorld (Label := Label) (Com := fun _ => Digest)
    (TreeHash Leaf Digest).randomOracle

/-- **A step of the player's world is a step of the potential.** A draw of the player leaves
the state as it was, a query of the hash is the logged hash's step, and a declaration is a note
of one commitment. -/
theorem treeWorld_potentialStep [Fintype Digest] :
    IsPotentialStep (treeWorld Leaf Digest Label) (fun state => ¬ TreeKept state)
      treePotential where
  mono := by
    intro asked state after member
    obtain ⟨longer, more⟩ := CommitmentPackage.extractionWorld_lengths
      (TreeHash Leaf Digest).randomOracle asked state after member
    unfold treePotential
    gcongr
  step := by
    rintro (asked | asked | entry) state unbroken
    · obtain ⟨sample, run⟩ := CommitmentPackage.extractionWorld_draw
        (TreeHash Leaf Digest).randomOracle asked state
      exact Or.inr ⟨sample, fun _ => state, 0, run, by simp [unbroken], fun _ => by simp⟩
    · exact (treeLogged_potentialStep (Label := Label)).step asked state unbroken
    · exact Or.inl ⟨(), _, CommitmentPackage.extractionWorld_declare
        (TreeHash Leaf Digest).randomOracle entry state,
        not_not.mpr (TreeKept.note (not_not.mp unbroken) [entry])⟩

end Steps

/-! ## A table beside the world -/

section Table

variable {ι σ K Seed : Type} {spec : OracleSpec.{0, 0} ι} [DecidableEq K] [SampleableType Seed]

/-- **A table beside a world keeps the world's steps of a potential.** A query of the world is
the world's step with the table as it was, and a cell of the table leaves the world's state as
it was, so it breaks nothing and costs nothing. -/
theorem tableWorld_potentialStep {world : QueryImpl spec (StateT σ ProbComp)} {bad : σ → Prop}
    {cost : σ → ENNReal} (steps : IsPotentialStep world bad cost) :
    IsPotentialStep (tableWorld (K := K) (Seed := Seed) world (fun _ state => state))
      (fun state => bad state.1) (fun state => cost state.1) where
  mono := by
    rintro (asked | key) ⟨state, table⟩ after member
    · rw [tableWorld_run_inl, support_map] at member
      obtain ⟨reply, inWorld, rfl⟩ := member
      exact steps.mono _ _ reply inWorld
    · rw [tableWorld_run_inr, support_map] at member
      obtain ⟨drawn, _, rfl⟩ := member
      exact le_rfl
  step := by
    rintro (asked | key) ⟨state, table⟩ unbroken
    · rw [tableWorld_run_inl]
      rcases steps.step asked state unbroken with
        ⟨reply, after, run, still⟩ | ⟨sample, update, charge, run, rare, paid⟩
      · exact Or.inl ⟨reply, (after, table), by rw [run, map_pure], still⟩
      · exact Or.inr ⟨sample, fun reply => (update reply, table), charge,
          by rw [run, Functor.map_map]; rfl, rare, paid⟩
    · rw [tableWorld_run_inr]
      rcases found : table key with _ | seed
      · rw [QueryImpl.withCaching_run_none _ found, Functor.map_map]
        exact Or.inr ⟨_, fun seed => (state, table.cacheQuery key seed), 0, rfl,
          by simp [show ¬ bad state from unbroken], fun _ => by simp⟩
      · rw [QueryImpl.withCaching_run_some _ found, map_pure]
        exact Or.inl ⟨seed, (state, table), rfl, unbroken⟩

end Table

section Budget

variable {K Seed : Type} [DecidableEq Leaf] [DecidableEq Digest] [SampleableType Digest]
  [DecidableEq Label] [DecidableEq K] [SampleableType Seed]

/-- The oracles of the player of the tree provider's game beside a table: its own draws, the
hash, declarations, and the cells of the table. -/
abbrev TreeAsks (Leaf Digest Label K Seed : Type) :=
  (unifSpec + (TreeHash Leaf Digest + CommitmentPackage.Declares Label fun _ => Digest)) +
    Table K Seed

/-- The world of the player of the tree provider's game beside a table of cells, which the
state of the hash takes no note of. -/
abbrev treeTableWorld (Leaf Digest Label K Seed : Type) [DecidableEq Leaf] [DecidableEq Digest]
    [SampleableType Digest] [DecidableEq Label] [DecidableEq K] [SampleableType Seed] :=
  tableWorld (K := K) (Seed := Seed) (treeWorld Leaf Digest Label) (fun _ state => state)

/-- **A count of the state of the hash grows only at counted queries.** Where each step of the
player's world adds at most one to a count of the state, and nothing at a query that is not
counted, a player within a bound of counted queries adds at most the bound, whatever cells of
the table it reads between. -/
theorem treeWorld_cost_le {α : Type} (cost : TreeState Leaf Digest Label → Nat)
    {counted : (TreeAsks Leaf Digest Label K Seed).Domain → Prop} [DecidablePred counted]
    (grows : ∀ asked state after, after ∈ support ((treeWorld Leaf Digest Label asked).run state) →
      cost after.2 ≤ cost state + 1 ∧ (¬ counted (.inl asked) → cost after.2 ≤ cost state))
    {player : OracleComp (TreeAsks Leaf Digest Label K Seed) α} {count : Nat}
    (bounded : player.IsQueryBoundP counted count)
    (start : TreeState Leaf Digest Label × (Table K Seed).QueryCache) :
    ∀ after ∈ support ((simulateQ (treeTableWorld Leaf Digest Label K Seed) player).run start),
      cost after.2.1 ≤ cost start.1 + count := by
  refine bounded.cost_le_of_mem_support_run_simulateQ (fun state => cost state.1) ?_ ?_ start
  · rintro (asked | key) _ ⟨state, table⟩ after member
    · rw [treeTableWorld, tableWorld_run_inl, support_map] at member
      obtain ⟨reply, inWorld, rfl⟩ := member
      exact (grows _ _ reply inWorld).1
    · rw [treeTableWorld, tableWorld_run_inr, support_map] at member
      obtain ⟨drawn, _, rfl⟩ := member
      exact Nat.le_succ _
  · rintro (asked | key) uncounted ⟨state, table⟩ after member
    · rw [treeTableWorld, tableWorld_run_inl, support_map] at member
      obtain ⟨reply, inWorld, rfl⟩ := member
      exact (grows _ _ reply inWorld).2 uncounted
    · rw [treeTableWorld, tableWorld_run_inr, support_map] at member
      obtain ⟨drawn, _, rfl⟩ := member
      exact le_rfl

/-- A player that asks the hash at most `count` times, in a class that counts every query of
the hash, adds at most `count` entries to the log. -/
theorem treeWorld_log_le {α : Type}
    {counted : (TreeAsks Leaf Digest Label K Seed).Domain → Prop} [DecidablePred counted]
    (hashes : ∀ asked, counted (.inl (.inr (.inl asked))))
    {player : OracleComp (TreeAsks Leaf Digest Label K Seed) α} {count : Nat}
    (bounded : player.IsQueryBoundP counted count)
    (start : TreeState Leaf Digest Label × (Table K Seed).QueryCache) :
    ∀ after ∈ support ((simulateQ (treeTableWorld Leaf Digest Label K Seed) player).run start),
      after.2.1.2.1.length ≤ start.1.2.1.length + count := by
  refine treeWorld_cost_le (fun state => state.2.1.length) ?_ bounded start
  intro asked state after member
  have grows := (CommitmentPackage.extractionWorld_grows (TreeHash Leaf Digest).randomOracle
    asked state after member).1
  rcases asked with _ | asked | _
  · simp at grows
    exact ⟨grows.trans (Nat.le_succ _), fun _ => grows⟩
  · exact ⟨grows, fun uncounted => (uncounted (hashes asked)).elim⟩
  · simp at grows
    exact ⟨grows.trans (Nat.le_succ _), fun _ => grows⟩

/-- A player that declares at most `count` commitments, in a class that counts every
declaration, adds at most `count` roots to those noted. -/
theorem treeWorld_seen_le {α : Type}
    {counted : (TreeAsks Leaf Digest Label K Seed).Domain → Prop} [DecidablePred counted]
    (declares : ∀ entry, counted (.inl (.inr (.inr entry))))
    {player : OracleComp (TreeAsks Leaf Digest Label K Seed) α} {count : Nat}
    (bounded : player.IsQueryBoundP counted count)
    (start : TreeState Leaf Digest Label × (Table K Seed).QueryCache) :
    ∀ after ∈ support ((simulateQ (treeTableWorld Leaf Digest Label K Seed) player).run start),
      after.2.1.2.2.length ≤ start.1.2.2.length + count := by
  refine treeWorld_cost_le (fun state => state.2.2.length) ?_ bounded start
  intro asked state after member
  have grows := (CommitmentPackage.extractionWorld_grows (TreeHash Leaf Digest).randomOracle
    asked state after member).2
  rcases asked with _ | _ | entry
  · simp at grows
    exact ⟨grows.trans (Nat.le_succ _), fun _ => grows⟩
  · simp at grows
    exact ⟨grows.trans (Nat.le_succ _), fun _ => grows⟩
  · exact ⟨grows, fun uncounted => (uncounted (declares entry)).elim⟩

end Budget

end

end Demonstrandum
