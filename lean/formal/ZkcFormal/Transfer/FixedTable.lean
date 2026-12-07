module

public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun

@[expose] public section

/-!
Runs against a fixed table, from a cache that agrees with it: a table query gives the table's
cell and logs its key, and the cache agrees with the table after any program.
-/


namespace ZkcFormal.Transfer
open OracleComp OracleSpec

variable {D α : Type} {R : D → Type} [DecidableEq D]

theorem mem_freshKeysOfLog_append {key : D} {first second : QueryLog (ofFn R)} :
    key ∈ freshKeysOfLog (first ++ second) ↔
      key ∈ freshKeysOfLog first ∨ key ∈ freshKeysOfLog second := by
  simp [freshKeysOfLog]

theorem fixedTableLoggedRun_pure (a : α) (g : ∀ d, R d) (cache : (ofFn R).QueryCache) :
    fixedTableLoggedRun (pure a : OracleComp (unifSpec + ofFn R) α) g cache =
      pure ((a, []), cache) := by
  rfl

theorem of_mem_support_fixedTableLoggedRun_pure (a : α) (g : ∀ d, R d)
    (cache : (ofFn R).QueryCache) {z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun (pure a : OracleComp (unifSpec + ofFn R) α) g cache)) :
    z = ((a, []), cache) := by
  rwa [fixedTableLoggedRun_pure, support_pure, Set.mem_singleton_iff] at hz

/-- What a run of two programs in sequence gives: the second from the first's cache, the logs
appended. -/
theorem of_mem_support_fixedTableLoggedRun_bind {β : Type}
    (program : OracleComp (unifSpec + ofFn R) α) (next : α → OracleComp (unifSpec + ofFn R) β)
    (g : ∀ d, R d) (cache : (ofFn R).QueryCache)
    {z : (β × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun (program >>= next) g cache)) :
    ∃ y ∈ support (fixedTableLoggedRun program g cache),
      ∃ w ∈ support (fixedTableLoggedRun (next y.1.1) g y.2),
        z = ((w.1.1, y.1.2 ++ w.1.2), w.2) := by
  rw [fixedTableLoggedRun_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨y, hy, w, hw, rfl⟩

theorem of_mem_support_fixedTableLoggedRun_map {β : Type} (f : α → β)
    (program : OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d) (cache : (ofFn R).QueryCache)
    {z : (β × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun (f <$> program) g cache)) :
    ∃ y ∈ support (fixedTableLoggedRun program g cache), z = ((f y.1.1, y.1.2), y.2) := by
  rw [map_eq_bind_pure_comp] at hz
  obtain ⟨y, hy, w, hw, rfl⟩ := of_mem_support_fixedTableLoggedRun_bind _ _ g cache hz
  rw [of_mem_support_fixedTableLoggedRun_pure _ g _ hw]
  exact ⟨y, hy, by simp⟩

/-- **A table query against a fixed table**, from a cache that agrees with it: the table's
cell, its key in the log, and a cache that agrees. -/
theorem of_mem_support_fixedTableLoggedRun_query (t : D) (g : ∀ d, R d)
    (cache : (ofFn R).QueryCache) (agrees : cache.AgreesWithFn (QueryImpl.ofFn g))
    {z : (R t × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun
      (liftM ((unifSpec + ofFn R).query (.inr t)) : OracleComp (unifSpec + ofFn R) (R t))
      g cache)) :
    z.1.1 = g t ∧ z.1.2 = [⟨t, g t⟩] ∧ z.2.AgreesWithFn (QueryImpl.ofFn g) := by
  rw [fixedTableLoggedRun_hashQuery, support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  cases hc : cache t with
  | some u =>
    rw [QueryImpl.withCaching_run_some _ hc] at hp
    have value : g t = u := agrees hc
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨value.symm, by rw [value], agrees⟩
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc] at hp
    have answer : (QueryImpl.liftTarget ProbComp (QueryImpl.ofFn g)) t = pure (g t) := rfl
    rw [answer, map_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, rfl,
      (QueryCache.agreesWithFn_cacheQuery_iff cache t (g t) _ hc).mpr ⟨agrees, rfl⟩⟩

/-- **The cache agrees with the table after any program** run against it from a cache that
agrees. -/
theorem agrees_of_mem_support_fixedTableLoggedRun
    (program : OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d) :
    ∀ (cache : (ofFn R).QueryCache) (z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache),
      cache.AgreesWithFn (QueryImpl.ofFn g) →
      z ∈ support (fixedTableLoggedRun program g cache) →
      z.2.AgreesWithFn (QueryImpl.ofFn g) := by
  induction program using OracleComp.inductionOn with
  | pure a =>
    intro cache z agrees hz
    rw [fixedTableLoggedRun_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact agrees
  | query_bind q next ih =>
    intro cache z agrees hz
    rw [fixedTableLoggedRun_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨rest, hrest, rfl⟩ := hz
    refine ih p.1.1 p.2 rest ?_ hrest
    rcases q with n | t
    · rw [fixedTableLoggedRun_uniformQuery, support_map] at hp
      obtain ⟨u, _, rfl⟩ := hp
      exact agrees
    · exact (of_mem_support_fixedTableLoggedRun_query t g cache agrees hp).2.2

end ZkcFormal.Transfer
