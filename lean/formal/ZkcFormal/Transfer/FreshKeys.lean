module

public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshKeys
public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun

@[expose] public section

/-!
A table with a second family of cells beside it, each of which a program asks at most once on
any path, is the table alone with a fresh uniform draw in place of each such cell.

`OracleComp.FreshKeyQueries` is the library's predicate; its theorem
(`run'_simulateQ_parallelStateT_withCaching_eq`) is for two handlers in parallel with a pair of
states. Here the two families are one table, as the bound of a bad event needs them
(`prEvent_randomOracle_le_of_worstCaseCostBound`), and the statement is of the returned value.
-/


namespace ZkcFormal.Transfer
open OracleComp OracleSpec

variable {D P α : Type} {R : D → Type} {RP : P → Type}

/-- Freshness from a set of keys is freshness from a larger one. -/
theorem freshKeyQueries_mono {ι κ : Type} {spec : OracleSpec ι} {key : ι → Option κ}
    {available available' : Set κ} {program : OracleComp spec α} (sub : available ⊆ available')
    (fresh : FreshKeyQueries key available program) :
    FreshKeyQueries key available' program := by
  induction program using OracleComp.inductionOn generalizing available available' with
  | pure x => exact FreshKeyQueries.pure key _ x
  | query_bind q next ih =>
    rw [FreshKeyQueries, isQueryBound_query_bind_iff] at fresh ⊢
    refine ⟨fun c hc => sub (fresh.1 c hc), fun x => ih x ?_ (fresh.2 x)⟩
    cases key q with
    | none => exact sub
    | some c => exact Set.sdiff_subset_sdiff_left sub

/-- The cells of both families are sampled as each family's are. -/
instance sumCells [∀ d, SampleableType (R d)] [∀ p, SampleableType (RP p)] :
    ∀ t : D ⊕ P, SampleableType (Sum.elim R RP t)
  | .inl d => inferInstanceAs (SampleableType (R d))
  | .inr p => inferInstanceAs (SampleableType (RP p))

/-- The selector of the second family's keys. -/
def secondKey : ℕ ⊕ (D ⊕ P) → Option P
  | .inr (.inr p) => some p
  | _ => none

variable (R RP) in
/-- **A program over both families as a program over the first**: a query of a cell of the
second family is a fresh uniform draw of its type. -/
noncomputable def forgetSecond [∀ p, SampleableType (RP p)] :
    QueryImpl (unifSpec + ofFn (Sum.elim R RP)) (OracleComp (unifSpec + ofFn R)) :=
  ⟨fun
    | .inl n => liftM ((unifSpec + ofFn R).query (.inl n))
    | .inr (.inl d) => liftM ((unifSpec + ofFn R).query (.inr d))
    | .inr (.inr p) => liftM ($ᵗ (RP p))⟩

section queries
variable [∀ p, SampleableType (RP p)]

theorem simulateQ_forgetSecond_inl (n : ℕ) :
    simulateQ (forgetSecond R RP) (liftM ((unifSpec + ofFn (Sum.elim R RP)).query (.inl n))) =
      liftM ((unifSpec + ofFn R).query (.inl n)) := by
  erw [simulateQ_query]; simp; rfl

theorem simulateQ_forgetSecond_inr_inl (d : D) :
    simulateQ (forgetSecond R RP)
        (liftM ((unifSpec + ofFn (Sum.elim R RP)).query (.inr (.inl d)))) =
      liftM ((unifSpec + ofFn R).query (.inr d)) := by
  erw [simulateQ_query]; simp; rfl

theorem simulateQ_forgetSecond_inr_inr (p : P) :
    simulateQ (forgetSecond R RP)
        (liftM ((unifSpec + ofFn (Sum.elim R RP)).query (.inr (.inr p)))) =
      liftM ($ᵗ (RP p)) := by
  erw [simulateQ_query]; exact id_map _

end queries

/-- The first family's part of a cache of both. -/
def firstCache (cache : (ofFn (Sum.elim R RP)).QueryCache) : (ofFn R).QueryCache :=
  .ofFn fun d => cache (.inl d)

theorem firstCache_cacheQuery_inl [DecidableEq D] [DecidableEq P]
    (cache : (ofFn (Sum.elim R RP)).QueryCache) (d : D) (u : R d) :
    firstCache (cache.cacheQuery (.inl d) u) = (firstCache cache).cacheQuery d u := by
  ext t
  by_cases h : t = d
  · subst h
    show Function.update cache.toFn (Sum.inl t) (some u) (Sum.inl t) = _ ↔
      Function.update (fun d => cache.toFn (Sum.inl d)) t (some u) t = _
    rw [Function.update_self, Function.update_self]
  · have h' : (Sum.inl t : D ⊕ P) ≠ Sum.inl d := fun e => h (Sum.inl.inj e)
    show Function.update cache.toFn (Sum.inl d) (some u) (Sum.inl t) = _ ↔
      Function.update (fun d => cache.toFn (Sum.inl d)) d (some u) t = _
    rw [Function.update_of_ne h', Function.update_of_ne h]

theorem firstCache_cacheQuery_inr [DecidableEq D] [DecidableEq P]
    (cache : (ofFn (Sum.elim R RP)).QueryCache) (p : P) (u : RP p) :
    firstCache (cache.cacheQuery (.inr p) u) = firstCache cache := by
  ext t
  have h' : (Sum.inl t : D ⊕ P) ≠ Sum.inr p := by simp
  show Function.update cache.toFn (Sum.inr p) (some u) (Sum.inl t) = _ ↔
    cache.toFn (Sum.inl t) = _
  rw [Function.update_of_ne h']

section steps
variable [DecidableEq D] [∀ d, SampleableType (R d)] [∀ p, SampleableType (RP p)]

theorem run_forgetSecond_inl (n : ℕ) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl (forgetSecond R RP (.inl n))).run c =
      (fun u => (u, c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp only [forgetSecond]; erw [simulateQ_query]; simp; rfl

theorem run_forgetSecond_inr_inl (d : D) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl (forgetSecond R RP (.inr (.inl d)))).run c =
      ((ofFn R).randomOracle d).run c := by
  simp [forgetSecond]

theorem run_forgetSecond_inr_inr (p : P) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl (forgetSecond R RP (.inr (.inr p)))).run c =
      (fun u => (u, c)) <$> ($ᵗ (RP p)) := by
  exact OracleSpec.simulateQ_romImpl_liftM_run _ c

end steps

/-- **The second family's cells are fresh draws**, for a program that asks each of them at most
once on any path, from a cache that holds none of those it may ask: the returned value of the
run against the one table is the returned value of the run of the program over the first
family alone, as computations. -/
theorem fst_map_run_forgetSecond [DecidableEq D] [DecidableEq P] [∀ d, SampleableType (R d)]
    [∀ p, SampleableType (RP p)] (program : OracleComp (unifSpec + ofFn (Sum.elim R RP)) α)
    {available : Set P} (fresh : FreshKeyQueries (secondKey (D := D)) available program)
    (cache : (ofFn (Sum.elim R RP)).QueryCache) (empty : ∀ p ∈ available, cache (.inr p) = none) :
    Prod.fst <$> (simulateQ (ofFn (Sum.elim R RP)).romImpl program).run cache =
      Prod.fst <$> (simulateQ (ofFn R).romImpl (simulateQ (forgetSecond R RP) program)).run
        (firstCache cache) := by
  induction program using OracleComp.inductionOn generalizing available cache with
  | pure x => simp
  | query_bind q k ih =>
    rw [FreshKeyQueries, isQueryBound_query_bind_iff] at fresh
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, StateT.run_bind, map_bind, id_map]
    rcases q with n | d | p
    · rw [run_forgetSecond_inl]
      erw [roSim.run_apply_inl]
      simp only [bind_map_left]
      exact bind_congr fun u => ih u (fresh.2 u) cache empty
    · rw [run_forgetSecond_inr_inl]
      change ((ofFn (Sum.elim R RP)).randomOracle (.inl d)).run cache >>= _ = _
      cases hd : cache (.inl d) with
      | some u =>
        have hd' : (firstCache cache) d = some u := hd
        rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
          QueryImpl.withCaching_run_some _ hd, QueryImpl.withCaching_run_some _ hd']
        simp only [pure_bind]
        exact ih u (fresh.2 u) cache empty
      | none =>
        have hd' : (firstCache cache) d = none := hd
        rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
          QueryImpl.withCaching_run_none _ hd, QueryImpl.withCaching_run_none _ hd']
        erw [bind_map_left, bind_map_left]
        refine bind_congr fun u => ?_
        dsimp only
        rw [← firstCache_cacheQuery_inl cache d u]
        refine ih u (fresh.2 u) _ fun p hp => ?_
        have ne : (Sum.inr p : D ⊕ P) ≠ Sum.inl d := by simp
        exact (QueryCache.cacheQuery_of_ne (cache := cache) u ne).trans (empty p hp)
    · rw [run_forgetSecond_inr_inr]
      have hp : cache (.inr p) = none := empty p (fresh.1 p rfl)
      change ((ofFn (Sum.elim R RP)).randomOracle (.inr p)).run cache >>= _ = _
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hp]
      erw [bind_map_left, bind_map_left]
      refine bind_congr fun u => ?_
      dsimp only
      rw [← firstCache_cacheQuery_inr cache p u]
      refine ih u (fresh.2 u) _ fun q hq => ?_
      have ne : (Sum.inr q : D ⊕ P) ≠ Sum.inr p := fun e => hq.2 (Sum.inr.inj e)
      exact (QueryCache.cacheQuery_of_ne (cache := cache) u ne).trans (empty q hq.1)

end ZkcFormal.Transfer
