module

public import Demonstrandum.Game
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# Comparison of checks over a shared family of random functions

A family of random functions is an oracle specification whose ranges may depend on the index; it
is asked lazily from a cache under the random oracle (`lazily`). A program run at a table of
answers (`atTable`) reads each cell from the table (`atTable_ask`), and a table agrees with a
cache (`Agree`) where it holds every cached value. A lazy run of a value is that value
(`lazily_pure`); it reads a cached cell from the cache (`lazily_hit`) and draws a cell not yet
asked (`lazily_miss`), and drawing such a cell before the run changes no probability
(`presample`). Every range has a value (`answerable`), and every outcome of a lazy run is the
outcome at a table that agrees with the cache (`outcome_table`).

**A comparison at every table is a comparison of probabilities** (`prEvent_le_of_tables`): where
at every table that agrees with the cache an event of the first program implies an event of the
second, the first event is at most as likely as the second, from any cache. So for two checks
run one after the other over one family (`pair_le`), an event of the two whose every case is an
event of the first or of the second is at most as likely as the sum of the chances of the two:
the first check may read cells that the second reads later, and neither event alone pays for
them. The cache at entry may hold cells already. All of it is in the namespace `Tables`.

SKELETON: real.
-/

namespace Demonstrandum.Opening.Tables

open OracleSpec OracleComp

@[expose] public section

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ index, SampleableType (spec.Range index)] {α β : Type}

/-- A program with its cells answered by a table. -/
def atTable (table : (index : ι) → spec.Range index) (program : OracleComp spec α) : α :=
  (simulateQ (⟨table⟩ : QueryImpl spec Id) program).run

omit [DecidableEq ι] [∀ index, SampleableType (spec.Range index)] in
/-- At a table, a query is answered by the table's value at it. -/
theorem atTable_ask (table : (index : ι) → spec.Range index) (asked : ι)
    (next : spec.Range asked → OracleComp spec α) :
    atTable table (liftM (spec.query asked) >>= next) = atTable table (next (table asked)) := by
  unfold atTable
  rw [simulateQ_query_bind]
  rfl

/-- A table agrees with a cache where it holds every cached value. -/
def Agree (table : (index : ι) → spec.Range index) (cache : spec.QueryCache) : Prop :=
  ∀ index value, cache index = some value → table index = value

/-- A program run under the random oracle from a cache: each cell not cached is drawn when it is
first asked. -/
noncomputable def lazily (program : OracleComp spec α) (cache : spec.QueryCache) : ProbComp α :=
  (simulateQ spec.randomOracle program).run' cache

/-- A lazy run of a value is that value. -/
theorem lazily_pure (value : α) (cache : spec.QueryCache) :
    lazily (pure value) cache = pure value := by simp [lazily]

/-- A lazy run reads a cached cell from the cache. -/
theorem lazily_hit (asked : ι) (next : spec.Range asked → OracleComp spec α)
    (cache : spec.QueryCache) {value : spec.Range asked} (held : cache asked = some value) :
    lazily (liftM (spec.query asked) >>= next) cache = lazily (next value) cache := by
  unfold lazily
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
    randomOracle.run_eq, held]
  simp [StateT.run'_eq]

/-- A lazy run draws a cell not yet asked and goes on with it cached. -/
theorem lazily_miss (asked : ι) (next : spec.Range asked → OracleComp spec α)
    (cache : spec.QueryCache) (fresh : cache asked = none) :
    lazily (liftM (spec.query asked) >>= next) cache =
      ($ᵗ (spec.Range asked)) >>= fun value =>
        lazily (next value) (cache.cacheQuery asked value) := by
  unfold lazily
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
    randomOracle.run_eq, fresh]
  simp [StateT.run'_eq, map_bind]

/-- Drawing a cell not yet asked, before the run, changes no probability. -/
theorem presample (program : OracleComp spec α) (event : α → Prop)
    (cache : spec.QueryCache) (point : ι) (fresh : cache point = none) :
    prEvent (event <$> lazily program cache) =
      prEvent (($ᵗ (spec.Range point)) >>= fun value =>
        event <$> lazily program (cache.cacheQuery point value)) := by
  induction program using OracleComp.inductionOn generalizing cache with
  | pure value => simp only [lazily_pure]; rw [OracleComp.prEvent_bind_const]
  | query_bind asked next ih =>
    by_cases same : asked = point
    · subst same
      rw [lazily_miss asked next cache fresh, map_bind]
      refine prEvent_bind_congr_of_support _ _ _ fun value _ => ?_
      rw [lazily_hit asked next _ (QueryCache.cacheQuery_self _ _ _)]
    · cases held : cache asked with
      | some value =>
        rw [lazily_hit asked next cache held, ih value cache fresh]
        refine prEvent_bind_congr_of_support _ _ _ fun drawn _ => ?_
        rw [lazily_hit asked next _ (by rw [QueryCache.cacheQuery_of_ne _ _ same]; exact held)]
      | none =>
        rw [lazily_miss asked next cache held, map_bind]
        refine (prEvent_bind_congr_of_support _ _ _ fun value _ => ih value _
          (by rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm same)]; exact fresh)).trans ?_
        refine (prEvent_bind_bind_swap _ _ _).trans ?_
        refine prEvent_bind_congr_of_support _ _ _ fun drawn _ => ?_
        rw [lazily_miss asked next _
          (by rw [QueryCache.cacheQuery_of_ne _ _ same]; exact held), map_bind]
        refine prEvent_bind_congr_of_support _ _ _ fun value _ => ?_
        rw [QueryCache.cacheQuery_comm cache same]

omit [DecidableEq ι] in
/-- Every range of the family has a value. -/
theorem answerable (index : ι) : Nonempty (spec.Range index) := by
  obtain ⟨value, -⟩ := (support_nonempty (α := spec.Range index) ($ᵗ (spec.Range index)))
  exact ⟨value⟩

/-- Every outcome of a lazy run is the outcome at a table that extends the cache. -/
theorem outcome_table (program : OracleComp spec α) (cache : spec.QueryCache) :
    ∀ outcome ∈ support (lazily program cache), ∃ table, Agree table cache ∧
      atTable table program = outcome := by
  induction program using OracleComp.inductionOn generalizing cache with
  | pure value =>
    intro outcome member
    rw [lazily_pure, mem_support_pure_iff] at member
    subst member
    exact ⟨fun index => (cache index).getD (answerable index).some,
      fun index value found => by simp [found], by simp [atTable]⟩
  | query_bind asked next ih =>
    intro outcome member
    cases held : cache asked with
    | some value =>
      rw [lazily_hit asked next cache held] at member
      obtain ⟨table, agrees, ends⟩ := ih value cache outcome member
      exact ⟨table, agrees, by rw [atTable_ask, agrees _ _ held]; exact ends⟩
    | none =>
      rw [lazily_miss asked next cache held, mem_support_bind_iff] at member
      obtain ⟨value, -, member⟩ := member
      obtain ⟨table, agrees, ends⟩ := ih value _ outcome member
      refine ⟨table, fun index other found => agrees index other ?_, ?_⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ (by rintro rfl; rw [held] at found; cases found)]
        exact found
      · rw [atTable_ask, agrees _ _ (QueryCache.cacheQuery_self _ _ _)]; exact ends

/-- **A comparison at every table is a comparison of probabilities**, from any cache. -/
theorem prEvent_le_of_tables (first : OracleComp spec α) (second : OracleComp spec β)
    (event : α → Prop) (other : β → Prop) (cache : spec.QueryCache)
    (pointwise : ∀ table, Agree table cache →
      event (atTable table first) → other (atTable table second)) :
    prEvent (event <$> lazily first cache) ≤ prEvent (other <$> lazily second cache) := by
  induction first using OracleComp.inductionOn generalizing cache with
  | pure value =>
    by_cases holds : event value
    · have sure : prEvent (other <$> lazily second cache) = 1 := by
        refine prEvent_eq_one_of_forall_mem_support _ _ fun outcome member => ?_
        obtain ⟨table, agrees, rfl⟩ := outcome_table second cache outcome member
        exact pointwise table agrees (by simpa [atTable] using holds)
      rw [sure]
      exact prEvent_le_one _
    · rw [lazily_pure, map_pure]
      simp [holds]
  | query_bind asked next ih =>
    cases held : cache asked with
    | some value =>
      rw [lazily_hit asked next cache held]
      exact ih value cache fun table agrees happened => pointwise table agrees
        (by rw [atTable_ask, agrees _ _ held]; exact happened)
    | none =>
      rw [lazily_miss asked next cache held, map_bind, presample second other cache asked held]
      refine prEvent_bind_mono_of_support _ _ _ fun value _ => ih value _
        fun table agrees happened => ?_
      refine pointwise table (fun index kept found => agrees index kept ?_)
        (by rw [atTable_ask, agrees _ _ (QueryCache.cacheQuery_self _ _ _)]; exact happened)
      rw [QueryCache.cacheQuery_of_ne _ _ (by rintro rfl; rw [held] at found; cases found)]
      exact found

/-- The first check can read cells subsequently read by the second. Neither
marginal pays for those extra reads. The cache at entry may already be populated. -/
theorem pair_le {γ : Type} (x : OracleComp spec α) (y : OracleComp spec β)
    (combine : α → β → γ) (event : γ → Prop) (first : α → Prop) (second : β → Prop)
    (implies : ∀ a b, event (combine a b) → first a ∨ second b)
    (cache : spec.QueryCache) :
    prEvent (event <$> lazily (do let a ← x; let b ← y; pure (combine a b)) cache) ≤
      prEvent (first <$> lazily x cache) + prEvent (second <$> lazily y cache) := by
  let joint : OracleComp spec (α × β) := do
    let a ← x
    let b ← y
    pure (a, b)
  refine le_trans (prEvent_le_of_tables _ joint _ (fun z => first z.1 ∨ second z.2)
    cache ?_) ?_
  · intro table _ held
    simp only [atTable, joint, simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure] at *
    exact implies _ _ held
  refine (prEvent_or_le (lazily joint cache) (fun z => first z.1) (fun z => second z.2)).trans
    (add_le_add (prEvent_le_of_tables _ _ _ _ _ ?_) (prEvent_le_of_tables _ _ _ _ _ ?_))
  all_goals
    intro table _ held
    simp only [atTable, joint, simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure] at *
    exact held

end

end Demonstrandum.Opening.Tables
