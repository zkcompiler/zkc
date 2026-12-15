module

public import Demonstrandum.Theory.StateRestoration
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Cells drawn ahead

A table of seeds draws each cell when it is first asked. A cell that is drawn and taken note of
by no one can as well be drawn before a run as after it: the steps of the run draw their own
answers, which do not depend on it, and a step that asks the same cell reads the seed
whichever drew it first. Two computations over one state commute (`Commutes`) where they may
run in either order and give the same values and the same state in distribution, and a
computation commutes with a run where it commutes with each step of the run
(`Commutes.of_steps`). A run under one handler, its state projected, has the distribution of
its run under another where each step of the first keeps an invariant and, from a state that
holds it, has the distribution of the second's step (`map_run_simulateQ_evalDistEq_of_inv`).

A cell of a table is answered from the table where it is held (`randomOracle_run_held`) and
drawn afresh where it is not (`randomOracle_run_fresh`), and the draw keeps every other cell
(`randomOracle_run_other`, `randomOracle_run_member`). The cells of a table drawn with no note (`silentCells`) commute with each step of a world with
a table, whatever note the world takes of a cell that it is asked: a step of the other oracles
draws apart from the table, and two cells of the table are drawn apart or are one cell
(`silentCell_commutes_tableWorld`). So a computation over the cells drawn with no note commutes
with a whole run in that world (`silentCells_commutes_run`), and with another such computation
(`silentCells_commutes_silentCells`).

A world that, before each cell that it is asked, draws with no note the cells that a computation
asks (`aheadWorld`) gives what the world with the table gives, with the state of its other
oracles, read afterwards by any computation over the cells (`aheadWorld_read`): each
computation drawn ahead moves past the rest of the run and past the reading, and is then not
read. A cell drawn ahead with a note is not one drawn after: a world whose answers read the
note tells the two apart.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

section Commuting

variable {S : Type}

/-- Two computations over one state commute where they may run in either order: they give the
same values and leave the same state, in distribution. -/
def Commutes {α β : Type} (first : StateT S ProbComp α) (second : StateT S ProbComp β) : Prop :=
  ∀ state, (do let a ← first; let b ← second; pure (a, b)).run state =ᵈ
    (do let b ← second; let a ← first; pure (a, b)).run state

/-- Commuting is symmetric. -/
theorem Commutes.symm {α β : Type} {first : StateT S ProbComp α} {second : StateT S ProbComp β}
    (commutes : Commutes first second) : Commutes second first := by
  intro state
  have swapped := (commutes state).map fun result => (result.1.swap, result.2)
  simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure, Prod.swap_prod_mk] at swapped ⊢
  exact swapped.symm

/-- **A computation that commutes with each step of a run commutes with the run.** -/
theorem Commutes.of_steps {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (first : StateT S ProbComp α) (impl : QueryImpl spec (StateT S ProbComp))
    (steps : ∀ asked, Commutes first (impl asked)) {β : Type}
    (computation : OracleComp spec β) :
    Commutes first (simulateQ impl computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
    intro state
    simp only [StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
    exact EvalDistEq.rfl
  | query_bind asked continuation commutes =>
    intro state
    have step := steps asked state
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_pure,
      bind_assoc] at step ⊢
    have regrouped := step.symm.bind_left fun (pair : (α × (spec.Range asked)) × S) =>
      (simulateQ impl (continuation pair.1.2)).run pair.2 >>= fun result =>
        (pure ((pair.1.1, result.1), result.2) : ProbComp _)
    simp only [bind_assoc, pure_bind] at regrouped
    refine regrouped.symm.trans (EvalDistEq.bind_right _ fun found => ?_)
    have later := commutes found.1 found.2
    simp only [StateT.run_bind, StateT.run_pure] at later
    exact later

/-- **A projection of states in distribution, along an invariant.** Where every query of one
handler keeps an invariant of its states and, from a state that holds it, has its state
projected the distribution of the query of another handler from the projected state, every
computation run under the first from such a state, with its state projected, has the
distribution of its run under the second from the projected state. -/
theorem map_run_simulateQ_evalDistEq_of_inv {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {S S' α : Type} (impl : QueryImpl spec (StateT S ProbComp))
    (impl' : QueryImpl spec (StateT S' ProbComp)) (holds : S → Prop) (project : S → S')
    (keeps : ∀ asked state, holds state →
      ∀ result ∈ support ((impl asked).run state), holds result.2)
    (step : ∀ asked state, holds state →
      (Prod.map id project <$> (impl asked).run state) =ᵈ (impl' asked).run (project state))
    (computation : OracleComp spec α) (state : S) (held : holds state) :
    (Prod.map id project <$> (simulateQ impl computation).run state) =ᵈ
      (simulateQ impl' computation).run (project state) := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind asked continuation same =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    refine (OracleComp.EvalDistEq.bind_congr_of_support _ fun result member =>
      same result.1 result.2 (keeps asked state held result member)).trans ?_
    rw [show ((impl asked).run state >>= fun result =>
          (simulateQ impl' (continuation result.1)).run (project result.2)) =
        ((Prod.map id project <$> (impl asked).run state) >>= fun result =>
          (simulateQ impl' (continuation result.1)).run result.2) by
      rw [bind_map_left]; rfl]
    exact (step asked state held).bind_left _

end Commuting

section Silent

variable {K Seed : Type} [DecidableEq K] [SampleableType Seed]

/-- The cells of a table drawn beside a state that they leave as it is: a cell is drawn as the
random oracle draws it, when it is first asked, and no note is taken of it. -/
def silentCells (σ : Type) :
    QueryImpl (Table K Seed) (StateT (σ × (Table K Seed).QueryCache) ProbComp) :=
  ⟨fun key => StateT.mk fun state => do
    let drawn ← ((Table K Seed).randomOracle key).run state.2
    pure (drawn.1, (state.1, drawn.2))⟩

/-- A cell that a table holds is answered from it, and the table is kept. -/
theorem randomOracle_run_held {key : K} {table : (Table K Seed).QueryCache} {seed : Seed}
    (held : table key = some seed) :
    ((Table K Seed).randomOracle key).run table = pure (seed, table) := by
  rw [randomOracle.run_eq]
  simp only [held]

/-- A cell that a table does not hold is drawn and kept. -/
theorem randomOracle_run_fresh {key : K} {table : (Table K Seed).QueryCache}
    (fresh : table key = none) :
    ((Table K Seed).randomOracle key).run table =
      ($ᵗ Seed) >>= fun seed => pure (seed, table.cacheQuery key seed) := by
  rw [randomOracle.run_eq]
  simp only [fresh]

/-- A cell drawn from a table keeps every other cell of it. -/
theorem randomOracle_run_other {key : K} {table : (Table K Seed).QueryCache}
    {drawn : Seed × (Table K Seed).QueryCache}
    (member : drawn ∈ support (((Table K Seed).randomOracle key).run table)) :
    ∀ other, other ≠ key → drawn.2 other = table other := by
  intro other apart
  rw [randomOracle.run_eq] at member
  rcases held : table key with _ | seed
  · simp only [held] at member
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at member
    obtain ⟨value, _, rfl⟩ := member
    exact QueryCache.cacheQuery_of_ne _ _ apart
  · simp only [held, support_pure, Set.mem_singleton_iff] at member
    rw [member]

/-- What a cell drawn from a table leaves: a larger table, holding the drawn seed at the key,
and every other key as before. -/
theorem randomOracle_run_member {key : K} {table : (Table K Seed).QueryCache}
    {drawn : Seed × (Table K Seed).QueryCache}
    (member : drawn ∈ support (((Table K Seed).randomOracle key).run table)) :
    table ≤ drawn.2 ∧ drawn.2 key = some drawn.1 ∧
      ∀ other, other ≠ key → drawn.2 other = table other :=
  ⟨QueryImpl.withCaching_cache_le _ _ _ _ member, QueryImpl.withCaching_run_caches _ _ _ _ member,
    randomOracle_run_other member⟩

/-- Two cells of a table drawn in either order give the same seeds and the same table, in
distribution: cells apart are drawn apart, and one cell is drawn once. -/
theorem randomOracle_commutes (first second : K) (table : (Table K Seed).QueryCache) :
    (((Table K Seed).randomOracle first).run table >>= fun one =>
      ((Table K Seed).randomOracle second).run one.2 >>= fun other =>
        (pure ((one.1, other.1), other.2) : ProbComp _)) =ᵈ
      (((Table K Seed).randomOracle second).run table >>= fun other =>
        ((Table K Seed).randomOracle first).run other.2 >>= fun one =>
          (pure ((one.1, other.1), one.2) : ProbComp _)) := by
  by_cases same : first = second
  · subst same
    rcases held : table first with _ | seed
    · rw [randomOracle_run_fresh held]
      simp only [bind_assoc, pure_bind,
        randomOracle_run_held (QueryCache.cacheQuery_self table first _)]
      exact EvalDistEq.rfl
    · simp only [randomOracle_run_held held, pure_bind]
      exact EvalDistEq.rfl
  · rcases heldFirst : table first with _ | seed <;>
      rcases heldSecond : table second with _ | other
    · rw [randomOracle_run_fresh heldFirst, randomOracle_run_fresh heldSecond]
      simp only [bind_assoc, pure_bind]
      have firstFresh : ∀ seed, (table.cacheQuery second seed) first = none := fun seed => by
        rw [QueryCache.cacheQuery_of_ne _ _ same]; exact heldFirst
      have secondFresh : ∀ seed, (table.cacheQuery first seed) second = none := fun seed => by
        rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm same)]; exact heldSecond
      simp only [randomOracle_run_fresh (firstFresh _), randomOracle_run_fresh (secondFresh _),
        bind_assoc, pure_bind, QueryCache.cacheQuery_comm table (Ne.symm same)]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    · have secondHeld : ∀ seed, (table.cacheQuery first seed) second = some other :=
        fun seed => by rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm same)]; exact heldSecond
      rw [randomOracle_run_fresh heldFirst, randomOracle_run_held heldSecond]
      simp only [bind_assoc, pure_bind, randomOracle_run_held (secondHeld _),
        randomOracle_run_fresh heldFirst]
      exact EvalDistEq.rfl
    · have firstHeld : ∀ other, (table.cacheQuery second other) first = some seed :=
        fun other => by rw [QueryCache.cacheQuery_of_ne _ _ same]; exact heldFirst
      rw [randomOracle_run_held heldFirst, randomOracle_run_fresh heldSecond]
      simp only [bind_assoc, pure_bind, randomOracle_run_held (firstHeld _),
        randomOracle_run_fresh heldSecond]
      exact EvalDistEq.rfl
    · simp only [randomOracle_run_held heldFirst, randomOracle_run_held heldSecond, pure_bind]
      exact EvalDistEq.rfl

variable {σ : Type}

/-- A cell drawn with no note is the random oracle's draw on the table, with the state kept. -/
theorem silentCells_apply (key : K) (state : σ × (Table K Seed).QueryCache) :
    (silentCells σ key).run state =
      (fun drawn => (drawn.1, (state.1, drawn.2))) <$>
        ((Table K Seed).randomOracle key).run state.2 := by
  simp [silentCells, map_eq_bind_pure_comp]

/-- A computation over the cells drawn with no note is the random oracle's run on the table,
with the state kept. -/
theorem silentCells_run {β : Type} (walk : OracleComp (Table K Seed) β)
    (state : σ × (Table K Seed).QueryCache) :
    (simulateQ (silentCells σ) walk).run state =
      (fun found => (found.1, (state.1, found.2))) <$>
        (simulateQ (Table K Seed).randomOracle walk).run state.2 := by
  induction walk using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind key continuation same =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, silentCells_apply,
      bind_map_left, same, map_bind]

/-- Two cells drawn with no note commute. -/
theorem silentCell_commutes_silentCell (first second : K) :
    Commutes (silentCells (Seed := Seed) σ first) (silentCells σ second) := by
  intro state
  have drawn := (randomOracle_commutes first second state.2).map
    fun result => (result.1, (state.1, result.2))
  simp only [silentCells, StateT.run_bind, StateT.run_mk, StateT.run_pure, bind_assoc, pure_bind,
    map_bind, map_pure] at drawn ⊢
  exact drawn

/-- Two computations over the cells drawn with no note commute. -/
theorem silentCells_commutes_silentCells {β γ : Type} (first : OracleComp (Table K Seed) β)
    (second : OracleComp (Table K Seed) γ) :
    Commutes (simulateQ (silentCells σ) first) (simulateQ (silentCells σ) second) :=
  (Commutes.of_steps _ (silentCells σ) (fun key =>
    (Commutes.of_steps _ (silentCells σ) (silentCell_commutes_silentCell key) second).symm)
    first).symm

/-- **A computation over the cells of a table that is not read afterwards.** The random
oracle's run of a computation over the cells, and then of another on the table that it left,
gives what the other gives on the table as it was, in distribution. -/
theorem randomOracle_unread {β γ : Type} (first : OracleComp (Table K Seed) β)
    (second : OracleComp (Table K Seed) γ) (table : (Table K Seed).QueryCache) :
    ((simulateQ (Table K Seed).randomOracle first).run table >>= fun found =>
        (simulateQ (Table K Seed).randomOracle second).run' found.2) =ᵈ
      (simulateQ (Table K Seed).randomOracle second).run' table := by
  have swapped := ((silentCells_commutes_silentCells (σ := Unit) first second) ((), table)).map
    fun result => result.1.2
  simp only [StateT.run_bind, StateT.run_pure, silentCells_run, map_bind, map_pure,
    bind_map_left] at swapped
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def]
  refine swapped.trans (EvalDistEq.bind_right _ fun found =>
    OracleComp.EvalDistEq.bind_const _ _)

section World

variable {κ : Type} {others : OracleSpec.{0, 0} κ} (world : QueryImpl others (StateT σ ProbComp))
  (noted : K → σ → σ)

/-- **A cell drawn with no note commutes with each step of a world with a table**, whatever
note the world takes of a cell that it is asked. -/
theorem silentCell_commutes_tableWorld (key : K) (asked : (others + Table K Seed).Domain) :
    Commutes (silentCells σ key) (tableWorld world noted asked) := by
  intro state
  rcases asked with asked | other
  · simp only [silentCells, tableWorld, StateT.run_bind, StateT.run_mk, StateT.run_pure,
      bind_assoc, pure_bind]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · have drawn := (randomOracle_commutes key other state.2).map
      fun result => (result.1, (noted other state.1, result.2))
    simp only [silentCells, tableWorld, StateT.run_bind, StateT.run_mk, StateT.run_pure,
      bind_assoc, pure_bind, map_bind, map_pure] at drawn ⊢
    exact drawn

/-- **A computation over the cells drawn with no note commutes with a run in a world with a
table**, whatever note the world takes of a cell that it is asked. -/
theorem silentCells_commutes_run {β α : Type} (walk : OracleComp (Table K Seed) β)
    (computation : OracleComp (others + Table K Seed) α) :
    Commutes (simulateQ (silentCells σ) walk) (simulateQ (tableWorld world noted) computation) :=
  (Commutes.of_steps _ (silentCells σ) (fun key =>
    (Commutes.of_steps _ _ (silentCell_commutes_tableWorld world noted key) computation).symm)
    walk).symm

/-- A world with a table that, before each cell that it is asked, draws with no note the cells
that `ahead` asks at that cell, and then answers as the world with the table. -/
def aheadWorld (ahead : K → OracleComp (Table K Seed) Unit) :
    QueryImpl (others + Table K Seed) (StateT (σ × (Table K Seed).QueryCache) ProbComp) :=
  ⟨fun
    | .inl asked => tableWorld world noted (.inl asked)
    | .inr key => simulateQ (silentCells σ) (ahead key) >>= fun _ =>
        tableWorld world noted (.inr key)⟩

/-- **Cells drawn ahead are as cells drawn when asked.** A run in the world that draws ahead,
read afterwards by a computation over the cells of the table that it left, gives what the run
in the world with the table gives, with the state of the other oracles, so read. -/
theorem aheadWorld_read (ahead : K → OracleComp (Table K Seed) Unit) {α γ : Type}
    (computation : OracleComp (others + Table K Seed) α)
    (read : α → σ → OracleComp (Table K Seed) γ) (state : σ × (Table K Seed).QueryCache) :
    ((simulateQ (aheadWorld world noted ahead) computation).run state >>= fun played =>
        (fun found => (played.1, played.2.1, found)) <$>
          (simulateQ (Table K Seed).randomOracle (read played.1 played.2.1)).run' played.2.2) =ᵈ
      ((simulateQ (tableWorld world noted) computation).run state >>= fun played =>
        (fun found => (played.1, played.2.1, found)) <$>
          (simulateQ (Table K Seed).randomOracle (read played.1 played.2.1)).run'
            played.2.2) := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => exact EvalDistEq.rfl
  | query_bind asked continuation same =>
    rcases asked with asked | key
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      exact EvalDistEq.bind_right _ fun found => same found.1 found.2
    · have walked := silentCells_commutes_run world noted (ahead key)
        (liftM ((others + Table K Seed).query (.inr key)) >>= continuation) state
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_pure,
        bind_assoc] at walked ⊢
      have aheadStep : ((aheadWorld world noted ahead) (Sum.inr key)).run state =
          (simulateQ (silentCells σ) (ahead key)).run state >>= fun drawn =>
            ((tableWorld world noted) (Sum.inr key)).run drawn.2 := by
        simp [aheadWorld, StateT.run_bind]
      rw [aheadStep, bind_assoc]
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun drawn =>
        EvalDistEq.bind_right _ fun asked => same asked.1 asked.2) ?_
      have moved := walked.bind_left fun (result : (Unit × α) × σ × (Table K Seed).QueryCache) =>
        (fun found => (result.1.2, result.2.1, found)) <$>
          (simulateQ (Table K Seed).randomOracle (read result.1.2 result.2.1)).run' result.2.2
      simp only [bind_assoc, pure_bind] at moved
      refine moved.trans (EvalDistEq.bind_right _ fun asked =>
        EvalDistEq.bind_right _ fun played => ?_)
      rw [silentCells_run]
      simp only [bind_map_left, ← map_bind]
      exact (randomOracle_unread (ahead key) (read played.1 played.2.1) played.2.2).map _

end World

end Silent

end

end Demonstrandum
