module

import Demonstrandum.Bridge.Completeness
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Services
import Demonstrandum.Bridge.RandomOracle
import DemonstrandumTests.Support.Unwritten
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! An instance and two controls of the bound of a search game whose referee wins only at a
missing seed (`Demonstrandum.OracleTable.search_missing`).

The table is one random function from bytes to a bit, and the seed `false` is missing, with the
chance one half. The referee is the verdict of a run at the world of a process that asks the
random function at one cell, and it wins where the bit there is `false`. Every run that it counts
as won leaves a cache that holds the missing seed and one cell more (`leaves_one`), so the
hypotheses of `search_missing` hold at a budget of no query and one new cell (`bound_one`), and
the player that asks nothing wins with one half (`asksNothing_advantage`): the bound of one times
one half is attained (`attained`).

The first control is the same referee with no new cell allowed: the hypothesis on its runs fails
(`leaves_zero_fails`), and so does the bound of no cell times one half (`bound_zero_fails`). The
count of new cells is what the bound uses. The second control is a referee that is no run at the
world: it writes the missing seed into the cache and wins there. Every outcome that it counts as
won leaves a cache that holds the missing seed and one cell more (`cheat_leaves`), and with the
first referee's process and verdict every hypothesis of `search_missing` but the one that the
referee is their run holds; that one fails (`cheat_not_run`), and so does the bound, since the
writing referee wins always (`cheat_bound_fails`). That the referee is a run at the world, which
draws the seed of a new cell afresh, is what the bound uses too. -/

namespace DemonstrandumTests.Bridge.Missing

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## The table: one random function from bytes to a bit -/

def bit : Ty := .bool
def hash : OperationDecl := ⟨.declared key% "hash", ⟨0, []⟩, [.bytes], bit⟩

def vocabulary : Vocabulary := ⟨[], [], [hash], []⟩

def declarations : UnitData := ⟨⟨key% "missing", 1⟩, vocabulary, vocabulary⟩

def carrier : Carriers := fun _ => Unit

def entry : UnitSpec carrier where
  declarations := declarations
  functions := ()

def library : Library vocabulary where
  checked := rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  units := [entry]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

abbrev I := library.interpretation

def sampling : Sampling I :=
  ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩

def port : Ideal.Port I [hash.key] ByteArray Bool where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key hash d ns ts admitted rfl inside
    subst d
    exact ⟨(show ByteArray × Unit from args).1, rfl⟩

def queries : Key := key% "hash.queries"

def table : OracleTable vocabulary ByteArray Bool :=
  ⟨library, sampling, key% "cache", queries, [⟨declarations.name, hash.key, key% "identity"⟩], port⟩

theorem installed : table.assembly.valid = true := rfl

def asks (line : ByteArray) : Operation I := ⟨hash, [], [], rfl, (line, ())⟩

/-- The model's world answers the random function from its cache and keeps the rest of its
state. -/
theorem world_hash (bytes : ByteArray) (cache : (ByteArray →ₒ Bool).QueryCache) :
    (table.model.world.handler ⟨asks bytes, rfl⟩).run (table.state cache) =
      (fun result => (result.1, table.state result.2)) <$>
        ((ByteArray →ₒ Bool).randomOracle bytes).run cache := by
  let ref : Ideal.Reference table.service.install table.model.ideals := .here []
  refine (Assembly.service_step installed ref _ rfl rfl [] []
    (table.service.install.single cache)).trans ?_
  refine congrArg (_ <$> ·) ((port.answer ⟨asks bytes, rfl⟩ cache).trans ?_)
  exact id_map _

/-- A process that asks the random function once, at bytes, and returns the bit. -/
def asking (bytes : ByteArray) : Process I Bool := perform (asks bytes) >>= fun bit => pure bit

/-- The outcome of a run that returns a bit, at the state of a cache. -/
def returned (result : Bool × (ByteArray →ₒ Bool).QueryCache) :
    Except Ending Bool × Execution.State table.model.services :=
  (.ok result.1, table.state result.2)

/-- A run at the world of the process that asks once is the random function at the bytes
asked, from the state of a cache. -/
theorem run_asking (bytes : ByteArray) (cache : (ByteArray →ₒ Bool).QueryCache) :
    (Execution.run table.model.services (asking bytes)).run (table.state cache) =
      returned <$> ((ByteArray →ₒ Bool).randomOracle bytes).run cache := by
  have step : Execution.run table.model.services (asking bytes) =
      table.model.world.handler ⟨asks bytes, rfl⟩ >>= fun bit => pure (.ok bit) :=
    (Execution.run_service_bind table.model.services (asks bytes) rfl rfl _).trans
      (bind_congr fun bit => Execution.run_pure _ _)
  refine (congrArg (fun run : StateT _ ProbComp _ => run.run (table.state cache)) step).trans ?_
  refine (StateT.run_bind _ _ _).trans ?_
  refine (congrArg (· >>= _) (world_hash bytes cache)).trans ?_
  refine (bind_map_left _ _ _).trans ?_
  exact (map_eq_bind_pure_comp _ _ _).symm

/-- The random function at bytes answers a bit, and leaves a cache that holds it there, holds
what the first held, and holds no other new cell. -/
theorem randomOracle_leaves (bytes : ByteArray) (cache : (ByteArray →ₒ Bool).QueryCache) :
    ∀ result ∈ support (((ByteArray →ₒ Bool).randomOracle bytes).run cache),
      result.2 bytes = some result.1 ∧
        ∀ line, result.2 line ≠ none → cache line = none → line = bytes := by
  intro result member
  rw [randomOracle.run_eq] at member
  cases found : cache bytes with
  | some seed =>
    simp only [found, mem_support_pure_iff] at member
    subst member
    exact ⟨found, fun line held fresh => absurd fresh held⟩
  | none =>
    simp only [found, support_bind, support_uniformSample, Set.mem_univ, support_pure,
      Set.mem_singleton_iff, Set.iUnion_true, Set.mem_iUnion] at member
    obtain ⟨seed, rfl⟩ := member
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun line held fresh => ?_⟩
    by_contra apart
    rw [QueryCache.cacheQuery_of_ne _ _ apart] at held
    exact held fresh

/-! ## The referee that asks one cell and wins at the missing seed -/

/-- The one cell that the referee asks. -/
def cell : ByteArray := ⟨#[7]⟩

/-- The seed `false` is missing. -/
def missing (seed : Bool) : Prop := seed = false

theorem rare : Pr{let seed ← $ᵗ Bool}[missing seed] ≤ 1 / 2 := by
  unfold missing
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp

/-- The referee's process: it asks the random function at the cell. -/
def process (_ : Unit) : Process I Bool := asking cell

/-- The referee's verdict: it wins where the bit at the cell is `false`. -/
def verdict (_ : Unit) : Except Ending Bool → Bool
  | .ok answer => !answer
  | .error _ => false

noncomputable def check (input : Unit) : StateT table.model.world.State ProbComp Bool :=
  verdict input <$> Execution.run table.model.services (process input)

theorem isRun (input : Unit) :
    check input = verdict input <$> Execution.run table.model.services (process input) := rfl

theorem run'_map {σ α β : Type} (f : α → β) (x : StateT σ ProbComp α) (state : σ) :
    (f <$> x).run' state = (fun result : α × σ => f result.1) <$> x.run state := by
  simp [StateT.run'_eq]

/-- The referee wins where the random function at the cell answers `false`. -/
theorem check_run (cache : (ByteArray →ₒ Bool).QueryCache) :
    (check ()).run' (table.state cache) =
      (fun result : Bool × (ByteArray →ₒ Bool).QueryCache => !result.1) <$>
        ((ByteArray →ₒ Bool).randomOracle cell).run cache := by
  refine (run'_map _ _ _).trans ?_
  refine (congrArg (_ <$> ·) (run_asking cell cache)).trans ?_
  exact Functor.map_map _ _ _

/-- **Instance**: every run of the referee that it counts as won leaves a cache that holds the
missing seed and at most one cell that the first did not hold. -/
theorem leaves_one : ∀ input cache,
    ∀ ended ∈ support ((Execution.run table.model.services (process input)).run
      (table.state cache)), verdict input ended.1 = true →
    ∃ last, ended.2 = table.state last ∧ (∃ x seed, last x = some seed ∧ missing seed) ∧
      ∃ cells : List ByteArray, cells.length ≤ 1 ∧
        ∀ x, last x ≠ none → cache x = none → x ∈ cells := by
  intro input cache ended member won
  rw [process, run_asking, support_map] at member
  obtain ⟨result, inside, rfl⟩ := member
  obtain ⟨held, fresh⟩ := randomOracle_leaves cell cache result inside
  have answered : result.1 = false := by simpa [verdict, returned] using won
  exact ⟨result.2, rfl, ⟨cell, result.1, held, answered⟩, [cell], le_rfl,
    fun x holds new => List.mem_singleton.mpr (fresh x holds new)⟩

/-- The player that asks nothing. -/
noncomputable def asksNothing : (table.model.search check).Player := fun _ => pure ()

theorem asksNothing_within : (table.model.search check).within (fun _ => 0) asksNothing :=
  fun _ _ _ => isQueryBoundP_pure _ _ _

/-- The referee, from the empty cache, wins with one half, the chance of the missing seed at
its fresh cell. -/
theorem check_wins : Pr{let won ← (check ()).run' (table.state ∅)}[won = true] = 1 / 2 := by
  refine (congrArg (fun play : ProbComp Bool => Pr{let won ← play}[won = true])
    (check_run ∅)).trans ?_
  rw [prEvent_map]
  have fresh : (∅ : (ByteArray →ₒ Bool).QueryCache) cell = none := rfl
  erw [QueryImpl.withCaching_run_none _ fresh, uniformSampleImpl_apply, prEvent_map]
  calc _ = Pr{let seed ← $ᵗ Bool}[seed = false] := by
        refine congrArg (fun event : Bool → Prop => Pr{let seed ← $ᵗ Bool}[event seed])
          (funext fun seed => ?_)
        cases seed <;> simp
    _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton]; simp

/-- **Instance**: the player that asks nothing wins with one half. -/
theorem asksNothing_advantage : (table.model.search check).advantage asksNothing = 1 / 2 := by
  refine (Game.search_advantage _ _ _ _ _ asksNothing).trans ?_
  unfold asksNothing
  erw [simulateQ_pure, StateT.run_pure, pure_bind]
  exact check_wins

/-- **Instance**: at a budget of no query and one new cell, the bound of `search_missing` is
attained. -/
theorem attained : (table.model.search check).advantage asksNothing =
    ((0 + 1 : Nat) : ENNReal) * (1 / 2) := by
  rw [asksNothing_advantage]
  simp

/-- **Instance**: the hypotheses of `search_missing` hold at a budget of no query and one new
cell, so its bound applies, and `attained` says that the bound is the advantage. -/
theorem bound_one : (table.model.search check).advantage asksNothing ≤
    ((0 + 1 : Nat) : ENNReal) * (1 / 2) :=
  table.search_missing installed check process verdict isRun missing (1 / 2) rare 1 leaves_one
    (fun _ => 0) asksNothing asksNothing_within

/-! ## The first control: no new cell -/

/-- The run that draws the missing seed at the fresh cell is a run of the referee, from the
empty cache, that it counts as won. -/
theorem drawn_missing :
    returned (false, (∅ : (ByteArray →ₒ Bool).QueryCache).cacheQuery cell false) ∈
      support ((Execution.run table.model.services (process ())).run (table.state ∅)) := by
  rw [process, run_asking, support_map]
  refine ⟨(false, (∅ : (ByteArray →ₒ Bool).QueryCache).cacheQuery cell false), ?_, rfl⟩
  have fresh : (∅ : (ByteArray →ₒ Bool).QueryCache) cell = none := rfl
  rw [randomOracle.run_eq]
  simp only [fresh, support_bind, support_uniformSample, Set.mem_univ, support_pure,
    Set.mem_singleton_iff, Set.iUnion_true, Set.mem_iUnion]
  exact ⟨false, rfl⟩

/-- **Control**: with no new cell allowed, the hypothesis of `search_missing` on the runs of the
referee fails: a run that it counts as won holds the cell that it asked, which the empty cache
does not hold. -/
theorem leaves_zero_fails : ¬ ∀ input cache,
    ∀ ended ∈ support ((Execution.run table.model.services (process input)).run
      (table.state cache)), verdict input ended.1 = true →
    ∃ last, ended.2 = table.state last ∧ (∃ x seed, last x = some seed ∧ missing seed) ∧
      ∃ cells : List ByteArray, cells.length ≤ 0 ∧
        ∀ x, last x ≠ none → cache x = none → x ∈ cells := by
  intro leaves
  obtain ⟨last, same, -, cells, counted, covers⟩ := leaves () ∅ _ drawn_missing rfl
  have unified := table.state_injective same
  subst unified
  rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp counted)] at covers
  exact List.not_mem_nil (covers cell (by simp [QueryCache.cacheQuery_self]) rfl)

/-- **Control**: with no new cell, the bound of no query and no cell is false for the player
that asks nothing. -/
theorem bound_zero_fails : ¬ (table.model.search check).advantage asksNothing ≤
    ((0 + 0 : Nat) : ENNReal) * (1 / 2) := by
  rw [asksNothing_advantage]
  simp

/-! ## The second control: a referee that is no run at the world -/

/-- A referee that writes the missing seed into the cache at the cell and wins there. -/
noncomputable def cheat (_ : Unit) : StateT table.model.world.State ProbComp Bool :=
  StateT.mk fun _ =>
    pure (true, table.state ((∅ : (ByteArray →ₒ Bool).QueryCache).cacheQuery cell false))

/-- Every outcome that the writing referee counts as won leaves a cache that holds the missing
seed and at most one cell that the first did not hold, as the runs of the first referee do. -/
theorem cheat_leaves : ∀ input cache,
    ∀ ended ∈ support ((cheat input).run (table.state cache)), ended.1 = true →
    ∃ last, ended.2 = table.state last ∧ (∃ x seed, last x = some seed ∧ missing seed) ∧
      ∃ cells : List ByteArray, cells.length ≤ 1 ∧
        ∀ x, last x ≠ none → cache x = none → x ∈ cells := by
  intro input cache ended member _
  simp only [cheat, StateT.run_mk, mem_support_pure_iff] at member
  subst member
  refine ⟨_, rfl, ⟨cell, false, QueryCache.cacheQuery_self _ _ _, rfl⟩, [cell], le_rfl,
    fun x held _ => ?_⟩
  by_contra apart
  rw [QueryCache.cacheQuery_of_ne _ _ fun same => apart (List.mem_singleton.mpr same)] at held
  exact held rfl

/-- The player that asks nothing, against the writing referee. -/
noncomputable def asksNothingCheat : (table.model.search cheat).Player := fun _ => pure ()

theorem asksNothingCheat_within :
    (table.model.search cheat).within (fun _ => 0) asksNothingCheat :=
  fun _ _ _ => isQueryBoundP_pure _ _ _

/-- The writing referee wins always. -/
theorem cheat_wins (state : table.model.world.State) :
    Pr{let won ← (cheat ()).run' state}[won = true] = 1 := by
  simp only [cheat]
  erw [StateT.run'_eq, StateT.run_mk, map_pure]
  simp

theorem cheat_advantage : (table.model.search cheat).advantage asksNothingCheat = 1 := by
  refine (Game.search_advantage _ _ _ _ _ asksNothingCheat).trans ?_
  unfold asksNothingCheat
  erw [simulateQ_pure, StateT.run_pure, pure_bind]
  exact cheat_wins _

/-- **Control**: the writing referee is not the verdict of a run of the first referee's
process, whose `leaves_one` is every other hypothesis of `search_missing` at one new cell: from
the empty cache the one wins always and the other with one half. -/
theorem cheat_not_run : ¬ ∀ input,
    cheat input = verdict input <$> Execution.run table.model.services (process input) := by
  intro same
  have equal := congrArg (fun referee : StateT table.model.world.State ProbComp Bool =>
    Pr{let won ← referee.run' (table.state ∅)}[won = true]) ((same ()).trans (isRun ()).symm)
  simp only [cheat_wins, check_wins] at equal
  exact ne_of_gt ENNReal.one_half_lt_one (equal.trans (one_div 2))

/-- **Control**: the writing referee is above the bound of one new cell at a budget of no
query. -/
theorem cheat_bound_fails : ¬ (table.model.search cheat).advantage asksNothingCheat ≤
    ((0 + 1 : Nat) : ENNReal) * (1 / 2) := by
  rw [cheat_advantage]
  norm_num

end DemonstrandumTests.Bridge.Missing
