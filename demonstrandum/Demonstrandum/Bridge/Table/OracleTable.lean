module

public import Demonstrandum.Bridge.World.Services
public import Demonstrandum.Theory.Route.Carried
public import Demonstrandum.Theory.StateRestoration
import Demonstrandum.Bridge.World.RandomOracle
import Demonstrandum.Theory.Route.Carried
import Demonstrandum.Theory.StateRestoration.TableWorld

/-!
# A search game with a single random function

The assembly fixes the interpretation, the sampler and the projection of
each operation. Its ports can share an input. The proof maps the resulting
inputs injectively to keys of a table in the target game. One request
costs one query even on a hit. The key and the type of submission are
independent of the protocol and of the number of rounds.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- A view of a concrete assembly. A proof uses this view by equality
with the actual model selected in the statement. -/
structure OracleTable (v : Vocabulary) (X Seed : Type) where
  /-- The library of the assembly. -/
  library : Library v
  /-- The sampling of the library's interpretation. -/
  sampling : Sampling library.interpretation
  /-- The name of the function's service. -/
  name : Key
  /-- The entry of the budget of a goal that bounds the queries of the service. -/
  charge : Key
  /-- The ports of the service. -/
  ports : List PortName
  /-- The port of the service: an operation of its ports asks the function at a key of the table,
  and the type of its reply is that of a seed. -/
  port : Ideal.Port library.interpretation (ports.map (·.operation)) X Seed

namespace OracleTable

variable {v : Vocabulary} {X Seed K : Type} [DecidableEq X] [SampleableType Seed]
  (a : OracleTable v X Seed)

def service : Ideal.Recipe a.library.interpretation := .oracle a.name a.charge a.ports a.port

def assembly : Assembly v := ⟨a.library, a.sampling, [a.service]⟩

abbrev model := a.assembly.model

def state (cache : (X →ₒ Seed).QueryCache) : a.model.world.State :=
  a.model.state [] [] (a.service.install.single cache)

abbrev PlayerSpec := restrict a.model.interpretation (within a.model.asked)

abbrev Oracles (K Seed : Type) := unifSpec + Table K Seed

abbrev TableState (K Seed : Type) := Unit × (Table K Seed).QueryCache

variable (place : X → K)

def project (cache : (Table K Seed).QueryCache) : (X →ₒ Seed).QueryCache :=
  ⟨fun x => cache (place x)⟩

variable [DecidableEq K]

omit [SampleableType Seed] in
theorem project_store (apart : Function.Injective place) (cache : (Table K Seed).QueryCache)
    (x : X) (seed : Seed) :
    project place (cache.cacheQuery (place x) seed) =
      (project place cache).cacheQuery x seed := by
  refine QueryCache.ext fun other => ?_
  by_cases same : other = x
  · subst other; simp [project]
  · have different : place other ≠ place x := fun eq => same (apart eq)
    simp [project, same, different]

def carry (s : Unit × TableState K Seed) := a.state (project place s.2.2)

theorem paid_or_sample (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (free : ¬ within (a.ports.map (·.operation)) op = true) :
    within [Core.sample.key] op = true := by
  change within (Core.sample.key :: (a.ports.map (·.operation) ++ [])) op = true at asked
  simp only [within, List.contains_cons, List.append_nil, Bool.or_eq_true, List.contains_nil,
    Bool.or_false] at asked free ⊢
  exact asked.resolve_right free

noncomputable def handler : QueryImpl a.PlayerSpec (StateT Unit (OracleComp (Oracles K Seed))) :=
  ⟨fun op =>
    if paid : within (a.ports.map (·.operation)) op.val = true then
      let input := a.port.project ⟨op.val, paid⟩
      liftM (cast input.property <$>
        (liftM ((Oracles K Seed).query (.inr (place input.val))) : OracleComp (Oracles K Seed) Seed))
    else
      liftM (liftComp ((a.sampling.samples.handler
        ⟨op.val, a.paid_or_sample op.val op.property paid⟩).run' ()) (Oracles K Seed))⟩

private theorem sample {α : Type} (draws : ProbComp α) (st : TableState K Seed) :
    (simulateQ (tableWorld (K := K) (Seed := Seed) ownDraws (fun _ s => s))
      ((liftM (liftComp draws (Oracles K Seed)) :
        StateT Unit (OracleComp (Oracles K Seed)) α).run ())).run st =
      (fun value => ((value, ()), st)) <$> draws := by
  simp only [StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map,
    StateT.run_map, simulateQ_tableWorld_ownDraws_liftComp, Functor.map_map]

/-- Each call commutes with the map of caches. The statement quantifies
over the entire public interface, including queries that the verifier
never issues. -/
theorem step (valid : a.assembly.valid = true) (apart : Function.Injective place)
    (op : Operation a.model.interpretation) (asked : within a.model.asked op = true)
    (cache : (Table K Seed).QueryCache) :
    (fun r => (r.1.1, a.carry place (r.1.2, r.2))) <$>
        (simulateQ (tableWorld (K := K) (Seed := Seed) ownDraws (fun _ s => s))
          ((a.handler place ⟨op, asked⟩).run ())).run ((), cache) =
      ((a.model.world.narrow a.model.asked_provided).handler ⟨op, asked⟩).run
        (a.state (project place cache)) := by
  erw [World.narrow_handler]
  by_cases paid : within (a.ports.map (·.operation)) op = true
  · let ref : Ideal.Reference a.service.install a.model.ideals := .here []
    let x := (a.port.project ⟨op, paid⟩).val
    refine Eq.trans ?_ (Assembly.service_step valid ref op _ paid [] []
      (a.service.install.single (project place cache))).symm
    erw [a.port.answer ⟨op, paid⟩ (project place cache)]
    erw [← randomOracle_run_map (project place) (place x) x
      (fun _ => rfl) (fun table seed => project_store place apart table x seed) cache]
    rw [show a.handler place ⟨op, asked⟩ = _ from dite_eq_left paid]
    simp only [StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map,
      simulateQ_spec_query, StateT.run_map, Functor.map_map]
    erw [tableWorld_run_inr, Functor.map_map, Functor.map_map]
    rfl
  · have own := a.paid_or_sample op asked paid
    refine Eq.trans ?_ (a.model.sample_step op _ own [] []
      (a.service.install.single (project place cache))).symm
    rw [show a.handler place ⟨op, asked⟩ = _ from dite_eq_right paid]
    erw [sample, Functor.map_map]
    rfl

variable {A B : Type}

/-- The game on the other side of the simulation. Its final check can
replay any number of messages. Only the player's calls count here. -/
noncomputable def search (finish : B → StateT (TableState K Seed) ProbComp Bool) :=
  Game.search (Oracles K Seed) (tableWorld ownDraws (fun _ s => s)) ((), ∅)
    (pure ((), ())) (fun _ => finish) 0 [(cells, Sum.isRight)]

theorem advantage (valid : a.assembly.valid = true) (apart : Function.Injective place)
    (check : A → StateT a.model.world.State ProbComp Bool)
    (finish : B → StateT (TableState K Seed) ProbComp Bool) (read : A → B)
    (same : ∀ given cache,
      (check given).run' (a.state (project place cache)) =
        (finish (read given)).run' ((), cache))
    (player : (a.model.search check).Player) :
    (a.model.search check).advantage player =
      (search finish).advantage (fun u => read <$> translated (a.handler place) () player u) := by
  refine advantage_translated_map (a.handler place) () _ _ _ _ _ _ _ _ read 0 _ _
    (a.carry place) rfl ?_ ?_ player
  · rintro ⟨op, asked⟩ ⟨⟩ ⟨⟨⟩, cache⟩
    exact a.step place valid apart op asked cache
  · rintro ⟨⟩ given ⟨⟩ ⟨⟨⟩, cache⟩
    exact same given cache

theorem within_budget
    (check : A → StateT a.model.world.State ProbComp Bool)
    (finish : B → StateT (TableState K Seed) ProbComp Bool) (read : A → B)
    (budget : Budget) (player : (a.model.search check).Player)
    (held : (a.model.search check).within budget player) :
    (search finish).within (fun key => if key = cells then budget a.charge else 0)
      (fun u => read <$> translated (a.handler place) () player u) := by
  refine within_translated_map (a.handler place) () _ _ _ _ _ _ _ _ 0 0 _ _ _ _ ?_ read player held
  intro entry member
  simp only [List.mem_singleton] at member
  subst entry
  refine ⟨_, List.mem_cons_self, le_rfl, ?_⟩
  rintro ⟨op, asked⟩ ⟨⟩
  change ((a.handler place ⟨op, asked⟩).run ()).IsQueryBoundP
    (fun i : ℕ ⊕ K => i.isRight = true)
    (if within (a.ports.map (·.operation)) op then 1 else 0)
  split
  · rename_i paid
    rw [show a.handler place ⟨op, asked⟩ = _ from dite_eq_left paid]
    erw [StateT.run_monadLift, monadLift_self, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rename_i free
    rw [show a.handler place ⟨op, asked⟩ = _ from dite_eq_right free]
    exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_isRight _) fun _ =>
      isQueryBoundP_pure _ _ 0

end OracleTable

end

end Demonstrandum
