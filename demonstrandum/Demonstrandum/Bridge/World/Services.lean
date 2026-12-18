module

public import Demonstrandum.Bridge.World.Ownership
public import Demonstrandum.Bridge.World.Worlds

/-!
# The state of one service in an installation

A reference identifies a member together with its state type. Clients can
use a membership proof without knowing where a cache occurs in the product.
A request changes only that cache. No answer can update another instance.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

namespace Ideal

inductive Reference (target : Ideal I) : List (Ideal I) → Type 1 where
  | here (rest : List (Ideal I)) : Reference target (target :: rest)
  | there (first : Ideal I) {rest : List (Ideal I)} (later : Reference target rest) :
      Reference target (first :: rest)

namespace Reference

variable {target other : Ideal I} {all : List (Ideal I)}

theorem of_mem (present : target ∈ all) : Nonempty (Reference target all) := by
  induction present with
  | head rest => exact ⟨.here rest⟩
  | tail first _ ih => obtain ⟨ref⟩ := ih; exact ⟨.there first ref⟩

theorem mem (ref : Reference target all) : target ∈ all := by
  induction ref with
  | here => exact .head _
  | there head _ ih => exact .tail head ih

@[expose] def get : {all : List (Ideal I)} → Reference target all →
    (together all).State → target.world.State
  | _, .here _, state => state.1
  | _, .there _ rest, state => rest.get state.2

@[expose] def set : {all : List (Ideal I)} → Reference target all →
    (together all).State → target.world.State → (together all).State
  | _, .here _, state, value => (value, state.2)
  | _, .there _ rest, state, value => (state.1, rest.set state.2 value)

theorem get_initial (ref : Reference target all) :
    ref.get (together all).initial = target.world.initial := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact ih

theorem get_set (ref : Reference target all) (state : (together all).State)
    (value : target.world.State) : ref.get (ref.set state value) = value := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact ih state.2

theorem frame (ref : Reference target all) (second : Reference other all)
    (apart : target.service.instanceName ≠ other.service.instanceName)
    (state : (together all).State) (value : target.world.State) :
    second.get (ref.set state value) = second.get state := by
  induction ref with
  | here =>
    cases second with
    | here => exact (apart rfl).elim
    | there => rfl
  | there _ _ ih =>
    cases second with
    | here => rfl
    | there _ tail => exact ih tail state.2

theorem provided (ref : Reference target all) (op : Operation I)
    (inside : within target.provides op = true) :
    within (all.flatMap (·.provides)) op = true :=
  List.contains_iff_mem.mpr (List.mem_flatMap.mpr
    ⟨target, ref.mem, List.contains_iff_mem.mp inside⟩)

theorem step (ref : Reference target all) (disjoint : (all.flatMap (·.provides)).Nodup)
    (op : Operation I) (inside : within target.provides op = true)
    (state : (together all).State) :
    ((together all).handler ⟨op, ref.provided op inside⟩).run state =
      (fun r => (r.1, ref.set state r.2)) <$>
        (target.world.handler ⟨op, inside⟩).run (ref.get state) := by
  induction ref with
  | here rest =>
    exact World.or_handler_run_of_left target.world (together rest) _ inside state
  | @there first rest later ih =>
    rw [List.flatMap_cons, List.nodup_append] at disjoint
    have next := later.provided op inside
    have skip : within first.provides op = false := by
      apply Bool.eq_false_iff.mpr
      intro earlier
      exact disjoint.2.2 _ (List.contains_iff_mem.mp earlier) _
        (List.contains_iff_mem.mp next) rfl
    have routed := World.or_handler_run_of_right first.world (together rest)
      ⟨op, (there first later).provided op inside⟩ skip next state
    erw [ih disjoint.2.1, Functor.map_map] at routed
    exact routed

end Reference
end Ideal

/-- A port of a valid installation is reached without an additional
routing hypothesis. The wire, table and other service states are preserved. -/
theorem Assembly.service_step {a : Assembly v} (valid : a.valid = true)
    {target : Ideal a.model.interpretation} (ref : Ideal.Reference target a.model.ideals)
    (op : Operation a.model.interpretation) (provided : within a.model.serviceKeys op = true)
    (inside : within target.provides op = true)
    (said : List (Val a.model.interpretation.carrier)) (sent : List (Sent a.model.interpretation))
    (state : (Ideal.together a.model.ideals).State) :
    (a.model.world.handler ⟨op, provided⟩).run (a.model.state said sent state) =
      (fun answer => (answer.1, a.model.state said sent (ref.set state answer.2))) <$>
        (target.world.handler ⟨op, inside⟩).run (ref.get state) := by
  have avail := Ownership.noncore (routes valid)
    (List.mem_map_of_mem (f := Ideal.service) ref.mem) (List.contains_iff_mem.mp inside)
  have apart : within [Core.send.key, Core.coin.key, Core.sample.key] op = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    simp only [within, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with h | h | h <;> rw [h] at avail <;> contradiction
  rw [a.model.ideal_step op provided (ref.provided op inside) apart]
  erw [ref.step (disjoint valid) op inside, Functor.map_map]
  rfl

/-- An operation of a service of a valid installation is no operation of the store: the
installation routes a key that is available, and the keys of the store are the sends and the
queries of the kinds. -/
theorem Assembly.service_ordinary {a : Assembly v} (valid : a.valid = true)
    {target : Ideal a.model.interpretation} (ref : Ideal.Reference target a.model.ideals)
    (op : Operation a.model.interpretation) (inside : within target.provides op = true) :
    within (storeKeys v) op = false := by
  have avail := Ownership.noncore (routes valid)
    (List.mem_map_of_mem (f := Ideal.service) ref.mem) (List.contains_iff_mem.mp inside)
  refine Bool.eq_false_iff.mpr fun hit => ?_
  simp only [within, storeKeys, List.contains_iff_mem, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hit
  obtain ⟨kind, -, same | same⟩ := hit <;> rw [same] at avail <;> contradiction

/-- **A step of code at a service of a valid installation**: code that performs an operation of
a service and goes on runs, in the model's world, as the service's own world answers the
operation from the service's state, and then as what follows from the state with that service's
state replaced. The wire, the table and the states of the other services are as they were. -/
theorem Assembly.run_service_bind {a : Assembly v} (valid : a.valid = true)
    {target : Ideal a.model.interpretation} (ref : Ideal.Reference target a.model.ideals)
    (op : Operation a.model.interpretation) (inside : within target.provides op = true)
    {α : Type}
    (rest : El a.model.interpretation.carrier op.reply → Process a.model.interpretation α)
    (said : List (Val a.model.interpretation.carrier)) (sent : List (Sent a.model.interpretation))
    (state : (Ideal.together a.model.ideals).State) :
    (Execution.run a.model.services (perform op >>= rest)).run (a.model.state said sent state) =
      (target.world.handler ⟨op, inside⟩).run (ref.get state) >>= fun answer =>
        (Execution.run a.model.services (rest answer.1)).run
          (a.model.state said sent (ref.set state answer.2)) := by
  have provided : within a.model.serviceKeys op = true := by
    have deep := ref.provided _ inside
    simp only [within, Model.serviceKeys, List.contains_append, Bool.or_eq_true] at deep ⊢
    exact Or.inr (Or.inr (Or.inr deep))
  rw [Execution.run_service_bind _ _ (Assembly.service_ordinary valid ref op inside) provided]
  erw [StateT.run_bind, Assembly.service_step valid ref _ provided inside said sent state,
    bind_map_left]

/-- An adaptive player can be run on the sampling and ideal services
alone. At fixed initial service state the wire and message table
cannot change the result or the final service state. Both stay intact. -/
theorem Assembly.player_run {a : Assembly v} {α : Type} (valid : a.valid = true)
    (player : OracleComp (restrict a.model.interpretation (within a.model.asked)) α)
    (said : List (Val a.model.interpretation.carrier)) (sent : List (Sent a.model.interpretation))
    (installed : (Ideal.together a.model.ideals).State) :
    (simulateQ (a.model.world.narrow a.model.asked_provided).handler player).run
        (a.model.state said sent installed) =
      (fun r => (r.1, a.model.state said sent r.2.2)) <$>
        (simulateQ (a.model.sampling.samples.or (Ideal.together a.model.ideals)).handler player).run
          ((), installed) := by
  let services := a.model.sampling.samples.or (Ideal.together a.model.ideals)
  let liftState : services.State → a.model.world.State := fun s => a.model.state said sent s.2
  refine (map_run_simulateQ_eq_of_query_map_eq services.handler
    (a.model.world.narrow a.model.asked_provided).handler liftState ?_ player ((), installed)).symm
  rintro ⟨op, inside⟩ ⟨⟨⟩, state⟩
  have separate : within [Core.send.key, Core.coin.key] op = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [within, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    have publicOp := player_cases valid ⟨op, inside⟩
    rcases publicOp with ⟨k, _⟩ | ⟨k, _⟩ <;>
      rcases h with h | h <;> rw [h] at k <;> contradiction
  simp only [within, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff]
    at separate
  symm
  erw [World.narrow_handler]
  unfold liftState Model.state Model.world Model.services
  erw [Execution.withTable_handler, World.or_handler_run_of_right, World.or_handler_run_of_right]
  · erw [Functor.map_map, Functor.map_map]
    rfl
  all_goals simp only [within, List.contains_append, List.contains_cons, List.contains_nil,
    Bool.or_false, separate.1, separate.2, Bool.false_or] at inside ⊢
  exact inside

end

end Demonstrandum
