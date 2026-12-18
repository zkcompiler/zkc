module

public import Demonstrandum.Bridge.World.Assembly

/-!
# Looking up a declaration or an installed service

Both the player and code use the installed ports. The counter is selected
from the very same list. Its predicate sees the request, never the answer.
-/

namespace Demonstrandum

open Quod.Datum

public section

universe u

variable {v : Vocabulary} {a : Assembly v}

namespace Ownership

/-- In a disjoint family the complete list of matches at a covered key
consists of exactly the component that supplies it. -/
theorem filter_one {α : Type u} {β : Type} [DecidableEq β] (keys : α → List β)
    {xs : List α} {x : α} {k : β} (disjoint : (xs.flatMap keys).Nodup)
    (present : x ∈ xs) (covered : k ∈ keys x) :
    xs.filter (fun item => (keys item).contains k) = [x] := by
  induction xs with
  | nil => contradiction
  | cons first rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at disjoint
    rcases List.mem_cons.mp present with rfl | later
    · rw [List.filter_cons_of_pos (p := fun i => (keys i).contains k) (List.contains_iff_mem.mpr covered)]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro next member hit
      exact disjoint.2.2 k covered k
        (List.mem_flatMap.mpr ⟨next, member, List.contains_iff_mem.mp hit⟩) rfl
    · have absent : k ∉ keys first := fun hit => disjoint.2.2 k hit k
        (List.mem_flatMap.mpr ⟨x, later, covered⟩) rfl
      rw [List.filter_cons_of_neg (p := fun i => (keys i).contains k)
        (fun h => absent (List.contains_iff_mem.mp h))]
      exact ih disjoint.2.1 later

theorem exactly_iff {α : Type} [DecidableEq α] {expected supplied : List α} :
    exactly expected supplied = true ↔
      supplied.Nodup ∧ (∀ k, k ∈ supplied ↔ k ∈ expected) := by
  simp only [exactly, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
  grind

theorem function_owner {units : List UnitData} {key : Key}
    (valid : valid v units = true) (present : key ∈ v.functions.map (·.key)) :
    ∃ owner, units.filter (fun u => (u.owned.functions.map (·.key)).contains key) = [owner] := by
  simp only [Ownership.valid, Bool.and_eq_true] at valid
  obtain ⟨unique, all⟩ := exactly_iff.mp valid.1.1.2
  obtain ⟨owner, held, supplies⟩ := List.mem_flatMap.mp ((all _).mpr present)
  exact ⟨owner, filter_one _ unique held supplies⟩

theorem noncore {units : List UnitData} {services : List ServiceName}
    (valid : routes units services = true) {s : ServiceName} (installed : s ∈ services)
    {key : OperationKey} (owns : key ∈ s.operations) :
    available key = true := by
  obtain ⟨p, inside, rfl⟩ := List.mem_map.mp owns
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 s installed
  exact (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p inside)).1

end Ownership

namespace Assembly

theorem instance_unique (valid : a.valid = true) {s : ServiceName}
    (installed : s ∈ a.names.services) :
    a.names.services.filter (fun other => decide (s.instanceName = other.instanceName)) = [s] := by
  have legal := routes valid
  simp only [Ownership.routes, Bool.and_eq_true, decide_eq_true_eq] at legal
  have unique : (a.names.services.flatMap fun x => [x.instanceName]).Nodup := by
    have h := legal.1.1.1
    rw [← List.flatMap_singleton' (a.names.services.map (·.instanceName)), List.flatMap_map] at h
    exact h
  simpa [List.contains_cons] using
    Ownership.filter_one (fun x : ServiceName => [x.instanceName]) unique installed
      (List.mem_singleton_self s.instanceName)

/-- Exactly one class tests true, even if other ports share the service. -/
theorem charged (valid : a.valid = true) {ideal : Ideal a.model.interpretation}
    (installed : ideal ∈ a.model.ideals)
    (op : {o : Operation a.model.interpretation // within a.model.asked o = true})
    (inside : within ideal.provides op.val = true) :
    (a.model.classes.filter (fun entry => entry.2 op)).map Prod.fst = [ideal.service.charge] := by
  have one := Ownership.filter_one Ideal.provides (disjoint valid) installed
    (List.contains_iff_mem.mp inside)
  simp only [Model.classes, List.filter_map, List.map_map, Function.comp_def]
  rw [one]
  rfl

/-- Every public request is an uncharged private draw or is charged to exactly
one installed service. In particular the player cannot use the wire,
the verifier's coin or a message operation. -/
theorem player_cases (valid : a.valid = true)
    (op : {o : Operation a.model.interpretation // within a.model.asked o = true}) :
    let paid := (a.model.classes.filter (fun entry => entry.2 op)).map Prod.fst
    (op.val.declaration.key = Core.sample.key ∧ paid = []) ∨
    (Ownership.available op.val.declaration.key = true ∧
      ∃ ideal ∈ a.model.ideals, within ideal.provides op.val = true ∧
        paid = [ideal.service.charge]) := by
  have asked : op.val.declaration.key ∈ a.model.asked := List.contains_iff_mem.mp op.property
  rcases List.mem_cons.mp asked with sample | routed
  · refine .inl ⟨sample, ?_⟩
    simp only [Model.classes, List.filter_map, List.map_map, Function.comp_def,
      List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro ideal installed inside
    have available := Ownership.noncore (routes valid)
      (List.mem_map_of_mem (f := Ideal.service) installed) (List.contains_iff_mem.mp inside)
    rw [sample] at available
    contradiction
  · obtain ⟨ideal, installed, inside⟩ := List.mem_flatMap.mp routed
    have permitted := Ownership.noncore (routes valid)
      (List.mem_map_of_mem (f := Ideal.service) installed) inside
    have provided := List.contains_iff_mem.mpr inside
    exact .inr ⟨permitted, ideal, installed, provided, charged valid installed op provided⟩

end Assembly

end

end Demonstrandum
