module

import QuodLibraryTests.Hash.Shared
meta import QuodLibraryTests.Hash.Shared
import DemonstrandumTests.Support.KernelRfl
import Demonstrandum.Bridge.World.Services

/-!
Two ports, one cache. A reset, an independent service and a projection
that drops both inputs are intentionally different experiments.
-/

namespace QuodLibraryTests.Hash.Replies

open Demonstrandum Quod.Datum OracleSpec OracleComp Shared

example : shared.valid = true ∧ separate.valid = true := by decide +kernel

example (msg : ByteArray) : (paired.project ⟨one msg, rfl⟩).val = msg := by kernel_rfl
example (msg : ByteArray) : (paired.project ⟨two msg, rfl⟩).val = msg := by kernel_rfl

meta def diagonal : List (Nat × Nat) := [(0, 0), (1, 1)]
meta def allPairs : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]

#guard replies shared.model rfl false left left == diagonal
#guard replies shared.model rfl false left right == allPairs
#guard replies shared.model rfl true left left == allPairs
#guard replies separate.model rfl false left left == allPairs
#guard replies (together dropped).model rfl false left right == diagonal

-- The deliberately wrong projection is of the same units and the same service by name, and it is
-- another model: a statement at the one assembly says nothing of the other.
example : (together dropped).library = shared.library ∧
    (together dropped).model.ideals.map (·.service) = shared.model.ideals.map (·.service) :=
  ⟨rfl, rfl⟩

private def observe (m : Model whole) : List (Nat × Nat) :=
  if h : m.asked.contains raw.key = true then replies m h false left right else []

example : (together dropped).model ≠ shared.model := by
  intro same
  have seen := congrArg observe same
  have bad : observe (together dropped).model = [(0, 0), (1, 1)] := by kernel_rfl
  have good : observe shared.model = [(0, 0), (0, 1), (1, 0), (1, 1)] := by kernel_rfl
  rw [bad, good] at seen
  contradiction

-- Ask twice on the player side. The second operation hits the first
-- cache entry but still spends the second request of this class.
private abbrev playerSpec := restrict I (within shared.model.asked)

private def twice (msg : ByteArray) : OracleComp playerSpec (Fin 2) :=
  liftM (playerSpec.query ⟨one msg, rfl⟩) >>= fun _ =>
    liftM (playerSpec.query ⟨two msg, rfl⟩)

private def charged (op : playerSpec.Domain) : Bool := shared.model.classes[0].2 op

example : shared.model.classes.map Prod.fst = [charge] := rfl
example (msg : ByteArray) :
    (twice msg).IsQueryBoundP (fun op => charged op = true) 2 ∧
    ¬ (twice msg).IsQueryBoundP (fun op => charged op = true) 1 := by
  have first : charged ⟨one msg, rfl⟩ = true := rfl
  have second : charged ⟨two msg, rfl⟩ = true := rfl
  have last (n : Nat) := isQueryBoundP_query_iff (spec := playerSpec)
    (fun op => charged op = true) ⟨two msg, rfl⟩ n
  simp only [twice, isQueryBoundP_query_bind_iff, first, ite_true]
  constructor
  · exact ⟨Or.inr (by decide), fun _ => (last 1).mpr (fun _ => by decide)⟩
  · intro h
    exact Nat.lt_irrefl 0 ((last 0).mp (h.2 (0 : Fin 2)) second)

-- The theorem applies to an adaptive query at the second port. The
-- initial wire, message table and service state are all arbitrary.
private def adaptive (x y : ByteArray) : OracleComp playerSpec (Fin 2) := do
  let b ← liftM (playerSpec.query ⟨one x, rfl⟩)
  liftM (playerSpec.query ⟨two (if b.val = 0 then x else y), rfl⟩)

example (x y : ByteArray) (said : List (Val I.carrier)) (sent : List (Sent I))
    (state : (Ideal.together shared.model.ideals).State) :
    (simulateQ (shared.model.world.narrow shared.model.asked_provided).handler (adaptive x y)).run
        (shared.model.state said sent state) =
      (fun r => (r.1, shared.model.state said sent r.2.2)) <$>
        (simulateQ (sampling.samples.or (Ideal.together shared.model.ideals)).handler
          (adaptive x y)).run ((), state) :=
  Assembly.player_run (a := shared) (by decide +kernel) _ _ _ _

-- Without validation, a service claiming the wire can put sends
-- on the player's interface. The wire then receives the public call.
private def collision : Ideal.Port I [Core.send.key] Unit Unit where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, _⟩, inside⟩ := op
    have same := declaration_of_key Core.send d ns ts admitted rfl inside
    subst d
    exact ⟨(), rfl⟩

private def invalid : Assembly whole :=
  ⟨library, sampling, [.oracle cache charge [{ direct with operation := Core.send.key }] collision]⟩

example : invalid.valid = false := by decide +kernel

private def say (bit : Bool) : Operation I := ⟨Core.send, [], [.bool], rfl, (bit, ())⟩

example (bit : Bool) :
    ((invalid.model.world.narrow invalid.model.asked_provided).handler
      ⟨say bit, rfl⟩).run invalid.model.world.initial =
    pure ((), invalid.model.state [.bool bit] [] (Ideal.together invalid.model.ideals).initial) :=
  by kernel_rfl

end QuodLibraryTests.Hash.Replies
