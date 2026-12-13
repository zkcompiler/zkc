module

import QuodLibraryTests.Hash.Shared
meta import QuodLibraryTests.Hash.Shared
import DemonstrandumTests.Support.KernelRfl
import Demonstrandum.Bridge.Services

/-!
Two ports, one cache. A reset, an independent service and a projection
that drops both inputs are intentionally different experiments.
-/

namespace QuodLibraryTests.Hash.Replies

open Demonstrandum Quod.Datum OracleSpec OracleComp Shared

example : shared.valid = true ∧ separate.valid = true := by decide +kernel
example : shared.resolve shared.names = some shared.model :=
  Assembly.resolve_iff.mpr ⟨rfl, by decide +kernel, rfl⟩

example (msg : ByteArray) : (paired.project ⟨one msg, rfl⟩).val = msg := by kernel_rfl
example (msg : ByteArray) : (paired.project ⟨two msg, rfl⟩).val = msg := by kernel_rfl

meta def diagonal : List (Nat × Nat) := [(0, 0), (1, 1)]
meta def allPairs : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]

#guard replies shared.model rfl false left left == diagonal
#guard replies shared.model rfl false left right == allPairs
#guard replies shared.model rfl true left left == allPairs
#guard replies separate.model rfl false left left == allPairs
#guard replies (together dropped).model rfl false left right == diagonal

-- The deliberately wrong projection has exactly the same names. A
-- request for those names still resolves to the approved implementation.
example : (together dropped).names = shared.names := rfl

private def observe (m : Model whole) : List (Nat × Nat) :=
  if h : m.asked.contains raw.key = true then replies m h false left right else []

example : shared.resolve (together dropped).names ≠ some (together dropped).model := by
  intro h
  have same := congrArg observe (Assembly.resolve_iff.mp h).2.2
  have bad : observe (together dropped).model = [(0, 0), (1, 1)] := by kernel_rfl
  have good : observe shared.model = [(0, 0), (0, 1), (1, 0), (1, 1)] := by kernel_rfl
  rw [bad, good] at same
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

end QuodLibraryTests.Hash.Replies
