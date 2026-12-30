module

public import Demonstrandum.Theory.Opening.PrivateHandlers
import Demonstrandum.Theory.Route.Draws

/-!
# Budgets and advantages of the two reductions with private caches

Rules over the first of two primitives are extended to the sum of the primitives by the first side
of the log (`leftLog`, in `Composition`), and the game of the extension is counted at the joined
classes (`twoClasses`, in `Opening.Composition`). A player of that game, translated by
`LeftPrimitive.handler` (in `Opening.PrivateHandlers`) from an empty cache (`translated`, in
`Route.Carried`), is a player of the game of the rules over the first primitive, counted at the
classes of that primitive. It is within each budget that the player is within
(`LeftPrimitive.within`), and its advantage is the player's (`LeftPrimitive.advantage`).

The budget holds since the handler asks one query of the services over the first primitive for each
draw, query of the first primitive and declaration of the player, and answers a query of the second
primitive by its own draws, which no class counts. The advantage is `advantage_trimmed` (in
`Opening.Trim`) at `LeftPrimitive.steps` (in `Opening.PrivateHandlers`) and `LeftPrimitive.checks`
(in `Opening.SumOracle`). `RightPrimitive.within` and `RightPrimitive.advantage` are the same for
rules over the second primitive, extended by `rightLog`.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {κ : Type} {other : OracleSpec.{0, 0} κ}
variable [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]
variable [DecidableEq Label] [∀ l, DecidableEq (Com l)]

namespace LeftPrimitive

variable (P : Rules prim Com Payload Position Reply Evidence)

/-- The player translated by `LeftPrimitive.handler` is within each budget at the game over the
first primitive that the player is within at the game of the extension. -/
theorem within (tariff : Label → Nat) (count work : Nat)
    (a : List (Key × (ι → Bool))) (b : List (Key × (κ → Bool)))
    (budget : Budget) (player)
    (held : ((P.extend (prim + other) leftLog).game tariff count work
      (prim + other).randomOracle ∅ (twoClasses a b)).within budget player) :
    (P.game tariff count work prim.randomOracle ∅ a).within budget
      (translated (handler Com) ∅ player) := by
  unfold Rules.game at *
  intro input entry member
  simp only [translated, StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  simp only [gameClasses] at member
  rcases List.mem_cons.mp member with rfl | member
  · refine (held input _ List.mem_cons_self).simulateQ_run_StateT_of_step ?_ _
    rintro (n | (t | t) | root) cache
    · simp [Services, handler]
    · simp [Services, handler]
    · simp only [handler, StateT.run_mk]
      exact isQueryBoundP_liftComp_left _ (by simp) _
    · simp [Services, handler]
  · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    have large : (e.1, Sum.elim e.2 (fun _ => false)) ∈ twoClasses a b :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, inside, rfl⟩))
    refine (held input (e.1, _) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_, large, rfl⟩))).simulateQ_run_StateT_of_step ?_ _
    rintro (n | (t | t) | root) cache
    · simp [Services, handler]
    · by_cases h : e.2 t <;> simp [Services, handler, h]
    · simp only [handler, StateT.run_mk]
      exact isQueryBoundP_liftComp_left _ (by simp) _
    · simp [Services, handler]

/-- The player translated by `LeftPrimitive.handler` has at the game over the first primitive the
advantage of the player at the game of the extension. -/
theorem advantage (tariff : Label → Nat) (count work : Nat)
    (a : List (Key × (ι → Bool))) (b : List (Key × (κ → Bool)))
    (player : Unit → OracleComp (Services (prim + other) Com)
      (List (Assertion Com Position Reply Evidence))) :
    ((P.extend (prim + other) leftLog).game tariff count work
        (prim + other).randomOracle ∅ (twoClasses a b)).advantage player =
      (P.game tariff count work prim.randomOracle ∅ a).advantage
        (translated (handler Com) ∅ player) :=
  advantage_trimmed leftLog P QueryCache.fst tariff count work QueryCache.snd
    (handler Com) rfl rfl steps checks a (twoClasses a b) player

end LeftPrimitive

namespace RightPrimitive

variable (P : Rules other Com Payload Position Reply Evidence)

/-- The player translated by `RightPrimitive.handler` is within each budget at the game over the
second primitive that the player is within at the game of the extension. -/
theorem within (tariff : Label → Nat) (count work : Nat)
    (a : List (Key × (ι → Bool))) (b : List (Key × (κ → Bool)))
    (budget : Budget) (player)
    (held : ((P.extend (prim + other) rightLog).game tariff count work
      (prim + other).randomOracle ∅ (twoClasses a b)).within budget player) :
    (P.game tariff count work other.randomOracle ∅ b).within budget
      (translated (handler Com) ∅ player) := by
  unfold Rules.game at *
  intro input entry member
  simp only [translated, StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  simp only [gameClasses] at member
  rcases List.mem_cons.mp member with rfl | member
  · refine (held input _ List.mem_cons_self).simulateQ_run_StateT_of_step ?_ _
    rintro (n | (t | t) | root) cache
    · simp [Services, handler]
    · simp only [handler, StateT.run_mk]
      exact isQueryBoundP_liftComp_left _ (by simp) _
    · simp [Services, handler]
    · simp [Services, handler]
  · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    have large : (e.1, Sum.elim (fun _ => false) e.2) ∈ twoClasses a b :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e, inside, rfl⟩))
    refine (held input (e.1, _) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_, large, rfl⟩))).simulateQ_run_StateT_of_step ?_ _
    rintro (n | (t | t) | root) cache
    · simp [Services, handler]
    · simp only [handler, StateT.run_mk]
      exact isQueryBoundP_liftComp_left _ (by simp) _
    · by_cases h : e.2 t <;> simp [Services, handler, h]
    · simp [Services, handler]

/-- The player translated by `RightPrimitive.handler` has at the game over the second primitive the
advantage of the player at the game of the extension. -/
theorem advantage (tariff : Label → Nat) (count work : Nat)
    (a : List (Key × (ι → Bool))) (b : List (Key × (κ → Bool)))
    (player : Unit → OracleComp (Services (prim + other) Com)
      (List (Assertion Com Position Reply Evidence))) :
    ((P.extend (prim + other) rightLog).game tariff count work
        (prim + other).randomOracle ∅ (twoClasses a b)).advantage player =
      (P.game tariff count work other.randomOracle ∅ b).advantage
        (translated (handler Com) ∅ player) :=
  advantage_trimmed rightLog P QueryCache.snd tariff count work QueryCache.fst
    (handler Com) rfl rfl steps checks b (twoClasses a b) player

end RightPrimitive

end

end Demonstrandum.Opening
