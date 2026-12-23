module

public import Demonstrandum.Theory.Opening.Projection
public import Demonstrandum.Theory.Opening.Tables

/-!
# The provider's game of two rules over one primitive, split by side

At a list of assertions at a sum of labels, the roots of each side are the roots that the side's
projection keeps (`roots_left`, `roots_right`), the cost at a tariff given by side is the sum of
the costs of the two sides (`cost_sum`), and the assertions accepted by the joined report
(`Report.join`, in `Opening.Composition`) are, at each side, those accepted by that side's report
(`separate_verified`, `separate_report`).

A broken claim of the summed rules (`Rules.Broken`, in `Opening.Games`) is a broken claim of one
side at the roots projected to that side (`split_broken`), and so after the roots of a submission
are noted (`split_passed`). So the summed referee over a random oracle wins with probability at most
the sum of the two referees' at the projected states and each side's items (`Rules.sum_referee_le`).
A submission within the count and the work of the whole is within them at each side, and the two
checks, run one after the other at one lazy random oracle, are bounded by their marginals
(`Tables.pair_le`, in `Opening.Tables`), though the first may read cells that the second reads.

`Rules.shared` is the split (`Split`, in `Opening.Composition`) of the game of the summed rules
into the games of the two rules over the same primitive, each from an empty cache. The player of
a side is the projected player (`Projection.play`, in `Opening.Projection`) that keeps that
side's assertions (`takeLeft`, `takeRight`); it keeps the budget by `Projection.within`, and the
advantage of the whole is at most the sum by `Projection.advantage` and `Rules.sum_referee_le`.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {L R : Type} {C Y I V E : L → Type} {D Z J W F : R → Type}
  (left : Rules prim C Y I V E) (right : Rules prim D Z J W F)

variable (items : List (Joined C I V E D J W F))

/-- The roots of the left items are the roots that the left projection keeps. -/
theorem roots_left : roots (items.filterMap takeLeft) =
    (roots items).filterMap (leftRoots C D).keep := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨_ | _, _⟩ <;>
      simp [roots, takeLeft, leftRoots] at ih ⊢ <;> exact ih

/-- The roots of the right items are the roots that the right projection keeps. -/
theorem roots_right : roots (items.filterMap takeRight) =
    (roots items).filterMap (rightRoots C D).keep := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨_ | _, _⟩ <;>
      simp [roots, takeRight, rightRoots] at ih ⊢ <;> exact ih

/-- The cost at a tariff given by side is the sum of the costs of the two sides. -/
theorem cost_sum (f : L → Nat) (g : R → Nat) : cost (Sum.elim f g) items =
    cost f (items.filterMap takeLeft) + cost g (items.filterMap takeRight) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨_ | _, _⟩ <;>
      simp [cost, List.filterMap_cons, takeLeft, takeRight] at ih ⊢ <;> omega

/-- Joining the assertions of two sides and taking each side back gives the assertions of that
side. -/
theorem separate_verified (xs : List (Assertion C I V E)) (ys : List (Assertion D J W F)) :
    let kept : List (Joined C I V E D J W F) := xs.map inLeft ++ ys.map inRight
    kept.filterMap takeLeft = xs ∧ kept.filterMap takeRight = ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons y rest ih =>
      rcases y with ⟨_, _⟩
      simp only [List.map_nil, List.nil_append, List.map_cons,
        List.filterMap_cons, takeLeft, takeRight, inRight, List.cons.injEq, true_and] at ih ⊢
      exact ih
  | cons x rest ih =>
    rcases x with ⟨_, _⟩
    simp only [List.map_cons, List.cons_append,
        List.filterMap_cons, takeLeft, takeRight, inLeft, List.cons.injEq, true_and] at ih ⊢
    exact ih

/-- At each side, the assertions accepted by the joined report (`Report.join`) are those accepted
by that side's report. -/
theorem separate_report (a : Report (Assertion C I V E)) (b : Report (Assertion D J W F)) :
    let kept := (Report.join items a b).accepted items
    kept.filterMap takeLeft = a.accepted (items.filterMap takeLeft) ∧
      kept.filterMap takeRight = b.accepted (items.filterMap takeRight) := by
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  all_goals exact separate_verified _ _

variable [DecidableEq L] [DecidableEq R] [∀ l, DecidableEq (C l)] [∀ r, DecidableEq (D r)]

/-- A broken claim of the summed rules is a broken claim of one side, at the roots projected to
that side. -/
theorem split_broken (seen : Seen prim (L ⊕ R) (Sum.elim C D)) :
    (left.sum right).Broken seen items →
    left.Broken ((leftRoots C D).project seen) (items.filterMap takeLeft) ∨
      right.Broken ((rightRoots C D).project seen) (items.filterMap takeRight) := by
  rintro (⟨l | r, root, pos, val, proof, member, ex, holds, different⟩ |
      ⟨l | r, root, holds, ⟨pos, val, proof, member⟩, impossible⟩)
  · left
    left
    refine ⟨l, root, pos, val, proof, List.mem_filterMap.mpr ⟨_, member, rfl⟩, ex, holds, ?_⟩
    rw [Projection.logOf]
    exact different
  · right
    left
    refine ⟨r, root, pos, val, proof, List.mem_filterMap.mpr ⟨_, member, rfl⟩, ex, holds, ?_⟩
    rw [Projection.logOf]
    exact different
  · left
    right
    refine ⟨l, root, holds, ⟨pos, val, proof, List.mem_filterMap.mpr ⟨_, member, rfl⟩⟩, ?_⟩
    intro payload
    obtain ⟨x, y, z, inside, ne⟩ := impossible payload
    exact ⟨x, y, z, List.mem_filterMap.mpr ⟨_, inside, rfl⟩, ne⟩
  · right
    right
    refine ⟨r, root, holds, ⟨pos, val, proof, List.mem_filterMap.mpr ⟨_, member, rfl⟩⟩, ?_⟩
    intro payload
    obtain ⟨x, y, z, inside, ne⟩ := impossible payload
    exact ⟨x, y, z, List.mem_filterMap.mpr ⟨_, inside, rfl⟩, ne⟩

/-- A broken claim of the summed rules after the roots of the submission are noted, at the
joined report of the two checks, is a broken claim of one side after its roots are noted, at its
own report. -/
theorem split_passed (seen : Seen prim (L ⊕ R) (Sum.elim C D)) (log : QueryLog prim)
    (a : Report (Assertion C I V E)) (b : Report (Assertion D J W F)) :
    (left.sum right).Broken (seen.note log (roots items)) ((Report.join items a b).accepted items) →
    left.Broken (((leftRoots C D).project seen).note log (roots (items.filterMap takeLeft)))
        (a.accepted (items.filterMap takeLeft)) ∨
      right.Broken (((rightRoots C D).project seen).note log (roots (items.filterMap takeRight)))
        (b.accepted (items.filterMap takeRight)) := by
  intro h
  have bad := split_broken left right _ _ h
  rw [(separate_report items a b).1, (separate_report items a b).2,
    Projection.note, Projection.note, ← roots_left, ← roots_right] at bad
  exact bad

variable [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]

/-- The summed referee over a random oracle wins with probability at most the sum of the two
referees', each at its projected state and its side's items. -/
theorem Rules.sum_referee_le (f : L → Nat) (g : R → Nat) (count work : Nat)
    (st : CommitmentPackage.Trace prim.QueryCache prim (L ⊕ R) (Sum.elim C D)) :
    Pr{let won ← (left.sum right).referee (Sum.elim f g) count work prim.randomOracle st
        items}[won = true] ≤
    Pr{let won ← left.referee f count work prim.randomOracle ((leftRoots C D).trace st)
        (items.filterMap takeLeft)}[won = true] +
    Pr{let won ← right.referee g count work prim.randomOracle ((rightRoots C D).trace st)
        (items.filterMap takeRight)}[won = true] := by
  classical
  by_cases fits : items.length ≤ count ∧ cost (Sum.elim f g) items ≤ work
  · have h := cost_sum items f g
    have one : (items.filterMap takeLeft).length ≤ count ∧
        cost f (items.filterMap takeLeft) ≤ work :=
      ⟨(List.length_filterMap_le _ _).trans fits.1, by omega⟩
    have two : (items.filterMap takeRight).length ≤ count ∧
        cost g (items.filterMap takeRight) ≤ work :=
      ⟨(List.length_filterMap_le _ _).trans fits.1, by omega⟩
    simp only [Rules.referee, ite_eq_left fits, ite_eq_left one, ite_eq_left two, Functor.map_map,
      decide_eq_true_eq, Projection.trace]
    refine Tables.pair_le (left.check _) (right.check _) (Report.join items) _ _ _ ?_ _
    intro a b bad
    exact (split_passed left right items st.2.2 st.2.1 a b bad).imp
      (fun h => decide_eq_true h) (fun h => decide_eq_true h)
  · simp [Rules.referee, fits]

/-- Both players forward primitive queries to their own copy of the same game. -/
noncomputable def Rules.shared (f : L → Nat) (g : R → Nat)
    (count work : Nat) (classes : List (Key × (ι → Bool))) :
    Split ((left.sum right).game (Sum.elim f g) count work prim.randomOracle ∅ classes)
      (left.game f count work prim.randomOracle ∅ classes)
      (right.game g count work prim.randomOracle ∅ classes) where
  firstPlayer := (leftRoots C D).play takeLeft
  secondPlayer := (rightRoots C D).play takeRight
  firstWithin := (leftRoots C D).within prim.randomOracle (left.sum right) left
    (Sum.elim f g) f count work ∅ classes takeLeft
  secondWithin := (rightRoots C D).within prim.randomOracle (left.sum right) right
    (Sum.elim f g) g count work ∅ classes takeRight
  le player := by
    change Unit → OracleComp (Services prim (Sum.elim C D))
      (List (Joined C I V E D J W F)) at player
    rw [Projection.advantage, Projection.advantage]
    exact prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun z _ =>
      Rules.sum_referee_le left right z.1 f g count work z.2

end

end Demonstrandum.Opening
