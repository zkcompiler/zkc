module

public import Demonstrandum.Theory.Opening.Games

/-!
# Rules with no commitment

Rules whose commitments have an empty type at every label are broken at no log and no list of
occurrences (`Rules.not_broken_of_isEmpty`): both ways of breaking the rules name a commitment.
Their referee returns false alone at every state and list (`Rules.referee_of_isEmpty`),
whatever their check does, and their game is bounded by zero at every tariff, count, work, world, start and list
of classes (`Rules.game_bounded_of_isEmpty`).

A table of services has such rules at the labels that no service serves; in a sum of rules they
are the side that adds nothing to the bound.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Label : Type}
  {Position Reply Com Payload Evidence : Label → Type}

variable [DecidableEq Label] [∀ l, DecidableEq (Com l)] [∀ l, IsEmpty (Com l)]
  (P : Rules prim Com Payload Position Reply Evidence)

/-- Rules whose commitments have an empty type are broken at no log and no list of occurrences. -/
theorem Rules.not_broken_of_isEmpty (seen : Seen prim Label Com)
    (accepted : List (Assertion Com Position Reply Evidence)) : ¬P.Broken seen accepted := by
  rintro (⟨_, root, _⟩ | ⟨_, root, _⟩) <;> exact isEmptyElim root

/-- **The referee of rules with no commitment never returns true**, at every state and list,
whatever the check does. -/
theorem Rules.referee_of_isEmpty (tariff : Label → Nat) (count work : Nat)
    (world : QueryImpl prim (StateT τ ProbComp))
    (state : CommitmentPackage.Trace τ prim Label Com)
    (items : List (Assertion Com Position Reply Evidence)) :
    ∀ won ∈ support (P.referee tariff count work world state items), won = false := by
  intro won member
  unfold Rules.referee at member
  split at member
  · simp only [P.not_broken_of_isEmpty, decide_false] at member
    simp only [support_map, Set.mem_image] at member
    exact member.choose_spec.2.symm
  · simpa using member

/-- **The game of rules with no commitment is bounded by zero.** -/
theorem Rules.game_bounded_of_isEmpty (tariff : Label → Nat) (count work : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) :
    (P.game tariff count work world start classes).bounded fun _ => 0 := by
  intro budget player _
  simp only [Rules.game]
  refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun won member => ?_)
  obtain ⟨played, _, last⟩ := (mem_support_bind_iff _ _ _).mp member
  simp [P.referee_of_isEmpty tariff count work world played.2 played.1 won last]

end

end Demonstrandum.Opening
