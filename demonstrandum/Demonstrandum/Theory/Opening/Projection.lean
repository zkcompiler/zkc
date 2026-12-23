module

public import Demonstrandum.Theory.Opening.Composition

/-!
# Projections of declared roots and of the provider's game

A projection (`Projection`) of roots at one type of labels to roots at another is a partial map
(`Projection.keep`) with an embedding back (`Projection.embed`): a root is kept as another
exactly where it is the embedding of the other. `leftRoots` and `rightRoots` are the projections
of roots at a sum of labels to each side.

A projection maps the roots seen with their logs (`Seen`, in `Theory.Commitment`) by keeping
each kept root with its log (`Projection.project`), and a state of the game by projecting its
roots (`Projection.trace`). A root is seen with the log at its first declaration, and a lookup
finds that entry, so the projected log of a root is the log of its embedding
(`Projection.lookup`, `Projection.logOf`). Noting roots and then projecting is projecting and
then noting the kept roots (`Projection.note`).

The handler of a projection (`Projection.handler`) passes draws and queries of the primitive
through, and declares a root as its kept image or not at all. A run under the handler from the
projected state is the run itself with its state projected (`Projection.run_step`,
`Projection.run`). At a selection of assertions, the projected player (`Projection.play`) runs
the player under the handler and keeps the selected assertions of its output. Where the player
is within a budget at the game of the first rules (`Rules.game`, in `Opening.Games`), the
projected player is within it at the game of the second (`Projection.within`). Its advantage
there is the probability that the second referee wins at the projected state and the selected
assertions, after the player's own run (`Projection.advantage`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable {L R : Type} {C : L → Type} {D : R → Type}

/-- A partial inverse on roots with their labels. -/
structure Projection (C : L → Type) (D : R → Type) where
  keep : ((l : L) × C l) → Option ((r : R) × D r)
  embed : ((r : R) × D r) → ((l : L) × C l)
  kept : ∀ x y, keep x = some y ↔ x = embed y

/-- The projection of roots at a sum of labels to the left side. -/
def leftRoots (C : L → Type) (D : R → Type) : Projection (Sum.elim C D) C where
  keep
    | ⟨.inl l, c⟩ => some ⟨l, c⟩
    | ⟨.inr _, _⟩ => none
  embed x := ⟨.inl x.1, x.2⟩
  kept := by
    rintro ⟨l | r, c⟩ ⟨k, d⟩
    · constructor
      · intro h
        cases h
        rfl
      · intro h
        cases h
        rfl
    · exact ⟨nofun, nofun⟩

/-- The projection of roots at a sum of labels to the right side. -/
def rightRoots (C : L → Type) (D : R → Type) : Projection (Sum.elim C D) D where
  keep
    | ⟨.inl _, _⟩ => none
    | ⟨.inr r, d⟩ => some ⟨r, d⟩
  embed x := ⟨.inr x.1, x.2⟩
  kept := by
    rintro ⟨l | r, c⟩ ⟨k, d⟩
    · exact ⟨nofun, nofun⟩
    · constructor
      · intro h
        cases h
        rfl
      · intro h
        cases h
        rfl

namespace Projection

variable (p : Projection C D)

/-- The roots seen that the projection keeps, each as its image with its log. -/
def project (seen : Seen prim L C) : Seen prim R D :=
  seen.filterMap fun entry => (p.keep entry.1).map fun root => (root, entry.2)

/-- A state of the game with its roots seen projected; the cache and the log stay. -/
def trace (st : CommitmentPackage.Trace τ prim L C) : CommitmentPackage.Trace τ prim R D :=
  (st.1, st.2.1, p.project st.2.2)

variable [DecidableEq L] [DecidableEq R] [∀ l, DecidableEq (C l)] [∀ r, DecidableEq (D r)]

/-- A lookup in the projected list is the lookup of the embedding. -/
theorem lookup (seen : Seen prim L C) (x : (r : R) × D r) :
    (p.project seen).lookup x = seen.lookup (p.embed x) := by
  induction seen with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨root, log⟩ := entry
    by_cases same : p.embed x = root
    · have h := (p.kept root x).mpr same.symm
      simp [project, List.lookup, h, same]
    have ne := beq_eq_false_iff_ne.mpr same
    rcases kept : p.keep root with _ | y
    · simpa [project, List.lookup, kept, ne] using ih
    · have distinct : x ≠ y := by
        intro eq
        subst eq
        exact same ((p.kept _ _).mp kept).symm
      simpa [project, List.lookup, kept, ne, beq_eq_false_iff_ne.mpr distinct] using ih

/-- The projected log of a root is the log of its embedding. -/
theorem logOf (seen : Seen prim L C) (x : (r : R) × D r) :
    (p.project seen).logOf x = seen.logOf (p.embed x) := by
  rw [Seen.logOf, p.lookup, Seen.logOf]

/-- Noting roots and then projecting is projecting and then noting the kept roots. -/
theorem note (seen : Seen prim L C) (log : QueryLog prim) (more : Handles L C) :
    p.project (seen.note log more) = (p.project seen).note log (more.filterMap p.keep) := by
  induction more generalizing seen with
  | nil => rfl
  | cons x rest ih =>
    rw [Seen.note, ih, List.filterMap_cons]
    cases kept : p.keep x with
    | none =>
      split <;> simp [project, kept]
    | some y =>
      simp only [Seen.note, p.lookup, ← (p.kept _ _).mp kept]
      split <;> simp [project, kept]

variable (world : QueryImpl prim (StateT τ ProbComp))

/-- The handler of a projection: draws and queries of the primitive pass through, and a root is
declared as its kept image or not at all. -/
def handler : QueryImpl (Services prim C) (OracleComp (Services prim D)) :=
  ⟨fun
    | .inl q => liftM ((Services prim D).query (.inl q))
    | .inr (.inl q) => liftM ((Services prim D).query (.inr (.inl q)))
    | .inr (.inr x) =>
      match p.keep x with
      | some y => liftM ((Services prim D).query (.inr (.inr y)))
      | none => pure ()⟩

/-- A step under the handler from the projected state is the step itself with its state
projected. -/
theorem run_step (q : ℕ ⊕ (ι ⊕ ((l : L) × C l))) (st : CommitmentPackage.Trace τ prim L C) :
    (simulateQ (CommitmentPackage.extractionWorld world) (p.handler q)).run (p.trace st) =
      (fun z => (z.1, p.trace z.2)) <$> (CommitmentPackage.extractionWorld world q).run st := by
  rcases q with q | q | x
  · simp only [handler, simulateQ_spec_query]
    change (fun v => (v, p.trace st)) <$> (liftM (unifSpec.query q) : ProbComp _) =
      _ <$> ((fun v => (v, st)) <$> (liftM (unifSpec.query q) : ProbComp _))
    rw [Functor.map_map]
  · simp only [handler, simulateQ_spec_query, CommitmentPackage.extractionWorld,
      CommitmentPackage.logged, StateT.run_mk, map_bind, map_pure]
    rfl
  · simp only [handler]
    change _ = _ <$> (pure ((), (st.1, st.2.1, st.2.2.note st.2.1 [x])) : ProbComp _)
    rw [map_pure]
    simp only [trace, p.note, List.filterMap_cons]
    cases p.keep x with
    | none => simp [Seen.note]
    | some y =>
      rw [simulateQ_spec_query]
      rfl

/-- A run under the handler from the projected state is the run itself with its state projected.
-/
theorem run {α : Type} (c : OracleComp (Services prim C) α)
    (st : CommitmentPackage.Trace τ prim L C) :
    (simulateQ (CommitmentPackage.extractionWorld world) (simulateQ p.handler c)).run (p.trace st) =
      (fun z => (z.1, p.trace z.2)) <$>
        (simulateQ (CommitmentPackage.extractionWorld world) c).run st := by
  induction c using OracleComp.inductionOn generalizing st with
  | pure v => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, p.run_step,
      bind_map_left, ih, map_bind]

variable {Y I V E : L → Type} {Z J W F : R → Type}
  (a : Rules prim C Y I V E) (b : Rules prim D Z J W F)
  (f : L → Nat) (g : R → Nat) (count work : Nat) (start : τ)
  (classes : List (Key × (ι → Bool)))
  (select : Assertion C I V E → Option (Assertion D J W F))

/-- The projected player: the player under the handler, with the selected assertions of its
output. -/
def play (player : Unit → OracleComp (Services prim C) (List (Assertion C I V E))) :
    Unit → OracleComp (Services prim D) (List (Assertion D J W F)) :=
  fun input => (List.filterMap select) <$> simulateQ p.handler (player input)

/-- The projected player is within every budget that the player is within. -/
theorem within (budget : Budget) (player)
    (held : (a.game f count work world start classes).within budget player) :
    (b.game g count work world start classes).within budget (p.play select player) := by
  unfold Rules.game at *
  intro input entry member
  unfold play
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  simp only [gameClasses] at member
  rcases List.mem_cons.mp member with rfl | member
  · refine (held input _ List.mem_cons_self).simulateQ_of_step ?_ ?_
    all_goals rintro (q | q | x) h <;> simp [handler, Services] at h ⊢
    cases p.keep x <;> simp
  · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    refine (held input (e.1, _) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨e, inside, rfl⟩))).simulateQ_of_step ?_ ?_
    all_goals
      rintro (q | q | x) h <;> simp [handler, Services] at h ⊢
      all_goals first | exact h | cases p.keep x <;> simp

/-- The advantage of the projected player is the probability that the second referee wins at the
projected state and the selected assertions, after the player's own run. -/
theorem advantage (player : Unit → OracleComp (Services prim C) (List (Assertion C I V E))) :
    (b.game g count work world start classes).advantage (p.play select player) =
      Pr{let won ← (simulateQ (CommitmentPackage.extractionWorld world) (player ())).run
          (start, [], []) >>= fun z =>
        b.referee g count work world (p.trace z.2) (z.1.filterMap select)}[won = true] := by
  simp only [Rules.game, play, simulateQ_map, StateT.run_map, bind_map_left]
  have projected : (start, ([] : QueryLog prim), ([] : Seen prim R D)) =
      p.trace (start, [], []) := rfl
  rw [projected, p.run, bind_map_left]

end Projection

end

end Demonstrandum.Opening
