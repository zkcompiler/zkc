module

public import QuodLibrary.Commitment.Interfaces
public import Demonstrandum.Theory.Opening.Projection
public import Demonstrandum.Theory.Opening.Acceptance

/-!
# A presentation keeps the separate condition, the honest opening and the bound

A presentation (`Presentation`, in `Commitment.Interfaces`) of rules at other types keeps three
things. **The rules at the other types are separate where the rules are**
(`Presentation.separate`), since their check passes exactly where the rules' check of the images
passes (`Presentation.pass`). **Their honest opening passes where that of the rules passes**
(`Presentation.opens`), since the honest assertion of the rules at the images is the image of the
honest assertion (`Presentation.issue_eq`). **A bound of the commitment's game is a bound of it at
the other types**, with no loss (`Presentation.game`).

A declared commitment goes to its image (`Presentation.declaration`), the commitments seen to their
images with their logs (`Presentation.history`), and a state of the game to the state at the images
(`Presentation.trace`). A lookup of an image in the history is the lookup of the commitment
(`Presentation.lookup`), and noting commitments and then taking images is taking images and then
noting the images (`Presentation.note`). The handler of a presentation (`Presentation.handler`)
passes draws and queries of the primitive through and declares a commitment as its image; a run
under it from the state at the images is the run itself with its state at the images
(`Presentation.run_step`, `Presentation.run`).

The player at the rules (`Presentation.play`) is the player under the handler, with the images of
its assertions. It is within every budget that the player is within at the game at the other types
(`Presentation.within`), and its advantage is the probability that the rules' referee wins at the
state and the assertions at the images (`Presentation.advantage`). A break of the rules at the other
types is a break of the rules at the images (`Presentation.broken`), also at the assertions that a
report accepts, taken back to the other types (`Presentation.returned`, `Presentation.reported`). So
the referee at the other types wins no more often than the rules' referee at the images
(`Presentation.referee_le`).

SKELETON: real.
-/

@[expose] public section

/-! ## Declarations, commitments seen, the handler and the player at the images -/

namespace QuodLibrary.Commitment.Presentation

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {L M : Type}
  {C Y N R E : L → Type} {C' Y' N' R' E' : M → Type}
  {P : Rules prim C' Y' N' R' E'} {read : ∀ l, Y l → N l → R l}
  (across : Presentation (C := C) (E := E) P read)

/-- A declared commitment, with its label, at its image: the image of the label and of the
commitment. -/
def declaration (x : (l : L) × C l) : (m : M) × C' m :=
  ⟨across.label x.1, across.com _ x.2⟩

/-- The commitments seen, each at the image of its declaration, with its log. -/
def history (seen : Seen prim L C) : Seen prim M C' :=
  seen.map fun x => (across.declaration x.1, x.2)

/-- A state of the game with its commitments seen at their images. -/
def trace (st : CommitmentPackage.Trace τ prim L C) : CommitmentPackage.Trace τ prim M C' :=
  (st.1, st.2.1, across.history st.2.2)

variable [DecidableEq L] [DecidableEq M] [∀ l, DecidableEq (C l)] [∀ m, DecidableEq (C' m)]

/-- A lookup of the image of a declaration in the history at the images is the lookup of the
declaration. -/
theorem lookup (seen : Seen prim L C) (x : (l : L) × C l) :
    (across.history seen).lookup (across.declaration x) = seen.lookup x := by
  induction seen with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨y, log⟩ := e
    by_cases eq : x = y
    · subst y; simp [history, List.lookup]
    have ne : across.declaration x ≠ across.declaration y := fun h => eq (across.apart h)
    simpa only [history, List.map_cons, List.lookup, beq_eq_false_iff_ne.mpr eq,
      beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ↓reduceIte] using ih

/-- Noting commitments and then taking images is taking images and then noting the images of the
commitments. -/
theorem note (seen : Seen prim L C) (log : QueryLog prim) (more : Handles L C) :
    across.history (seen.note log more) =
      (across.history seen).note log (more.map across.declaration) := by
  induction more generalizing seen with
  | nil => rfl
  | cons x rest ih =>
    rw [Seen.note, ih, List.map_cons, Seen.note, lookup]
    split <;> simp [history]

variable (world : QueryImpl prim (StateT τ ProbComp))

/-- The handler of a presentation: draws and queries of the primitive pass through, and a commitment
is declared as its image. -/
def handler : QueryImpl (Services prim C) (OracleComp (Services prim C')) :=
  ⟨fun
    | .inl q => liftM ((Services prim C').query (.inl q))
    | .inr (.inl q) => liftM ((Services prim C').query (.inr (.inl q)))
    | .inr (.inr x) => liftM ((Services prim C').query (.inr (.inr (across.declaration x))))⟩

/-- A step under the handler from the state at the images is the step itself with its state at the
images. -/
theorem run_step (q : ℕ ⊕ (ι ⊕ ((l : L) × C l))) (st : CommitmentPackage.Trace τ prim L C) :
    (simulateQ (CommitmentPackage.extractionWorld world) (across.handler q)).run (across.trace st) =
      (fun z => (z.1,
        across.trace z.2)) <$> (CommitmentPackage.extractionWorld world q).run st := by
  rcases q with q | q | x
  · simp only [handler, simulateQ_spec_query]
    change (fun v => (v, across.trace st)) <$> (liftM (unifSpec.query q) : ProbComp _) =
      _ <$> ((fun v => (v, st)) <$> (liftM (unifSpec.query q) : ProbComp _))
    rw [Functor.map_map]
  · simp only [handler, simulateQ_spec_query, CommitmentPackage.extractionWorld,
      CommitmentPackage.logged, StateT.run_mk, map_bind, map_pure]
    rfl
  · simp only [handler, simulateQ_spec_query]
    change _ = _ <$> (pure ((), (st.1, st.2.1, st.2.2.note st.2.1 [x])) : ProbComp _)
    rw [map_pure]
    simp only [trace, note, List.map_cons, List.map_nil]
    rfl

/-- A run under the handler from the state at the images is the run itself with its state at the
images. -/
theorem run {α : Type} (c : OracleComp (Services prim C) α)
    (st : CommitmentPackage.Trace τ prim L C) :
    (simulateQ (CommitmentPackage.extractionWorld world) (simulateQ across.handler c)).run
        (across.trace st) =
      (fun z => (z.1, across.trace z.2)) <$>
        (simulateQ (CommitmentPackage.extractionWorld world) c).run st := by
  induction c using OracleComp.inductionOn generalizing st with
  | pure v => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, across.run_step,
      bind_map_left, ih, map_bind]

variable (tariff : M → Nat) (count work : Nat) (start : τ)
  (classes : List (Key × (ι → Bool)))

/-- The player at the rules: the player under the handler, with the images of its assertions. -/
def play (player : Unit → OracleComp (Services prim C) (List (Assertion C N R E))) :
    Unit → OracleComp (Services prim C') (List (Assertion C' N' R' E')) :=
  fun input => List.map across.item <$> simulateQ across.handler (player input)

/-- The player at the rules is within every budget that the player is within at the game at the
other types, at the tariff of each label's image. -/
theorem within (budget : Budget) (player)
    (held : (across.rules.game (tariff ∘ across.label) count work world start classes).within
      budget player) :
    (P.game tariff count work world start classes).within budget (across.play player) := by
  unfold Rules.game at *
  intro input entry member
  unfold play
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  simp only [gameClasses] at member
  rcases List.mem_cons.mp member with rfl | member
  · refine (held input _ List.mem_cons_self).simulateQ_of_step ?_ ?_
    all_goals rintro (q | q | x) h <;> simp [handler, Services] at h ⊢
  · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    refine (held input (e.1, _) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨e, inside, rfl⟩))).simulateQ_of_step ?_ ?_
    all_goals rintro (q | q | x) h <;> simp [handler, Services] at h ⊢
    assumption

/-- The advantage of the player at the rules is the probability that the rules' referee wins at the
state at the images and the images of the assertions, after the player's own run. -/
theorem advantage (player : Unit → OracleComp (Services prim C) (List (Assertion C N R E))) :
    (P.game tariff count work world start classes).advantage (across.play player) =
      Pr{let won ← (simulateQ (CommitmentPackage.extractionWorld world) (player ())).run
          (start, [], []) >>= fun z =>
        P.referee tariff count work world (across.trace z.2) (z.1.map across.item)}[won = true] :=
          by
  simp only [Rules.game, play, simulateQ_map, StateT.run_map, bind_map_left]
  have projected : (start, ([] : QueryLog prim), ([] : Seen prim M C')) =
      across.trace (start, [], []) := rfl
  rw [projected, across.run, bind_map_left]

end QuodLibrary.Commitment.Presentation

/-! ## A bound of the game is a bound of it at the other types, at the same counts -/

namespace QuodLibrary.Commitment.Presentation

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {L M : Type}
  {C Y N R E : L → Type} {C' Y' N' R' E' : M → Type}
  {P : Rules prim C' Y' N' R' E'} {read : ∀ l, Y l → N l → R l}
  (across : Presentation (C := C) (E := E) P read)


/-- A reply other than the read of a payload taken back, at a position, has an image other than the
rules' read of the payload at the image of the position. -/
theorem disagree {l : L} {pos : N l} {value : R l} {other : Y' (across.label l)}
    (h : value ≠ read l (across.back l other) pos) :
    across.reply l value ≠ P.read (across.label l) other (across.position l pos) := by
  rw [← across.reads]
  exact fun eq => h (across.replies l eq)

open Classical in
/-- A report of the rules as a report at the other types: a pass is a pass, and a failure verifies
the assertions whose images it verifies. -/
noncomputable def returned (items : List (Assertion C N R E)) :
    Report (Assertion C' N' R' E') → Report (Assertion C N R E)
  | .pass => .pass
  | .fail verified => .fail (items.filter fun a => decide (across.item a ∈ verified))

variable [DecidableEq L] [DecidableEq M] [∀ l, DecidableEq (C l)] [∀ m, DecidableEq (C' m)]

/-- Where the rules at the other types are broken at the commitments seen and a list, the rules are
broken at the history at the images and at every list that holds the image of each assertion of the
list. -/
theorem broken {seen : Seen prim L C} {items : List (Assertion C N R E)}
    {credited : List (Assertion C' N' R' E')}
    (included : ∀ a ∈ items, across.item a ∈ credited) (bad : across.rules.Broken seen items) :
    P.Broken (across.history seen) credited := by
  rcases bad with ⟨l,c,p,r,e,inItems,ext,mode,neq⟩ | ⟨l,c,mode,used,none⟩
  · left
    refine ⟨_,_,_,_,_,included _ inItems,?_⟩
    simp only [rules] at mode
    cases h : P.holding (across.label l) with
    | binds => rw [h] at mode; contradiction
    | extracts other =>
      rw [h] at mode
      cases mode
      refine ⟨other,rfl,?_⟩
      have eq : (across.history seen).logOf (across.declaration ⟨l,c⟩) =
          seen.logOf ⟨l,c⟩ := by rw [Seen.logOf, Seen.logOf, lookup]
      apply across.disagree
      change r ≠ read l (across.back l (other (across.com l c)
        ((across.history seen).logOf (across.declaration ⟨l,c⟩)))) p
      rw [eq]
      exact neq
  · right
    refine ⟨across.label l, across.com l c, ?_, ?_, ?_⟩
    · simp only [rules] at mode
      cases h : P.holding (across.label l) <;> rw [h] at mode
      contradiction
    · obtain ⟨p,r,e,inside⟩ := used
      exact ⟨_,_,_,included _ inside⟩
    · intro other
      obtain ⟨p,r,e,inside,neq⟩ := none (across.back l other)
      exact ⟨_,_,_,included _ inside,across.disagree neq⟩

open Classical in
/-- Where the rules at the other types are broken at the assertions that the returned report
(`returned`) accepts, with the commitments of the assertions noted, the rules are broken at the
images that the report accepts, with the commitments of the images noted at the history at the
images. -/
theorem reported (seen : Seen prim L C) (log : QueryLog prim)
    (items : List (Assertion C N R E)) (report : Report (Assertion C' N' R' E'))
    (bad : across.rules.Broken (seen.note log (roots items)) (Report.accepted items
      (across.returned items report))) :
    P.Broken ((across.history seen).note log (roots (items.map across.item)))
      (Report.accepted (items.map across.item) report) := by
  have eq : roots (items.map across.item) = (roots items).map across.declaration := by
    simp only [roots, List.map_map]
    rfl
  rw [eq, ← note]
  apply across.broken _ bad
  cases report with
  | pass => exact fun _ h => List.mem_map_of_mem h
  | fail verified =>
    intro a h
    simp only [returned, Report.accepted, List.mem_filter, decide_eq_true_eq] at h
    exact h.2

/-- The referee of the rules at the other types, at the tariff of each label's image, wins no more
often than the rules' referee at the state at the images and the images of the assertions. -/
theorem referee_le (tariff : M → Nat) (count work : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (st : CommitmentPackage.Trace τ prim L C)
    (items : List (Assertion C N R E)) :
    Pr{let won ← across.rules.referee (tariff ∘ across.label) count work world st items}[won =
      true] ≤
      Pr{let won ← P.referee tariff count work world (across.trace st) (items.map
        across.item)}[won = true] := by
  classical
  have eq : Opening.cost tariff (items.map across.item) = Opening.cost (tariff ∘ across.label)
    items := by
    simp only [Opening.cost, List.map_map]
    rfl
  simp only [Rules.referee, List.length_map, eq]
  split
  · simp only [rules, trace, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
    exact prEvent_mono _ _ _ fun z h => decide_eq_true <|
      across.reported st.2.2 st.2.1 items z.1 (of_decide_eq_true h)
  · exact le_rfl

/-- **A bound of the commitment's game is a bound of it at the other types**, with no loss: every
error that bounds the game of the rules bounds the game of the rules at the other types, at the
tariff of each label's image. A declared commitment is asked as its image. -/
theorem game (tariff : M → Nat) (count work : Nat) (world : QueryImpl prim (StateT τ ProbComp))
    (start : τ) (classes : List (Key × (ι → Bool))) (error : Budget → ENNReal)
    (bounded : (P.game tariff count work world start classes).bounded error) :
    (across.rules.game (fun l => tariff (across.label l)) count work world start
      classes).bounded error := by
  intro budget player held
  refine le_trans ?_ (bounded budget _ (across.within world tariff count work start classes
    budget player held))
  refine le_of_le_of_eq ?_ (across.advantage world tariff count work start classes player).symm
  exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z _ =>
    across.referee_le tariff count work world z.2 z.1

end QuodLibrary.Commitment.Presentation

/-! ## The check and the honest opening at the other types -/

namespace QuodLibrary.Commitment.Presentation

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {L M : Type}
  {C Y N R E : L → Type} {C' Y' N' R' E' : M → Type}
  {P : Rules prim C' Y' N' R' E'} {read : ∀ l, Y l → N l → R l}
  (across : Presentation (C := C) (E := E) P read)

/-- The check of the rules at the other types passes exactly where the rules' check of the images
passes. -/
theorem pass (answers : QueryImpl prim Id) (items : List (Assertion C N R E)) :
    (simulateQ answers (across.rules.check items)).run = .pass ↔
      (simulateQ answers (P.check (items.map across.item))).run = .pass := by
  simp only [rules, simulateQ_map, Id.run_map]
  cases (simulateQ answers (P.check (items.map across.item))).run <;> simp

/-- **The rules at the other types are separate where the rules are**: at every answer of the
primitive, where the rules are separate at a test of assertions, the rules at the other types are
separate at the test of the images. -/
theorem separate (answers : QueryImpl prim Id) (valid : Assertion C' N' R' E' → Prop)
    (separate : Separate P answers valid) :
    Separate across.rules answers fun a => valid (across.item a) := by
  intro items
  rw [pass, separate]
  exact List.forall_mem_map

variable (A : Prover prim C Y N E) (A' : Prover prim C' Y' N' E')
  (payload : ∀ l, Y l → Y' (across.label l)) (kept : ∀ l, A.Kept l → A'.Kept (across.label l))
  (back : ∀ l y, across.back l (payload l y) = y)
  (commit : ∀ (answers : QueryImpl prim Id) l y,
    let made := (simulateQ answers (A.commit l y)).run
    (simulateQ answers (A'.commit _ (payload l y))).run = (across.com l made.1, kept l made.2))
  (present : ∀ (answers : QueryImpl prim Id) l y k place,
    (simulateQ answers (A'.present _ (payload l y) (kept l k) (across.position l place))).run =
      across.evidence l (simulateQ answers (A.present l y k place)).run)

include back commit present in
/-- Where the payload goes back to itself (`back`), the commitment of the image of a payload is the
image of the commitment and of what is kept (`commit`), and the evidence at the image of a position
is the image of the evidence (`present`), the honest assertion of the rules at the image of a
payload and of a position is the image of the honest assertion at the other types. -/
theorem issue_eq (answers : QueryImpl prim Id) l y pos :
    honestAssertion P A' answers _ (payload l y) (across.position l pos) =
      across.item (honestAssertion across.rules A answers l y pos) := by
  simp only [honestAssertion, Prover.save, item, commit, ← across.reads, back]
  rw [present]
  rfl

include back commit present in
/-- **The honest opening at the other types passes where that of the rules passes**: a prover `A` at
the other types opens the rules at the other types where a prover `A'` opens the rules, whose
commitment at the image of a payload (`payload`, taken back to the payload) is the image of `A`'s
commitment and of what `A` keeps (`kept`), and whose evidence at the image of a position is the
image of `A`'s evidence. -/
theorem opens (honest : Opens P A') : Opens across.rules A := by
  intro answers items issued
  rw [pass]
  apply honest
  intro a member
  obtain ⟨b, before, rfl⟩ := List.mem_map.mp member
  obtain ⟨l, y, pos, rfl⟩ := issued b before
  exact ⟨_, _, _, across.issue_eq A A' payload kept back commit present answers l y pos⟩

end QuodLibrary.Commitment.Presentation

end
