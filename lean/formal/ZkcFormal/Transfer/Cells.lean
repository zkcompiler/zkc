module

public import ZkcFormal.Transfer.Run
public import ZkcFormal.Transfer.FreshKeys

@[expose] public section

/-!
The proof's game. A coin that nobody hears is read from a cell of a table of its own, keyed by
the statement, the view so far, the number of such coins so far, the coin's occurrence and its
law at its operands. The bound of a bad event by a worst-case charge
(`OracleComp.prEvent_randomOracle_le_of_worstCaseCostBound`) asks the bad event to be a
predicate of a key and of the table alone; a coin drawn outside the table that a later heard
coin's doom depends on makes that impossible, and a coin in a cell does not.

The two games give the same distribution of what is returned (`game_eq_cellGame`): each such
cell is asked once at most on any path (`cellGame_fresh`), so it is a fresh draw (`FreshKeys.lean`).
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V}

/-- A law at its operands that the model draws, with its sampler. -/
structure Sampled (draws : LawDraws M) where
  law : V.LawKey
  operands : List V.Ty
  payload : HList M.Val operands
  τ : V.Ty
  draw : ProbComp (M.Val τ)
  has : draws law operands payload τ = some draw

/-- **Codes of the laws**: each law that the model draws is the image of a uniform code under a
function. -/
structure LawCodes (draws : LawDraws M) where
  Code : Sampled draws → Type
  sampleable : ∀ c, SampleableType (Code c)
  read : ∀ c, Code c → M.Val c.τ
  drawn : ∀ c, c.draw = read c <$> ($ᵗ (Code c))

attribute [instance] LawCodes.sampleable

/-- Uniform laws have codes. -/
theorem UniformLaws.codes {draws : LawDraws M} (uniform : UniformLaws draws) :
    Nonempty (LawCodes draws) := by
  choose C inst read drawn using fun c : Sampled draws =>
    uniform c.law c.operands c.payload c.τ c.draw c.has
  exact ⟨⟨C, inst, read, drawn⟩⟩

variable (Ins : Type) (Code : Type) in
/-- **The key of a coin that nobody hears**: the statement, the view so far, the number of such
coins so far, the coin's occurrence, and its law at its operands. -/
structure PKey (draws : LawDraws M) where
  ins : Ins
  view : List (Seen M Code)
  index : ℕ
  at_ : Occurrence
  coin : Sampled draws

noncomputable instance {Ins Code : Type} {draws : LawDraws M} : DecidableEq (PKey Ins Code draws) :=
  Classical.decEq _

variable {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code] {dec : Decoding M Code}
  {draws : LawDraws M}

/-- The cell of such a key: a code of its law. -/
abbrev PCell (codes : LawCodes draws) (key : PKey Ins Code draws) : Type := codes.Code key.coin

/-- The oracles of the proof's game: uniform choices, and one table of both families of cells. -/
abbrev cellSpec (T : KeyedTable M Ins dec) (codes : LawCodes draws) :
    OracleSpec (ℕ ⊕ (T.Key ⊕ PKey Ins Code draws)) :=
  unifSpec + ofFn (Sum.elim T.Cell (PCell (Ins := Ins) (Code := Code) codes))

variable (T : KeyedTable M Ins dec)

/-- **The arms of the proof's game**: a cell of the table as before, and a coin that nobody
hears read from its own cell. -/
noncomputable def cellArms (codes : LawCodes draws) : Arms T (cellSpec T codes) where
  cell key := liftM ((cellSpec T codes).query (.inr (.inl key)))
  coin ins s at_ law operands payload τ :=
    match has : draws law operands payload τ with
    | some draw =>
        (fun c => some (codes.read ⟨law, operands, payload, τ, draw, has⟩ c)) <$>
          liftM ((cellSpec T codes).query
            (.inr (.inr ⟨ins, s.view, s.privates, at_, ⟨law, operands, payload, τ, draw, has⟩⟩)))
    | none => pure none

/-- The adversary's oracles inside the proof's game's. -/
noncomputable def intoCells (codes : LawCodes draws) :
    QueryImpl T.spec (OracleComp (cellSpec T codes)) :=
  ⟨fun
    | .inl n => liftM ((cellSpec T codes).query (.inl n))
    | .inr key => liftM ((cellSpec T codes).query (.inr (.inl key)))⟩

variable {Out : Type}

/-- **The proof's game.** -/
noncomputable def cellGame (codes : LawCodes draws) (verifier : Ins → Program M Out)
    (adversary : OracleComp T.spec (Claim M Ins)) :
    OracleComp (cellSpec T codes) (Ins × Option (Out ⊕ Stop)) :=
  gameOver (cellArms T codes) verifier (simulateQ (intoCells T codes) adversary)

omit [Fintype Code] in
theorem forget_codesAt (codes : LawCodes draws) (key : T.Key) (reach : ℕ) :
    simulateQ (forgetSecond T.Cell (PCell (Ins := Ins) (Code := Code) codes))
        (codesAt (cellArms T codes) key reach) = codesAt (plainArms T draws) key reach := by
  unfold codesAt
  split <;> simp [cellArms, plainArms, forgetSecond]
  rfl

omit [Fintype Code] [Nonempty Code] in
theorem forget_coin (codes : LawCodes draws) (ins : Ins) (s : Feed M Code) (at_ : Occurrence)
    (law : V.LawKey) (operands : List V.Ty) (payload : HList M.Val operands) (τ : V.Ty) :
    simulateQ (forgetSecond T.Cell (PCell (Ins := Ins) (Code := Code) codes))
        ((cellArms T codes).coin ins s at_ law operands payload τ) =
      (plainArms T draws).coin ins s at_ law operands payload τ := by
  simp only [cellArms, plainArms]
  split
  next draw has =>
    have drawn : draw = codes.read ⟨law, operands, payload, τ, draw, has⟩ <$>
        ($ᵗ (codes.Code ⟨law, operands, payload, τ, draw, has⟩)) :=
      codes.drawn ⟨law, operands, payload, τ, draw, has⟩
    simp only [has]
    conv_rhs => rw [drawn]
    rw [simulateQ_map]
    erw [simulateQ_forgetSecond_inr_inr]
    simp
  next has => simp [has]

omit [Fintype Code] in
/-- **Forgetting the second family maps each step of the proof's game to the statement's.** -/
theorem forget_step (codes : LawCodes draws) (ins : Ins) (op : ROp M) (s : Feed M Code) :
    simulateQ (forgetSecond T.Cell (PCell (Ins := Ins) (Code := Code) codes))
        (step (cellArms T codes) ins op s) = step (plainArms T draws) ins op s := by
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> simp [step]
  · (repeat' split) <;> simp
  · rw [forget_coin]
  · rw [forget_codesAt]
    refine bind_congr fun x => ?_
    split <;> simp

omit [Fintype Code] [Nonempty Code] in
theorem forget_intoCells (codes : LawCodes draws) {A : Type} (program : OracleComp T.spec A) :
    simulateQ (forgetSecond T.Cell (PCell (Ins := Ins) (Code := Code) codes))
        (simulateQ (intoCells T codes) program) = program := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' T.spec) _ program,
    simulateQ_id']
  rintro (n | key)
  · exact simulateQ_forgetSecond_inl n
  · exact simulateQ_forgetSecond_inr_inl key

omit [Fintype Code] in
/-- **Forgetting the second family maps the proof's game to the statement's.** -/
theorem forget_cellGame (codes : LawCodes draws) (verifier : Ins → Program M Out)
    (adversary : OracleComp T.spec (Claim M Ins)) :
    simulateQ (forgetSecond T.Cell (PCell (Ins := Ins) (Code := Code) codes))
        (cellGame T codes verifier adversary) = game T draws verifier adversary := by
  simp only [cellGame, game, gameOver, runVerifier, simulateQ_bind, simulateQ_map,
    simulateQ_pure, forget_intoCells,
    simulateQ_runFrom _ (cellArms T codes) (plainArms T draws) _ (forget_step T codes _)]

/-- The keys of the second family that a run from a count of private coins may ask. -/
def keysFrom (n : ℕ) : Set (PKey Ins Code draws) := {key | n ≤ key.index}

omit [Fintype Code] [Nonempty Code] in
/-- **A run of the proof's game asks each cell of the second family once at most**: the index of
its key is the number of private coins so far, which each such coin raises. -/
theorem runFrom_fresh (codes : LawCodes draws) (ins : Ins) {A : Type} (p : Program M A)
    (s : Feed M Code) :
    FreshKeyQueries (secondKey (D := T.Key)) (keysFrom s.privates)
      (runFrom (cellArms T codes) ins p s) := by
  induction p generalizing s with
  | done a => rw [runFrom_done]; exact FreshKeyQueries.pure _ _ _
  | halt why => rw [runFrom_halt]; exact FreshKeyQueries.pure _ _ _
  | call op k ih =>
    rw [runFrom_call]
    have none_fresh : ∀ n : ℕ, FreshKeyQueries (secondKey (D := T.Key)) (keysFrom n)
        (pure none : OracleComp (cellSpec T codes) (Option ((A ⊕ Stop) × Feed M Code))) :=
      fun n => FreshKeyQueries.pure _ _ _
    rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> simp only [step]
    · simpa using ih () s
    · (repeat' split) <;> first | simpa using none_fresh _ | simpa using ih _ _
    · simp only [cellArms]
      split
      next draw has =>
        simp only [Functor.map_map, bind_map_left]
        refine FreshKeyQueries.key_bind rfl (le_refl s.privates) fun c => ?_
        refine freshKeyQueries_mono ?_ (ih _ _)
        intro key le
        refine ⟨Nat.le_of_succ_le le, fun eq => ?_⟩
        have at_index : key.index = s.privates := by rw [Set.mem_singleton_iff.mp eq]
        have : s.privates + 1 ≤ key.index := le
        omega
      next has => simpa using none_fresh _
    · simp only [codesAt]
      split
      · simp only [pure_bind]
        split <;> first | simpa using none_fresh _ | simpa using ih _ _
      · simp only [bind_assoc, bind_map_left]
        refine FreshKeyQueries.query_bind rfl fun cell => ?_
        split <;> first | simpa using none_fresh _ | simpa using ih _ _
    · simpa using none_fresh _
    · simpa using none_fresh _
    · simpa using none_fresh _
    · simpa using ih (0 : ℕ) s
    · simpa using ih () s

omit [Fintype Code] [Nonempty Code] in
/-- The adversary inside the proof's game asks no cell of the second family. -/
theorem intoCells_first (codes : LawCodes draws) {A : Type} (program : OracleComp T.spec A) :
    AllQueriesSatisfy (simulateQ (intoCells T codes) program)
      (secondKey (D := T.Key) (P := PKey Ins Code draws) · = none) := by
  induction program using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q next ih =>
    rw [simulateQ_query_bind]
    rcases q with n | key
    · exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨rfl, ih⟩
    · exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨rfl, ih⟩

omit [Fintype Code] [Nonempty Code] in
/-- **The proof's game asks each cell of the second family once at most.** -/
theorem cellGame_fresh (codes : LawCodes draws) (verifier : Ins → Program M Out)
    (adversary : OracleComp T.spec (Claim M Ins)) :
    FreshKeyQueries (secondKey (D := T.Key)) Set.univ (cellGame T codes verifier adversary) := by
  refine FreshKeyQueries.bind_left (intoCells_first T codes adversary) fun claim => ?_
  refine FreshKeyQueries.bind_right ?_ fun ending => allQueriesSatisfy_pure _ _
  rw [runVerifier, map_eq_bind_pure_comp]
  refine FreshKeyQueries.bind_right ?_ fun r => allQueriesSatisfy_pure _ _
  exact freshKeyQueries_mono (Set.subset_univ _) (runFrom_fresh T codes claim.1 _ _)

/-- What a logged run in the random-oracle model returns is what the model's run returns. -/
theorem fst_fst_map_randomOracleLoggedRun {D A : Type} {R : D → Type} [DecidableEq D]
    [∀ d, SampleableType (R d)] (program : OracleComp (unifSpec + ofFn R) A) :
    (fun z => z.1.1) <$> randomOracleLoggedRun program =
      Prod.fst <$> (simulateQ (ofFn R).romImpl program).run ∅ := by
  rw [← randomOracleLoggedRun_project, Functor.map_map]

/-- **The two games return the same distribution.** -/
theorem returned_game_eq_cellGame (codes : LawCodes draws) (verifier : Ins → Program M Out)
    (adversary : OracleComp T.spec (Claim M Ins)) :
    (fun z => z.1.1) <$> randomOracleLoggedRun (game T draws verifier adversary) =
      (fun z => z.1.1) <$> randomOracleLoggedRun (cellGame T codes verifier adversary) := by
  rw [fst_fst_map_randomOracleLoggedRun, fst_fst_map_randomOracleLoggedRun,
    fst_map_run_forgetSecond _ (cellGame_fresh T codes verifier adversary) ∅ fun _ _ => rfl,
    forget_cellGame]
  rfl

/-- **The two games give an event the same probability.** -/
theorem prEvent_game_eq_cellGame (codes : LawCodes draws) (verifier : Ins → Program M Out)
    (adversary : OracleComp T.spec (Claim M Ins)) (event : Ins × Option (Out ⊕ Stop) → Prop) :
    Pr{let z ← randomOracleLoggedRun (game T draws verifier adversary)}[event z.1.1] =
      Pr{let z ← randomOracleLoggedRun (cellGame T codes verifier adversary)}[event z.1.1] := by
  have same := congrArg (fun run => Pr{let out ← run}[event out])
    (returned_game_eq_cellGame T codes verifier adversary)
  simpa only [Functor.map_map] using same

end ZkcFormal.Transfer
