module

public import ZkcFormal.Committed.Statement
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun

@[expose] public section

/-!
What both terms of `commitStep`'s bound rest on: bounds of an event's probability under a bind,
lemmas on the record of checkpoints, and the committed game run with a flag that is set when a
check passes on an opening that disagrees with the extraction (`committedGameChecked`). The
game with the flag forgotten is the committed game (`fst_map_committedGameChecked`).
-/

namespace ZkcFormal.Committed
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

section Helpers

/-- If every reachable continuation has event probability at most `c`, then so does `mx >>= f`. -/
theorem prEvent_bind_le_const {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) {c : ℝ≥0∞}
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ c) : prEvent (mx >>= f) ≤ c := by
  rw [prEvent_bind_eq_tsum_prEvent]
  have h2 : ∑' x : α, Pr{let z ← mx}[z = x] * prEvent (f x) ≤
      ∑' x : α, Pr{let z ← mx}[z = x] * c := by
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ support mx
    · gcongr; exact h x hx
    · have h0 : Pr{let z ← mx}[z = x] = 0 := by
        rw [prEvent_eq_zero_iff]
        intro z hz heq
        exact hx (heq ▸ hz)
      simp [h0]
  refine h2.trans ?_
  rw [ENNReal.tsum_mul_right]
  have hsum : ∑' x : α, Pr{let z ← mx}[z = x] = 1 := by
    have h1 := prEvent_bind_eq_tsum_prEvent mx (fun _ => pure True)
    have hpt : prEvent (pure True : ProbComp Prop) = 1 := by simp
    simp only [hpt, mul_one] at h1
    have h2 : prEvent (mx >>= fun _ => pure True) = 1 := by
      rw [OracleComp.prEvent_bind_const]; exact hpt
    rw [h2] at h1
    exact h1.symm
  rw [hsum, one_mul]

/-- Marginal event probability under `randomOracleLoggedRun` equals that under `romImpl`. -/
theorem prEvent_randomOracleLoggedRun_fst {D α : Type} {R : D → Type} [DecidableEq D]
    [∀ d, SampleableType (R d)] (oa : OracleComp (unifSpec + ofFn R) α) (p : α → Prop) :
    Pr{let z ← randomOracleLoggedRun oa}[p z.1.1] =
      Pr{let r ← (simulateQ (ofFn R).romImpl oa).run ∅}[p r.1] := by
  have h := randomOracleLoggedRun_project oa ∅
  have hmap : Pr{let r ← (fun z => (z.1.1, z.2)) <$> randomOracleLoggedRun oa ∅}[p r.1] =
      Pr{let r ← (simulateQ (ofFn R).romImpl oa).run ∅}[p r.1] := by
    rw [h]
  simpa [map_eq_bind_pure_comp] using hmap

/-- Standard one-step unfolding of `romImpl` on uniform queries, RO queries, and `liftComp`. -/
theorem romImpl_query_inl {D : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)]
    (n : ℕ) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl
        (liftM ((unifSpec + ofFn R).query (.inl n)) :
          OracleComp (unifSpec + ofFn R) (Fin (n + 1)))).run c =
      (fun u => (u, c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  erw [simulateQ_query, StateT.run_map, id_map]

theorem romImpl_query_inr {D : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)]
    (d : D) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl
        (liftM ((unifSpec + ofFn R).query (.inr d)) :
          OracleComp (unifSpec + ofFn R) (R d))).run c =
      ((ofFn R).randomOracle d).run c := by
  erw [simulateQ_query, StateT.run_map]
  exact id_map _

theorem romImpl_liftComp {D α : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)]
    (oa : ProbComp α) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl (liftComp oa (unifSpec + ofFn R))).run c =
      (fun u => (u, c)) <$> oa :=
  OracleSpec.simulateQ_romImpl_liftM_run oa c

end Helpers

section RecordLemmas
variable {V : Vocabulary} {M : Model V} {S : Commitment M}

theorem Record.mark_nil (r : Record S) : r.mark [] = r := rfl

theorem Record.mark_cons (r : Record S) (t : S.Cfg × S.Digest) (rest : List (S.Cfg × S.Digest)) :
    r.mark (t :: rest) =
      (if r.marks.any (fun m => decide (m.1 = t)) then r
        else { r with marks := (t, r.log) :: r.marks }).mark rest := rfl

theorem Record.marks_subset_mark (r : Record S) (tokens : List (S.Cfg × S.Digest)) :
    ∀ m ∈ r.marks, m ∈ (r.mark tokens).marks := by
  induction tokens generalizing r with
  | nil => intro m hm; exact hm
  | cons tok rest ih =>
    intro m hm
    rw [Record.mark_cons]
    apply ih
    split
    · exact hm
    · exact List.mem_cons_of_mem _ hm

theorem Record.find_mark_eq_of_mem (r : Record S) (tokens : List (S.Cfg × S.Digest))
    {tok : S.Cfg × S.Digest} (hmem : r.marks.any (fun m => decide (m.1 = tok)) = true) :
    ((r.mark tokens).marks.find? fun m => decide (m.1 = tok)) =
      (r.marks.find? fun m => decide (m.1 = tok)) := by
  induction tokens generalizing r with
  | nil => rfl
  | cons t rest ih =>
    rw [Record.mark_cons]
    split
    · exact ih r hmem
    · next hnot =>
      have hne : t ≠ tok := by
        intro heq; subst heq; exact hnot hmem
      have hmem' : ((t, r.log) :: r.marks).any (fun m => decide (m.1 = tok)) = true := by
        simp [hmem]
      rw [ih { r with marks := (t, r.log) :: r.marks } hmem']
      simp [hne]

theorem Record.marked_after_mark (r : Record S) (tokens : List (S.Cfg × S.Digest))
    {tok : S.Cfg × S.Digest} (ht : tok ∈ tokens) :
    (r.mark tokens).marks.any (fun m => decide (m.1 = tok)) = true := by
  induction tokens generalizing r with
  | nil => cases ht
  | cons t rest ih =>
    rw [Record.mark_cons]
    rcases List.mem_cons.mp ht with rfl | hrest
    · split
      · next h =>
        rw [List.any_eq_true] at h ⊢
        obtain ⟨m, hm, hp⟩ := h
        exact ⟨m, Record.marks_subset_mark r rest m hm, hp⟩
      · have h0 : ((tok, r.log) :: r.marks).any (fun m => decide (m.1 = tok)) = true := by simp
        rw [List.any_eq_true] at h0 ⊢
        obtain ⟨m, hm, hp⟩ := h0
        exact ⟨m, Record.marks_subset_mark { r with marks := (tok, r.log) :: r.marks } rest m hm, hp⟩
    · exact ih _ hrest

/-- Monotonicity of `Record`: marks only grow by prepending fresh tokens, never overwriting. -/
def Record.Extends (r r' : Record S) : Prop :=
  ∀ tok, r.marks.any (fun m => decide (m.1 = tok)) = true →
    (r'.marks.find? fun m => decide (m.1 = tok)) = (r.marks.find? fun m => decide (m.1 = tok))

theorem Record.extends_refl (r : Record S) : r.Extends r := fun _ _ => rfl

theorem Record.extends_trans {r₁ r₂ r₃ : Record S} (h12 : r₁.Extends r₂) (h23 : r₂.Extends r₃) :
    r₁.Extends r₃ := by
  intro tok ht
  have h12t := h12 tok ht
  have ht2 : r₂.marks.any (fun m => decide (m.1 = tok)) = true := by
    rw [List.any_eq_true] at ht ⊢
    cases hf : r₁.marks.find? (fun m => decide (m.1 = tok)) with
    | none =>
      obtain ⟨m, hm, hp⟩ := ht
      exact absurd (List.find?_eq_none.mp hf m hm) (by simp [hp])
    | some m =>
      rw [hf] at h12t
      have hmem := List.mem_of_find?_eq_some h12t
      have hpred : decide (m.1 = tok) = true :=
        List.find?_some (p := fun x : (S.Cfg × S.Digest) × List (S.Query × S.Reply) =>
          decide (x.1 = tok)) h12t
      exact ⟨m, hmem, hpred⟩
  exact (h23 tok ht2).trans h12t

theorem Record.extends_mark (r : Record S) (tokens : List (S.Cfg × S.Digest)) :
    r.Extends (r.mark tokens) := fun _ ht => Record.find_mark_eq_of_mem r tokens ht

theorem Record.extends_appendLog (r : Record S) (entry : S.Query × S.Reply) :
    r.Extends { r with log := r.log ++ [entry] } := fun _ _ => rfl

theorem Record.extraction_eq_of_extends {r r' : Record S} (hext : r.Extends r')
    {tok : S.Cfg × S.Digest} (hmem : r.marks.any (fun m => decide (m.1 = tok)) = true) :
    r'.extraction tok = r.extraction tok := by
  have h1 : (r'.marks.find? fun m => decide (m.1 = tok)) =
      (r.marks.find? fun m => decide (m.1 = tok)) := hext tok hmem
  cases hf : r.marks.find? (fun m => decide (m.1 = tok)) with
  | none =>
    rw [List.any_eq_true] at hmem
    obtain ⟨m, hm, hp⟩ := hmem
    exact absurd (List.find?_eq_none.mp hf m hm) (by simp [hp])
  | some m =>
    simp [Record.extraction, h1, hf]

end RecordLemmas

section ProofBody
variable {V : Vocabulary} {M : Model V} {Ins InsW Out Code : Type}
  [Fintype Code] [Nonempty Code] {dec : Decoding M Code}
  {T : KeyedTable M Ins dec} {S : Commitment M} {draws : LawDraws M}
  {I : S.Tokens Ins InsW}

/-! ### The committed reader with a flag -/

/-- Recursive execution of the instrumented committed reader from an arbitrary feed and flag. -/
noncomputable def runChecked (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) (ext : S.Cfg × S.Digest → S.Table) (ins : Ins) {A : Type} :
    Program M A → Feed M Code → Bool →
      OracleComp (cspec T S) (Option (A ⊕ Stop) × Bool)
  | .done a, _, bad => pure (some (.inl a), bad)
  | .halt why, _, bad => pure (some (.inr why), bad)
  | .call op k, s, bad =>
      match op, k with
      | .own (.request service) _ _ operands payload τ, k =>
          match S.opened service operands payload, S.ack τ with
          | some opening, some unit => do
              let ok ← hashed T S (S.check opening)
              if ok then
                runChecked T S draws ext ins (k unit) s
                  (bad || !S.agrees opening (ext (S.names opening)))
              else pure (none, bad)
          | _, _ => pure (none, bad)
      | op, k => do
          let res ← step (committedArms T S draws) ins op s
          match res with
          | some (v, s') => runChecked T S draws ext ins (k v) s' bad
          | none => pure (none, bad)

/-- Helper: unfolding `committedRun` on any `Program M A` from feed `s`. -/
noncomputable def runCommittedFrom (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) (ins : Ins) {A : Type} (p : Program M A) (s : Feed M Code) :
    OracleComp (cspec T S) (Option (A ⊕ Stop)) :=
  (fun r => r.map (·.1)) <$>
    ((simulateQ (⟨fun op s => OptionT.mk (committedStep T S draws ins op s)⟩ :
        QueryImpl (specOf (RSig M)) (GameM (cspec T S) M Code)) (embed p)).run s).run

omit [Fintype Code] [Nonempty Code] in
theorem committedRun_eq_runCommittedFrom (reader : Ins → Program M Out) (ins : Ins)
    (messages : List ((τ : V.Ty) × M.Val τ)) :
    committedRun T S draws reader ins messages =
      runCommittedFrom T S draws ins (reader ins) ⟨messages, [], 0⟩ := rfl

omit [Fintype Code] [Nonempty Code] in
theorem runCommittedFrom_done {A : Type} (ins : Ins) (a : A) (s : Feed M Code) :
    runCommittedFrom T S draws ins (.done a) s = pure (some (.inl a)) := by
  simp [runCommittedFrom, embed]

omit [Fintype Code] [Nonempty Code] in
theorem runCommittedFrom_halt {A : Type} (ins : Ins) (why : Stop) (s : Feed M Code) :
    runCommittedFrom T S draws ins (.halt why : Program M A) s = pure (some (.inr why)) := by
  simp [runCommittedFrom, embed]

omit [Fintype Code] [Nonempty Code] in
theorem runCommittedFrom_call {A : Type} (ins : Ins) (op : ROp M)
    (k : (RSig M).Reply op → Program M A) (s : Feed M Code) :
    runCommittedFrom T S draws ins (.call op k) s =
      committedStep T S draws ins op s >>= fun res =>
        match res with
        | some (v, s') => runCommittedFrom T S draws ins (k v) s'
        | none => pure none := by
  have hraw :
      ((simulateQ (⟨fun op s => OptionT.mk (committedStep T S draws ins op s)⟩ :
          QueryImpl (specOf (RSig M)) (GameM (cspec T S) M Code)) (embed (.call op k))).run s).run =
        committedStep T S draws ins op s >>= fun res =>
          match res with
          | some (v, s') =>
              ((simulateQ (⟨fun op s => OptionT.mk (committedStep T S draws ins op s)⟩ :
                QueryImpl (specOf (RSig M)) (GameM (cspec T S) M Code)) (embed (k v))).run s').run
          | none => pure none := by
    let impl : QueryImpl (specOf (RSig M)) (GameM (cspec T S) M Code) :=
      ⟨fun op s => OptionT.mk (committedStep T S draws ins op s)⟩
    show ((impl op >>= fun r => simulateQ impl (embed (k r))).run s).run = _
    simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
    refine bind_congr fun res => ?_
    cases res <;> rfl
  unfold runCommittedFrom
  rw [hraw, map_bind]
  refine bind_congr fun res => ?_
  cases res <;> simp

omit [Fintype Code] [Nonempty Code] in
theorem fst_map_runChecked_eq (ext : S.Cfg × S.Digest → S.Table) (ins : Ins)
    {A : Type} (p : Program M A) (s : Feed M Code) (bad : Bool) :
    Prod.fst <$> runChecked T S draws ext ins p s bad = runCommittedFrom T S draws ins p s := by
  induction p generalizing s bad with
  | done a =>
    rw [runCommittedFrom_done]; simp [runChecked]
  | halt why =>
    rw [runCommittedFrom_halt]; simp [runChecked]
  | call op k ih =>
    rw [runCommittedFrom_call]
    rcases op with ⟨kind, getters, at_, τ, value⟩ | ⟨kind, giver, at_, τ⟩ |
      ⟨kind, hearers, at_, operands, payload, τ⟩ | ⟨kind, owner, at_, τ⟩ | ⟨at_⟩ | ⟨at_⟩
    · simp only [runChecked, committedStep, map_bind]
      refine bind_congr fun res => ?_; cases res <;> simp [ih]
    · simp only [runChecked, committedStep, map_bind]
      refine bind_congr fun res => ?_; cases res <;> simp [ih]
    · cases kind with
      | request service =>
        simp only [runChecked, committedStep]
        cases S.opened service operands payload <;> cases S.ack τ
        · simp
        · simp
        · simp
        · simp only [map_bind, bind_assoc]
          refine bind_congr fun ok => ?_
          cases ok
          · simp
          · simpa using ih _ s (bad || !S.agrees _ (ext (S.names _)))
      | coin law =>
        simp only [runChecked, committedStep, map_bind]
        refine bind_congr fun res => ?_; cases res <;> simp [ih]
    · simp only [runChecked, committedStep, map_bind]
      refine bind_congr fun res => ?_; cases res <;> simp [ih]
    · simp only [runChecked, committedStep, map_bind]
      refine bind_congr fun res => ?_; cases res <;> simp [ih]
    · simp only [runChecked, committedStep, map_bind]
      refine bind_congr fun res => ?_; cases res <;> simp [ih]

/-- The instrumented committed game returning `(ins, ext, ending, disagreed)`. -/
noncomputable def committedGameChecked (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) (holds : T.Key → List (S.Cfg × S.Digest))
    (reader : Ins → Program M Out) (adversary : OracleComp (cspec T S) (Claim M Ins)) :
    OracleComp (cspec T S)
      ((Ins × (S.Cfg × S.Digest → S.Table) × Option (Out ⊕ Stop)) × Bool) := do
  let given ← (simulateQ (watch T S holds) adversary).run ⟨[], []⟩
  let ending ← runChecked T S draws given.2.extraction given.1.1 (reader given.1.1)
    ⟨given.1.2, [], 0⟩ false
  pure ((given.1.1, given.2.extraction, ending.1), ending.2)

omit [Fintype Code] [Nonempty Code] in
theorem fst_map_committedGameChecked (holds : T.Key → List (S.Cfg × S.Digest))
    (reader : Ins → Program M Out) (adversary : OracleComp (cspec T S) (Claim M Ins)) :
    Prod.fst <$> committedGameChecked T S draws holds reader adversary =
      committedGame T S draws holds reader adversary := by
  simp only [committedGameChecked, committedGame, map_bind]
  refine bind_congr fun given => ?_
  have h := fst_map_runChecked_eq (T := T) (S := S) (draws := draws)
    given.2.extraction given.1.1 (reader given.1.1) ⟨given.1.2, [], 0⟩ false
  rw [← committedRun_eq_runCommittedFrom] at h
  rw [← h, bind_map_left]
  simp [map_pure]

/-- Once `bad = true` in `runChecked`, every outcome in the support has `snd = true` (sticky). -/
theorem runChecked_bad_true (ext : S.Cfg × S.Digest → S.Table) (ins : Ins) {A : Type}
    (p : Program M A) (s : Feed M Code) (c : (ofFn (CCell T S)).QueryCache) :
    ∀ r ∈ support ((simulateQ (ofFn (CCell T S)).romImpl
      (runChecked T S draws ext ins p s true)).run c), r.1.2 = true := by
  induction p generalizing s c with
  | done a =>
    intro r hr
    simp only [runChecked, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    subst hr; rfl
  | halt why =>
    intro r hr
    simp only [runChecked, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    subst hr; rfl
  | call op k ih =>
    intro r hr
    rcases op with ⟨kind, getters, at_, τ, value⟩ | ⟨kind, giver, at_, τ⟩ |
      ⟨kind, hearers, at_, operands, payload, τ⟩ | ⟨kind, owner, at_, τ⟩ | ⟨at_⟩ | ⟨at_⟩
    · simp only [runChecked, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨res, c'⟩, _, hr'⟩ := hr
      cases res with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; rfl
      | some p' => exact ih p'.1 p'.2 c' r hr'
    · simp only [runChecked, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨res, c'⟩, _, hr'⟩ := hr
      cases res with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; rfl
      | some p' => exact ih p'.1 p'.2 c' r hr'
    · cases kind with
      | request service =>
        simp only [runChecked] at hr
        cases hopen : S.opened service operands payload <;> cases hack : S.ack τ <;>
          simp only [hopen, hack] at hr
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
          subst hr; rfl
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
          subst hr; rfl
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
          subst hr; rfl
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
          obtain ⟨⟨ok, c'⟩, _, hr'⟩ := hr
          cases ok with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure,
              support_pure, Set.mem_singleton_iff] at hr'
            subst hr'; rfl
          | true =>
            simp only [↓reduceIte, Bool.true_or] at hr'
            exact ih _ s c' r hr'
      | coin law =>
        simp only [runChecked, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
        obtain ⟨⟨res, c'⟩, _, hr'⟩ := hr
        cases res with
        | none =>
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
          subst hr'; rfl
        | some p' => exact ih p'.1 p'.2 c' r hr'
    · simp only [runChecked, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨res, c'⟩, _, hr'⟩ := hr
      cases res with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; rfl
      | some p' => exact ih p'.1 p'.2 c' r hr'
    · simp only [runChecked, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨res, c'⟩, _, hr'⟩ := hr
      cases res with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; rfl
      | some p' => exact ih p'.1 p'.2 c' r hr'
    · simp only [runChecked, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨res, c'⟩, _, hr'⟩ := hr
      cases res with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; rfl
      | some p' => exact ih p'.1 p'.2 c' r hr'

/-- A hash computation `hashed T S oa` never alters the table part (`.inl k`) of the cache. -/
theorem hashed_preserves_tableCache {A : Type} (oa : OracleComp (S.Query →ₒ S.Reply) A)
    (c : (ofFn (CCell T S)).QueryCache) :
    ∀ r ∈ support ((simulateQ (ofFn (CCell T S)).romImpl (hashed T S oa)).run c),
      ∀ k : T.Key, r.2 (.inl k) = c (.inl k) := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro r hr k
    simp only [hashed, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; rfl
  | query_bind q next ih =>
    intro r hr k
    simp only [hashed, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨u, c'⟩, hu, hr'⟩ := hr
    have hc' : c' (.inl k) = c (.inl k) := by
      simp only [id_map] at hu
      erw [romImpl_query_inr (.inr q) c] at hu
      cases hq : c (.inr q) with
      | some v =>
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hq] at hu
        erw [support_pure, Set.mem_singleton_iff] at hu
        rw [(Prod.mk.inj hu).2]
      | none =>
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hq] at hu
        erw [support_map] at hu
        obtain ⟨v, _, heq⟩ := hu
        have hc2 : c' = c.cacheQuery (.inr q) v := (Prod.mk.inj heq).2.symm
        rw [hc2]
        exact QueryCache.cacheQuery_of_ne (cache := c) v (by simp)
    exact (ih u c' r hr' k).trans hc'

end ProofBody

end ZkcFormal.Committed
