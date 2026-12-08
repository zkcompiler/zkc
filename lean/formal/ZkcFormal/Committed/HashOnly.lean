module

public import ZkcFormal.Committed.FixedChoices
public import ZkcFormal.Committed.CacheOverlay
import all Init.Data.List.Control

@[expose] public section

/-!
A module's extraction bound, as a bound on a game over the hash alone.

The bound's game has three oracles: uniform choices, the hash and the naming of tokens. Its
uniform choices can be made (`ZkcFormal/Committed/FixedChoices.lean`). A naming has no reply to
sample: what is left is a computation over the hash that marks tokens as it goes (`hashGame`),
which the game shadows query by query (`Shadows`), with the same probability of its event under
the lazy oracle (`Shadows.lazyPr`) and at most the hash queries of the game on every path
(`Shadows.isTotalQueryBound`). Under the cache over a hash with uniform answers the lazy oracle
is the same distribution (`ZkcFormal/Committed/CacheOverlay.lean`), which is how the library
states its bounds for a hash. So a module's extraction bound follows from a bound on `hashGame`
there (`Commitment.extracts_of_hashGame`).
-/

namespace ZkcFormal.Committed
open Zkc.Core OracleComp OracleSpec
open scoped ENNReal

/-- A list filtered by an effect, one element at a time. -/
theorem filterAuxM_eq_append {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) (as acc : List α) :
    List.filterAuxM p as acc = (· ++ acc) <$> List.filterAuxM p as [] := by
  induction as generalizing acc with
  | nil => simp [List.filterAuxM]
  | cons a as ih =>
    simp only [List.filterAuxM, map_bind]
    refine bind_congr fun b => ?_
    rw [ih (cond b (a :: acc) acc), ih (cond b [a] [])]
    cases b <;> simp

theorem filterM_nil_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) : ([] : List α).filterM p = pure [] := by
  simp [List.filterM, List.filterAuxM]

theorem filterM_cons_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) (a : α) (as : List α) :
    (a :: as).filterM p =
      p a >>= fun b => as.filterM p >>= fun rest => pure (if b then a :: rest else rest) := by
  simp only [List.filterM, List.filterAuxM, bind_assoc]
  refine bind_congr fun b => ?_
  rw [filterAuxM_eq_append]
  cases b <;> simp

section HashOnly
variable {V : Vocabulary} {M : Model V} (S : Commitment M) {A B : Type}

/-- **The watch of the bound's game over the hash alone**: a hash reply joins the log, and a
naming marks its token and asks nothing. -/
def watchHash : QueryImpl (ofFn (BCell S)) (StateT (Record S) (OracleComp (S.Query →ₒ S.Reply))) :=
  ⟨fun
    | .inl q => fun r =>
        (fun reply => (reply, Record.next S (.inl q) reply r)) <$>
          (liftM ((S.Query →ₒ S.Reply).query q) : OracleComp (S.Query →ₒ S.Reply) S.Reply)
    | .inr token => fun r => pure ((), r.mark [token])⟩

/-- The bound's game after its computation, over the hash alone. -/
noncomputable def hashEnd (out : List S.Opening × Record S) :
    OracleComp (S.Query →ₒ S.Reply) Bool := do
  let accepted ← out.1.filterM fun opening => S.check opening
  pure (accepted.any fun opening =>
    out.2.marks.any (fun m => decide (m.1 = S.names opening)) &&
      !S.agrees opening (out.2.extraction (S.names opening)))

/-- **The bound's game over the hash alone**, for a computation with the hash and the naming of
tokens, from a record. -/
noncomputable def hashGame (oa : OracleComp (ofFn (BCell S)) (List S.Opening)) (r : Record S) :
    OracleComp (S.Query →ₒ S.Reply) Bool :=
  (simulateQ (watchHash S) oa).run r >>= hashEnd S

theorem watchHash_hash_bind (q : S.Query)
    (k : (ofFn (BCell S)).Range (.inl q) → OracleComp (ofFn (BCell S)) A) (r : Record S) :
    (simulateQ (watchHash S) (liftM ((ofFn (BCell S)).query (.inl q)) >>= k)).run r =
      liftM ((S.Query →ₒ S.Reply).query q) >>= fun reply =>
        (simulateQ (watchHash S) (k reply)).run (Record.next S (.inl q) reply r) := by
  simp [watchHash]
  rfl

theorem watchHash_name_bind (token : S.Cfg × S.Digest)
    (k : (ofFn (BCell S)).Range (.inr token) → OracleComp (ofFn (BCell S)) A) (r : Record S) :
    (simulateQ (watchHash S) (liftM ((ofFn (BCell S)).query (.inr token)) >>= k)).run r =
      (simulateQ (watchHash S) (k ())).run (r.mark [token]) := by
  simp [watchHash]
  rfl

/-- A query of a computation with no uniform choice, asked beside uniform choices. -/
theorem liftComp_ask_bind (t : BKey S) (k : (ofFn (BCell S)).Range t → OracleComp (ofFn (BCell S)) A) :
    liftComp (liftM ((ofFn (BCell S)).query t) >>= k) (bspec S) =
      liftM ((bspec S).query (.inr t)) >>= fun u => liftComp (k u) (bspec S) := by
  rw [liftComp_bind]
  rfl

/-- **A computation over the hash alone shadows one of the bound's game**: it asks the same
hash queries in order, and goes on past a naming, which has one reply. -/
inductive Shadows : OracleComp (bspec S) A → OracleComp (S.Query →ₒ S.Reply) A → Prop
  | pure (a : A) : Shadows (pure a) (pure a)
  | hash (q : S.Query) {k : (bspec S).Range (.inr (.inl q)) → OracleComp (bspec S) A}
      {k' : S.Reply → OracleComp (S.Query →ₒ S.Reply) A} :
      (∀ reply, Shadows (k reply) (k' reply)) →
        Shadows (liftM ((bspec S).query (.inr (.inl q))) >>= k)
          (liftM ((S.Query →ₒ S.Reply).query q) >>= k')
  | name (token : S.Cfg × S.Digest)
      {k : (bspec S).Range (.inr (.inr token)) → OracleComp (bspec S) A}
      {x : OracleComp (S.Query →ₒ S.Reply) A} :
      Shadows (k ()) x → Shadows (liftM ((bspec S).query (.inr (.inr token))) >>= k) x

variable {S}

theorem Shadows.bind {x : OracleComp (bspec S) A} {x' : OracleComp (S.Query →ₒ S.Reply) A}
    {f : A → OracleComp (bspec S) B} {f' : A → OracleComp (S.Query →ₒ S.Reply) B}
    (first : Shadows S x x') (rest : ∀ a, Shadows S (f a) (f' a)) :
    Shadows S (x >>= f) (x' >>= f') := by
  induction first with
  | pure a => simpa using rest a
  | hash q _ ih => rw [bind_assoc, bind_assoc]; exact .hash q ih
  | name token _ ih => rw [bind_assoc]; exact .name token ih

/-- A computation over the hash, asked in the bound's game, is shadowed by itself. -/
theorem Shadows.ofHash (oa : OracleComp (S.Query →ₒ S.Reply) A) :
    Shadows S (Committed.hashedB S oa) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa [Committed.hashedB] using Shadows.pure a
  | query_bind q k ih =>
    have step : Committed.hashedB S (liftM ((S.Query →ₒ S.Reply).query q) >>= k) =
        liftM ((bspec S).query (.inr (.inl q))) >>= fun reply =>
          Committed.hashedB S (k reply) := by
      simp [Committed.hashedB]
    rw [step]
    exact .hash q ih

theorem Shadows.filterM {p : B → OracleComp (bspec S) Bool}
    {p' : B → OracleComp (S.Query →ₒ S.Reply) Bool} (each : ∀ b, Shadows S (p b) (p' b))
    (bs : List B) : Shadows S (bs.filterM p) (bs.filterM p') := by
  induction bs with
  | nil => simpa [List.filterM, List.filterAuxM] using Shadows.pure []
  | cons b bs ih =>
    rw [filterM_cons_eq, filterM_cons_eq]
    exact (each b).bind fun _ => ih.bind fun _ => .pure _

/-- **The hash queries of the bound's game on a path bound all queries of its shadow.** -/
theorem Shadows.isTotalQueryBound {x : OracleComp (bspec S) A}
    {x' : OracleComp (S.Query →ₒ S.Reply) A} (shadow : Shadows S x x') :
    ∀ n, IsQueryBoundP x (isHashB ·) n → IsTotalQueryBound x' n := by
  induction shadow with
  | pure a => intro n _; trivial
  | hash q _ ih =>
    intro n bound
    rw [isQueryBoundP_query_bind_iff] at bound
    rw [isTotalQueryBound_query_bind_iff]
    exact ⟨bound.1.resolve_left fun no => no rfl, fun reply => ih reply (n - 1) (bound.2 reply)⟩
  | name token _ ih =>
    intro n bound
    rw [isQueryBoundP_query_bind_iff] at bound
    exact ih n (bound.2 ())

/-- **One probability**: an event of the bound's game under the lazy oracle of its three
oracles, and of its shadow under the lazy oracle of the hash, from caches that agree on the
hash. -/
theorem Shadows.lazyPr {x : OracleComp (bspec S) A} {x' : OracleComp (S.Query →ₒ S.Reply) A}
    (shadow : Shadows S x x') (E : A → Prop) :
    ∀ (cache : (ofFn (BCell S)).QueryCache) (cache' : (S.Query →ₒ S.Reply).QueryCache),
      (∀ q, cache (.inl q) = cache' q) →
      lazyPr E x cache =
        Pr{let r ← (simulateQ (S.Query →ₒ S.Reply).randomOracle x').run cache'}[E r.1] := by
  induction shadow with
  | pure a =>
    intro cache cache' _
    simp [Committed.lazyPr]
  | @hash q k k' _ ih =>
    intro cache cache' agree
    have run : (simulateQ (ofFn (BCell S)).romImpl
          (liftM ((bspec S).query (.inr (.inl q))) >>= k)).run cache =
        ((ofFn (BCell S)).randomOracle (.inl q)).run cache >>= fun p =>
          (simulateQ (ofFn (BCell S)).romImpl (k p.1)).run p.2 := by
      rw [simulateQ_bind, StateT.run_bind]
      erw [romImpl_query_inr]
      rfl
    have run' : (simulateQ (S.Query →ₒ S.Reply).randomOracle
          (liftM ((S.Query →ₒ S.Reply).query q) >>= k')).run cache' =
        ((S.Query →ₒ S.Reply).randomOracle q).run cache' >>= fun p =>
          (simulateQ (S.Query →ₒ S.Reply).randomOracle (k' p.1)).run p.2 := by
      simp [StateT.run_bind]
    unfold Committed.lazyPr
    rw [run, run', map_bind, map_bind]
    cases hit : cache' q with
    | some v =>
      have hit' : cache (.inl q) = some v := (agree q).trans hit
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hit',
        QueryImpl.withCaching_run_some _ hit, pure_bind, pure_bind]
      exact ih v cache cache' agree
    | none =>
      have miss : cache (.inl q) = none := (agree q).trans hit
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ miss,
        QueryImpl.withCaching_run_none _ hit, bind_map_left, bind_map_left]
      refine prEvent_bind_congr_of_support _ _ _ fun v _ => ?_
      refine ih v _ _ fun q' => ?_
      change (cache.cacheQuery (.inl q) v) (.inl q') = (cache'.cacheQuery q v) q'
      by_cases same : q' = q
      · subst same
        rw [QueryCache.cacheQuery_self]
        exact (QueryCache.cacheQuery_self cache' q' (v : S.Reply)).symm
      · rw [QueryCache.cacheQuery_of_ne _ _ fun eq => same (Sum.inl.inj eq)]
        exact (agree q').trans (QueryCache.cacheQuery_of_ne cache' (v : S.Reply) same).symm
  | @name token k x' _ ih =>
    intro cache cache' agree
    have run : (simulateQ (ofFn (BCell S)).romImpl
          (liftM ((bspec S).query (.inr (.inr token))) >>= k)).run cache =
        ((ofFn (BCell S)).randomOracle (.inr token)).run cache >>= fun p =>
          (simulateQ (ofFn (BCell S)).romImpl (k p.1)).run p.2 := by
      rw [simulateQ_bind, StateT.run_bind]
      erw [romImpl_query_inr]
      rfl
    unfold Committed.lazyPr
    rw [run, map_bind]
    refine Eq.trans (prEvent_bind_congr_of_support _ _
      (fun _ => (fun r => E r.1) <$>
        (simulateQ (S.Query →ₒ S.Reply).randomOracle x').run cache') fun p reached => ?_)
      (prEvent_bind_const _ _)
    have after : p.2 = cache.cacheQuery (.inr token) p.1 :=
      QueryImpl.withCaching_run_eq_cacheQuery _ reached
    refine ih p.2 cache' fun q => ?_
    rw [after, QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact agree q

/-- The watched computation of the bound's game is shadowed by the watch over the hash. -/
theorem shadows_watched (oa : OracleComp (ofFn (BCell S)) A) :
    ∀ r, Shadows S ((simulateQ (forward (Record.next S)) (liftComp oa (bspec S))).run r)
      ((simulateQ (watchHash S) oa).run r) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro r; simpa using Shadows.pure (a, r)
  | query_bind t k ih =>
    intro r
    rw [liftComp_ask_bind, forward_ask_bind]
    cases t with
    | inl q => rw [watchHash_hash_bind]; exact .hash q fun reply => ih reply _
    | inr token => rw [watchHash_name_bind]; exact .name token (ih () _)

theorem shadows_extractionEnd (out : List S.Opening × Record S) :
    Shadows S (extractionEnd S out) (hashEnd S out) :=
  (Shadows.filterM (fun opening => Shadows.ofHash (S.check opening)) out.1).bind
    fun _ => .pure _

/-- The bound's game at a computation with no uniform choice is shadowed by the game over the
hash alone. -/
theorem shadows_extractionGame (oa : OracleComp (ofFn (BCell S)) (List S.Opening)) :
    Shadows S (extractionGame S (liftComp oa (bspec S))) (hashGame S oa ⟨[], []⟩) := by
  rw [extractionGame_eq]
  exact (shadows_watched oa _).bind shadows_extractionEnd

/-- **A module's extraction bound follows from a bound on the game over the hash alone**, run
under the cache over a hash with uniform answers: for every computation with the hash and the
naming of tokens that names at most `C` tokens and whose game asks the hash at most `Qh` times,
on every path. -/
theorem Commitment.extracts_of_hashGame (S : Commitment M)
    [UniformAnswerMeasure (S.Query →ₒ S.Reply)] (ε : ℕ → ℕ → ℝ≥0∞)
    (bound : ∀ (C Qh : ℕ) (oa : OracleComp (ofFn (BCell S)) (List S.Opening)),
      IsQueryBoundP (liftComp oa (bspec S)) (isNaming ·) C →
      IsTotalQueryBound (hashGame S oa ⟨[], []⟩) Qh →
        Pr{let z ← (S.Query →ₒ S.Reply).withCacheOverlay ∅ (hashGame S oa ⟨[], []⟩)}[
          z = true] ≤ ε C Qh) :
    S.Extracts ε := by
  refine S.extracts_of_fixed ε fun C Qh oa names hashes => ?_
  have shadow := shadows_extractionGame oa
  have lazy := shadow.lazyPr (· = true) ∅ ∅ fun _ => rfl
  have toLazy : Pr{let z ← randomOracleLoggedRun (extractionGame S (liftComp oa (bspec S)))}[
      z.1.1 = true] = Committed.lazyPr (· = true) (extractionGame S (liftComp oa (bspec S))) ∅ :=
    prEvent_randomOracleLoggedRun_fst _ (· = true)
  rw [toLazy]
  refine Eq.trans_le ?_ (bound C Qh oa names (shadow.isTotalQueryBound Qh hashes))
  refine lazy.trans ?_
  rw [prEvent_randomOracle_eq_cachingOracle _ _ fun r => r.1 = true, OracleSpec.withCacheOverlay,
    StateT.run'_eq, prEvent_map]

end HashOnly

end ZkcFormal.Committed
