module

public import ZkcFormal.Committed.CheckedGame

@[expose] public section

/-!
A module's extraction bound need only be shown of computations that make no uniform choice.

A computation of the bound's game has the hash, the naming of tokens and its own uniform
choices. Fixing a choice to one of its answers gives a computation that is the first with that
choice made (`Resolves`): every path of it is a path of the first, so every bound on the
queries of a path is kept (`Resolves.isQueryBoundP`), also under a watch that forwards each
query (`Resolves.watched`) and before a continuation (`Resolves.bind`). Under the lazy oracle, a
choice can be fixed, at each place by the replies so far, so that the event is at least as
probable (`exists_fixed`): at a uniform choice the event's probability is an average over the
answers, which some answer reaches. So a bound for computations without uniform choices is a
bound for all (`Commitment.extracts_of_fixed`).
-/

namespace ZkcFormal.Committed
open Zkc.Core OracleComp OracleSpec
open scoped ENNReal

section Resolves
variable {D : Type} {R : D → Type} {A B σ : Type}

/-- **A computation with some uniform choices made.** `Resolves oa ob`: `ob` is `oa` where a
uniform choice either goes on with one of its answers or is kept, and every other query is
kept. -/
inductive Resolves : OracleComp (unifSpec + ofFn R) A → OracleComp (unifSpec + ofFn R) A → Prop
  | pure (a : A) : Resolves (pure a) (pure a)
  | fix (n : ℕ) (u : (unifSpec + ofFn R).Range (.inl n))
      {k : (unifSpec + ofFn R).Range (.inl n) → OracleComp (unifSpec + ofFn R) A}
      {ob : OracleComp (unifSpec + ofFn R) A} :
      Resolves (k u) ob → Resolves (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k) ob
  | keep (t : ℕ ⊕ D)
      {k k' : (unifSpec + ofFn R).Range t → OracleComp (unifSpec + ofFn R) A} :
      (∀ u, Resolves (k u) (k' u)) →
        Resolves (liftM ((unifSpec + ofFn R).query t) >>= k)
          (liftM ((unifSpec + ofFn R).query t) >>= k')

theorem Resolves.refl (oa : OracleComp (unifSpec + ofFn R) A) : Resolves oa oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact .pure a
  | query_bind t k ih => exact .keep t ih

/-- Making choices commutes with a continuation. -/
theorem Resolves.bind {oa ob : OracleComp (unifSpec + ofFn R) A}
    {f g : A → OracleComp (unifSpec + ofFn R) B} (first : Resolves oa ob)
    (rest : ∀ a, Resolves (f a) (g a)) : Resolves (oa >>= f) (ob >>= g) := by
  induction first with
  | pure a => simpa using rest a
  | fix n u _ ih => rw [bind_assoc]; exact .fix n u ih
  | keep t _ ih => rw [bind_assoc, bind_assoc]; exact .keep t ih

/-- **A bound on the queries of every path is kept**: the paths of a computation with choices
made are paths of the first. -/
theorem Resolves.isQueryBoundP {oa ob : OracleComp (unifSpec + ofFn R) A}
    (made : Resolves oa ob) (p : ℕ ⊕ D → Prop) [DecidablePred p] :
    ∀ n, IsQueryBoundP oa p n → IsQueryBoundP ob p n := by
  induction made with
  | pure a => intro n bound; exact bound
  | fix m u _ ih =>
    intro n bound
    rw [isQueryBoundP_query_bind_iff] at bound
    refine ih n ((bound.2 u).mono ?_)
    split
    · exact Nat.sub_le _ _
    · exact Nat.le_refl _
  | keep t _ ih =>
    intro n bound
    rw [isQueryBoundP_query_bind_iff] at bound ⊢
    exact ⟨bound.1, fun u => ih u _ (bound.2 u)⟩

/-- **A watch that forwards each query**: a uniform choice passes, and a reply of the oracle
updates the watch's state. -/
def forward (next : (d : D) → R d → σ → σ) :
    QueryImpl (unifSpec + ofFn R) (StateT σ (OracleComp (unifSpec + ofFn R))) :=
  ⟨fun
    | .inl n => fun s =>
        (fun u => (u, s)) <$> (liftM ((unifSpec + ofFn R).query (.inl n)) :
          OracleComp (unifSpec + ofFn R) _)
    | .inr d => fun s =>
        (fun u => (u, next d u s)) <$> (liftM ((unifSpec + ofFn R).query (.inr d)) :
          OracleComp (unifSpec + ofFn R) _)⟩

theorem forward_choice_bind (next : (d : D) → R d → σ → σ) (n : ℕ)
    (k : (unifSpec + ofFn R).Range (.inl n) → OracleComp (unifSpec + ofFn R) A) (s : σ) :
    (simulateQ (forward next) (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k)).run s =
      liftM ((unifSpec + ofFn R).query (.inl n)) >>= fun u =>
        (simulateQ (forward next) (k u)).run s := by
  simp [forward, StateT.run_bind]
  rfl

theorem forward_ask_bind (next : (d : D) → R d → σ → σ) (d : D)
    (k : (unifSpec + ofFn R).Range (.inr d) → OracleComp (unifSpec + ofFn R) A) (s : σ) :
    (simulateQ (forward next) (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k)).run s =
      liftM ((unifSpec + ofFn R).query (.inr d)) >>= fun u =>
        (simulateQ (forward next) (k u)).run (next d u s) := by
  simp [forward, StateT.run_bind]
  rfl

/-- Making choices commutes with a watch that forwards. -/
theorem Resolves.watched (next : (d : D) → R d → σ → σ)
    {oa ob : OracleComp (unifSpec + ofFn R) A} (made : Resolves oa ob) :
    ∀ s, Resolves ((simulateQ (forward next) oa).run s) ((simulateQ (forward next) ob).run s) := by
  induction made with
  | pure a => intro s; simpa using Resolves.refl _
  | fix n u _ ih =>
    intro s
    rw [forward_choice_bind]
    exact .fix n u (ih s)
  | keep t _ ih =>
    intro s
    cases t with
    | inl n => rw [forward_choice_bind, forward_choice_bind]; exact .keep _ fun u => ih u s
    | inr d => rw [forward_ask_bind, forward_ask_bind]; exact .keep _ fun u => ih u _

end Resolves

section Fixed
variable {D : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)] {A B σ : Type}

/-- The probability of an event of a computation's result, under the lazy oracle from a
cache. -/
noncomputable def lazyPr (E : B → Prop) (oa : OracleComp (unifSpec + ofFn R) B)
    (cache : (ofFn R).QueryCache) : ℝ≥0∞ :=
  Pr{let r ← (simulateQ (ofFn R).romImpl oa).run cache}[E r.1]

/-- **At a uniform choice some answer does at least as well**: the event's probability is an
average over the answers. -/
theorem exists_lazyPr_choice_le (E : B → Prop) (n : ℕ)
    (k : (unifSpec + ofFn R).Range (.inl n) → OracleComp (unifSpec + ofFn R) B)
    (cache : (ofFn R).QueryCache) :
    ∃ u, lazyPr E (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k) cache ≤
      lazyPr E (k u) cache := by
  obtain ⟨u, best⟩ := Finite.exists_max fun u => lazyPr E (k u) cache
  refine ⟨u, ?_⟩
  have run : (simulateQ (ofFn R).romImpl
        (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k)).run cache =
      (unifSpec.query n : ProbComp (Fin (n + 1))) >>= fun u =>
        (simulateQ (ofFn R).romImpl (k u)).run cache := by
    rw [simulateQ_bind, StateT.run_bind]
    erw [romImpl_query_inl]
    rw [bind_map_left]
  unfold lazyPr
  rw [run, map_bind]
  exact prEvent_bind_le_const _ _ fun a _ => best a

/-- **At a query of the oracle, the event's probability is monotone in what follows each
reply**, compared from the cache that the reply leaves. -/
theorem lazyPr_ask_mono (E : B → Prop) (d : D)
    (k k' : (unifSpec + ofFn R).Range (.inr d) → OracleComp (unifSpec + ofFn R) B)
    (cache : (ofFn R).QueryCache)
    (each : ∀ v, lazyPr E (k v) (cache.cacheQuery d v) ≤ lazyPr E (k' v) (cache.cacheQuery d v)) :
    lazyPr E (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) cache ≤
      lazyPr E (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k') cache := by
  have run : ∀ k : (unifSpec + ofFn R).Range (.inr d) → OracleComp (unifSpec + ofFn R) B,
      (simulateQ (ofFn R).romImpl
          (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k)).run cache =
        ((ofFn R).randomOracle d).run cache >>= fun p =>
          (simulateQ (ofFn R).romImpl (k p.1)).run p.2 := by
    intro k
    rw [simulateQ_bind, StateT.run_bind]
    erw [romImpl_query_inr]
    rfl
  unfold lazyPr
  rw [run, run, map_bind, map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun p reached => ?_
  have after : p.2 = cache.cacheQuery d p.1 :=
    QueryImpl.withCaching_run_eq_cacheQuery _ reached
  rw [after]
  exact each p.1

/-- **Uniform choices can be made so that an event is at least as probable.** For a
computation under a watch that forwards, followed by any continuation, from any state of the
watch and any cache of the lazy oracle: a computation with no uniform choice is the first with
its choices made, and the event of the result is at least as probable with it. -/
theorem exists_fixed (next : (d : D) → R d → σ → σ)
    (tail : A × σ → OracleComp (unifSpec + ofFn R) B) (E : B → Prop)
    (oa : OracleComp (unifSpec + ofFn R) A) :
    ∀ (s : σ) (cache : (ofFn R).QueryCache), ∃ ob : OracleComp (ofFn R) A,
      Resolves oa (liftComp ob (unifSpec + ofFn R)) ∧
        lazyPr E ((simulateQ (forward next) oa).run s >>= tail) cache ≤
          lazyPr E ((simulateQ (forward next) (liftComp ob (unifSpec + ofFn R))).run s >>= tail)
            cache := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun s cache => ⟨pure a, .pure a, le_refl _⟩
  | query_bind t k ih =>
    intro s cache
    cases t with
    | inl n =>
      obtain ⟨u, best⟩ := exists_lazyPr_choice_le E n
        (fun u => (simulateQ (forward next) (k u)).run s >>= tail) cache
      obtain ⟨ob, made, more⟩ := ih u s cache
      refine ⟨ob, .fix n u made, ?_⟩
      rw [forward_choice_bind, bind_assoc]
      exact best.trans more
    | inr d =>
      choose ob made more using fun v => ih v (next d v s) (cache.cacheQuery d v)
      refine ⟨liftM ((ofFn R).query d) >>= ob, ?_, ?_⟩
      · rw [liftComp_bind]
        exact .keep (.inr d) made
      · rw [liftComp_bind, forward_ask_bind, bind_assoc]
        erw [forward_ask_bind]
        rw [bind_assoc]
        exact lazyPr_ask_mono E d _ _ cache more

end Fixed

section Extraction
variable {V : Vocabulary} {M : Model V}

/-- What a reply of the bound's oracle does to the record: a hash reply joins the log, and a
naming marks its token. -/
def Record.next (S : Commitment M) : (k : BKey S) → BCell S k → Record S → Record S
  | .inl q, reply, r => { r with log := r.log ++ [((q, reply) : S.Query × S.Reply)] }
  | .inr token, _, r => r.mark [token]

/-- The watch of the bound's game forwards each query. -/
theorem watchNames_eq_forward (S : Commitment M) : watchNames S = forward (Record.next S) := by
  apply QueryImpl.ext
  intro t
  funext r
  rcases t with n | q | token <;> simp [watchNames, forward, Record.next] <;> rfl

/-- The bound's game after its computation: the checks of the openings, and the result. -/
noncomputable def extractionEnd (S : Commitment M) (out : List S.Opening × Record S) :
    OracleComp (bspec S) Bool := do
  let accepted ← out.1.filterM fun opening => hashedB S (S.check opening)
  pure (accepted.any fun opening =>
    out.2.marks.any (fun m => decide (m.1 = S.names opening)) &&
      !S.agrees opening (out.2.extraction (S.names opening)))

theorem extractionGame_eq (S : Commitment M) (computation : OracleComp (bspec S) (List S.Opening)) :
    extractionGame S computation =
      (simulateQ (forward (Record.next S)) computation).run ⟨[], []⟩ >>= extractionEnd S := by
  rw [← watchNames_eq_forward]
  rfl

/-- **A module's extraction bound need only be shown of computations that make no uniform
choice**: one with the hash and the naming of tokens alone, asked beside uniform choices. -/
theorem Commitment.extracts_of_fixed (S : Commitment M) (ε : ℕ → ℕ → ℝ≥0∞)
    (fixed : ∀ (C Qh : ℕ) (oa : OracleComp (ofFn (BCell S)) (List S.Opening)),
      IsQueryBoundP (liftComp oa (bspec S)) (isNaming ·) C →
      IsQueryBoundP (extractionGame S (liftComp oa (bspec S))) (isHashB ·) Qh →
        Pr{let z ← randomOracleLoggedRun (extractionGame S (liftComp oa (bspec S)))}[
          z.1.1 = true] ≤ ε C Qh) :
    S.Extracts ε := by
  intro C Qh computation names hashes
  obtain ⟨ob, made, more⟩ := exists_fixed (Record.next S) (extractionEnd S) (· = true)
    computation ⟨[], []⟩ ∅
  have bound := fixed C Qh ob (made.isQueryBoundP _ C names) (by
    rw [extractionGame_eq] at hashes ⊢
    exact ((made.watched (Record.next S) _).bind fun out =>
      Resolves.refl (extractionEnd S out)).isQueryBoundP _ Qh hashes)
  have lazy : ∀ oa : OracleComp (bspec S) Bool,
      Pr{let z ← randomOracleLoggedRun oa}[z.1.1 = true] = lazyPr (· = true) oa ∅ :=
    fun oa => prEvent_randomOracleLoggedRun_fst oa (· = true)
  rw [lazy, extractionGame_eq] at bound ⊢
  exact more.trans bound

end Extraction

end ZkcFormal.Committed
