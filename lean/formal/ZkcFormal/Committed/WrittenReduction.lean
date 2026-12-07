module

public import ZkcFormal.Committed.CheckedGame

@[expose] public section

/-!
The first term of `commitStep`'s bound: `Pr[CommittedWins ∧ ¬ disagreed] ≤ εw Q`
(`term1_le_written`). A win of the committed game in which no check passed on an opening that
disagrees with the extraction is a win of the written verifier against an adversary built from
the committed one, over a written table whose key holds the committed key beside the tables
that the extraction gives its tokens.
-/


namespace ZkcFormal.Committed
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal Classical

section WrittenReduction
variable {V : Vocabulary} {M : Model V} {Ins InsW Out Code : Type}
  [Fintype Code] [Nonempty Code] {dec : Decoding M Code}
  {T : KeyedTable M Ins dec} {S : Commitment M} {draws : LawDraws M}
  {I : Tokens S Ins InsW}

/-- Direct extensionality and `cacheQuery` helpers on `(ofFn R).QueryCache`. -/
theorem queryCache_ext_fn {D : Type} {R : D → Type}
    {c₁ c₂ : (ofFn R).QueryCache} (h : ∀ t : D, c₁.toFn t = c₂.toFn t) : c₁ = c₂ := by
  ext t a
  rw [h t]

theorem cacheQuery_apply_eq {D : Type} {R : D → Type} [DecidableEq D]
    (c : (ofFn R).QueryCache) (t : D) (u : (ofFn R).Range t) :
    (c.cacheQuery t u) t = some u :=
  QueryCache.cacheQuery_self c t u

theorem cacheQuery_apply_ne {D : Type} {R : D → Type} [DecidableEq D]
    (c : (ofFn R).QueryCache) (t : D) {t' : D} (u : (ofFn R).Range t) (hne : t' ≠ t) :
    (c.cacheQuery t u) t' = c t' :=
  QueryCache.cacheQuery_of_ne c u hne

/-- Inversion of `CountedAtMost` on `.call op k`. -/
theorem countedAtMost_call_inv {counts : ROp M → Bool} {A : Type}
    {op : ROp M} {k : (RSig M).Reply op → Program M A} {n : ℕ}
    (h : CountedAtMost counts n (.call op k)) :
    (counts op = true → 1 ≤ n) ∧
    ∀ r, CountedAtMost counts (if counts op then n - 1 else n) (k r) := by
  generalize hp : (Process.call op k : Program M A) = p at h
  induction h generalizing op k with
  | done _ _ => cases hp
  | halt _ _ => cases hp
  | counted m op' his k' hrest =>
    cases hp
    refine ⟨fun _ => Nat.succ_le_succ (Nat.zero_le m), fun r => ?_⟩
    simpa [his] using hrest r
  | other m op' hnot k' hrest =>
    cases hp
    refine ⟨fun ht => (by rw [ht] at hnot; cases hnot), fun r => ?_⟩
    simpa [hnot] using hrest r
  | more hle _ ih =>
    obtain ⟨h1, h2⟩ := ih hp
    refine ⟨fun ht => Nat.le_trans (h1 ht) hle, fun r => .more ?_ (h2 r)⟩
    split <;> omega

/-! ### 1. View & message pairing / unpairing -/

def viewHasNoPair (I : Tokens S Ins InsW) (view : List (Seen M Code)) : Prop :=
  ∀ e ∈ messagesOf M view, I.unpair e.2.1 = none

def IsGoodKey (T : KeyedTable M Ins dec) (I : Tokens S Ins InsW) (inputs sent : ℕ)
    (k : T.Key) : Prop :=
  ∃ ins view s, k = T.key ins view s ∧ (tokensOf I ins view).length ≤ inputs + sent ∧
    viewHasNoPair I view

def unpairEntry (I : Tokens S Ins InsW) : Seen M Code → Seen M Code
  | .coin site τ x read => .coin site τ x read
  | .message site σ y =>
      match h : I.unpair σ with
      | none => .message site σ y
      | some τ =>
          .message site τ (I.split τ ((I.unpair_iff σ τ).mp h ▸ y)).2

def unpairView (I : Tokens S Ins InsW) (view : List (Seen M Code)) : List (Seen M Code) :=
  view.map (unpairEntry I)

def pairShape (I : Tokens S Ins InsW) (ext : S.Cfg × S.Digest → S.Table) : Shape M → Shape M
  | .coin site => .coin site
  | .message site τ x =>
      match I.config τ with
      | none => .message site τ x
      | some cfg => .message site (I.pair τ) (I.mkPair τ (ext (cfg, I.digest τ x)) x)

def pairEntry (I : Tokens S Ins InsW) (ext : S.Cfg × S.Digest → S.Table) : Seen M Code → Seen M Code
  | .coin site τ x read => .coin site τ x read
  | .message site τ x =>
      match I.config τ with
      | none => .message site τ x
      | some cfg => .message site (I.pair τ) (I.mkPair τ (ext (cfg, I.digest τ x)) x)

def pairView (I : Tokens S Ins InsW) (ext : S.Cfg × S.Digest → S.Table)
    (view : List (Seen M Code)) : List (Seen M Code) :=
  view.map (pairEntry I ext)

def pairMessages (I : Tokens S Ins InsW) (ext : S.Cfg × S.Digest → S.Table)
    (msgs : List ((τ : V.Ty) × M.Val τ)) : List ((τ : V.Ty) × M.Val τ) :=
  msgs.map fun ⟨τ, x⟩ =>
    match I.config τ with
    | none => ⟨τ, x⟩
    | some cfg => ⟨I.pair τ, I.mkPair τ (ext (cfg, I.digest τ x)) x⟩

omit [Fintype Code] [Nonempty Code] in
theorem unpairEntry_pairEntry (ext : S.Cfg × S.Digest → S.Table) (e : Seen M Code)
    (hnp : ∀ site τ x, e = .message site τ x → I.unpair τ = none) :
    unpairEntry I (pairEntry I ext e) = e := by
  cases e with
  | coin site τ x read => rfl
  | message site τ x =>
    dsimp [pairEntry]
    cases hc : I.config τ with
    | none =>
      dsimp [unpairEntry]
      have hnone := hnp site τ x rfl
      split
      · rfl
      · next τ' h => rw [hnone] at h; cases h
    | some cfg =>
      dsimp [unpairEntry]
      have hsome : I.unpair (I.pair τ) = some τ := (I.unpair_iff (I.pair τ) τ).mpr rfl
      split
      · next h => rw [hsome] at h; cases h
      · next τ' h =>
        have hτ : τ' = τ := Option.some.inj (h.symm.trans hsome)
        subst hτ
        simp [I.split_mkPair]

omit [Fintype Code] [Nonempty Code] in
theorem unpairView_pairView (ext : S.Cfg × S.Digest → S.Table) (view : List (Seen M Code))
    (hnp : viewHasNoPair I view) : unpairView I (pairView I ext view) = view := by
  induction view with
  | nil => rfl
  | cons e rest ih =>
    simp only [unpairView, pairView, List.map_cons]
    congr 1
    · refine unpairEntry_pairEntry ext e fun site τ x he => ?_
      subst he
      exact hnp (site, ⟨τ, x⟩) (by simp [messagesOf])
    · apply ih
      intro m hm
      cases e with
      | coin _ _ _ _ => exact hnp m hm
      | message _ _ _ => exact hnp m (List.mem_cons_of_mem _ hm)

omit [Fintype Code] [Nonempty Code] in
theorem shape_pairEntry (ext : S.Cfg × S.Digest → S.Table) (e : Seen M Code) :
    (pairEntry I ext e).shape = pairShape I ext e.shape := by
  cases e with
  | coin _ _ _ _ => rfl
  | message site τ x =>
    dsimp [pairEntry, Seen.shape, pairShape]
    cases I.config τ <;> rfl

omit [Fintype Code] [Nonempty Code] in
theorem map_shape_pairView (ext : S.Cfg × S.Digest → S.Table) (view : List (Seen M Code)) :
    (pairView I ext view).map Seen.shape = (view.map Seen.shape).map (pairShape I ext) := by
  induction view with
  | nil => rfl
  | cons e rest _ => simp [pairView, shape_pairEntry]

omit [Fintype Code] [Nonempty Code] in
theorem pairShape_map_eq_of_agree (ins : Ins) (view : List (Seen M Code))
    {ext₁ ext₂ : S.Cfg × S.Digest → S.Table}
    (h : ∀ tok ∈ tokensOf I ins view, ext₁ tok = ext₂ tok) :
    (view.map Seen.shape).map (pairShape I ext₁) = (view.map Seen.shape).map (pairShape I ext₂) := by
  induction view with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.cons.injEq]
    constructor
    · cases e with
      | coin _ _ _ _ => rfl
      | message site τ x =>
        dsimp [Seen.shape, pairShape]
        cases hc : I.config τ with
        | none => rfl
        | some cfg =>
          have hmem : (cfg, I.digest τ x) ∈ tokensOf I ins (.message site τ x :: rest) := by
            simp [tokensOf, messagesOf, hc]
          simp only [h _ hmem]
    · apply ih
      intro tok htok
      apply h tok
      cases e with
      | coin _ _ _ _ => exact htok
      | message site τ x =>
        simp only [tokensOf, List.mem_append] at htok ⊢
        rcases htok with hin | hmsg
        · exact Or.inl hin
        · right
          simp only [messagesOf, List.filterMap_cons]
          cases I.config τ
          · exact hmsg
          · exact List.mem_cons_of_mem _ hmsg

omit [Fintype Code] [Nonempty Code] in
theorem messagesOf_append (v₁ v₂ : List (Seen M Code)) :
    messagesOf M (v₁ ++ v₂) = messagesOf M v₁ ++ messagesOf M v₂ := by
  induction v₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [messagesOf, ih]

omit [Fintype Code] [Nonempty Code] in
theorem tokensOf_append_message_none (ins : Ins) (view : List (Seen M Code))
    (site : Site) (τ : V.Ty) (x : M.Val τ) (hnone : I.config τ = none) :
    tokensOf I ins (view ++ [.message site τ x]) = tokensOf I ins view := by
  simp [tokensOf, messagesOf_append, messagesOf, hnone]

omit [Fintype Code] [Nonempty Code] in
theorem tokensOf_append_message_some (ins : Ins) (view : List (Seen M Code))
    (site : Site) (τ : V.Ty) (x : M.Val τ) (cfg : S.Cfg) (hsome : I.config τ = some cfg) :
    tokensOf I ins (view ++ [.message site τ x]) = tokensOf I ins view ++ [(cfg, I.digest τ x)] := by
  simp [tokensOf, messagesOf_append, messagesOf, hsome, List.append_assoc]

omit [Fintype Code] [Nonempty Code] in
theorem tokensOf_append_coin (ins : Ins) (view : List (Seen M Code))
    (site : Site) (τ : V.Ty) (x : M.Val τ) (read : List Code) :
    tokensOf I ins (view ++ [.coin site τ x read]) = tokensOf I ins view := by
  simp [tokensOf, messagesOf_append, messagesOf]

/-! ### 2. The written table `writtenTable` (`Tw`) -/

noncomputable def writtenTable (T : KeyedTable M Ins dec) (I : Tokens S Ins InsW) :
    KeyedTable M InsW dec where
  Key := T.Key × InsW × List (Shape M)
  decEq := Classical.decEq _
  key insW viewW s := (T.key (I.forget insW) (unpairView I viewW) s, insW, viewW.map Seen.shape)
  site p := T.site p.1
  site_key insW viewW s := T.site_key (I.forget insW) (unpairView I viewW) s

omit [Fintype Code] [Nonempty Code] in
theorem writtenTable_determines (T : KeyedTable M Ins dec) (I : Tokens S Ins InsW) :
    (writtenTable T I).Determines := by
  intro insW insW' viewW viewW' s s' heq
  have hs := congrArg (writtenTable T I).site heq
  rw [(writtenTable T I).site_key, (writtenTable T I).site_key] at hs
  exact ⟨congrArg (fun p => p.2.1) heq, congrArg (fun p => p.2.2) heq, hs⟩

/-! ### 3. Deterministic key translation `goodTwKey` -/

noncomputable def goodTwKey (T : KeyedTable M Ins dec) (I : Tokens S Ins InsW) (inputs sent : ℕ)
    (k : T.Key) (rec : Record S) (h : IsGoodKey T I inputs sent k) :
    (writtenTable T I).Key :=
  let ins := Classical.choose h
  let view := Classical.choose (Classical.choose_spec h)
  (k, I.beside ins rec.extraction, (view.map Seen.shape).map (pairShape I rec.extraction))

omit [Fintype Code] [Nonempty Code] in
theorem goodTwKey_eq_of_witness (hDet : T.Determines) {inputs sent : ℕ}
    {k : T.Key} (h : IsGoodKey T I inputs sent k)
    {ins : Ins} {view : List (Seen M Code)} {s : Site}
    (hk : k = T.key ins view s) (rec : Record S) :
    goodTwKey T I inputs sent k rec h =
      (k, I.beside ins rec.extraction, (view.map Seen.shape).map (pairShape I rec.extraction)) := by
  unfold goodTwKey
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨s₀, hk₀, _, _⟩ := hspec
  obtain ⟨hins, hsh, _⟩ := hDet _ ins _ view s₀ s (hk₀.symm.trans hk)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact congrArg (fun x => I.beside x rec.extraction) hins
  · exact congrArg (List.map (pairShape I rec.extraction)) hsh

omit [Fintype Code] [Nonempty Code] in
theorem goodTwKey_eq_of_extends (hDet : T.Determines) {inputs sent : ℕ}
    {holds : T.Key → List (S.Cfg × S.Digest)}
    (hholds : ∀ ins view s, holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ inputs + sent then tokensOf I ins view else [])
    {k : T.Key} (h : IsGoodKey T I inputs sent k)
    {r r' : Record S} (hext : r.Extends r')
    (hmarked : ∀ tok ∈ holds k, r.marks.any (fun m => decide (m.1 = tok)) = true) :
    goodTwKey T I inputs sent k r' h = goodTwKey T I inputs sent k r h := by
  rcases h with ⟨ins, view, s, hk, hlen, hnp⟩
  have hg : IsGoodKey T I inputs sent k := ⟨ins, view, s, hk, hlen, hnp⟩
  rw [goodTwKey_eq_of_witness hDet hg hk r', goodTwKey_eq_of_witness hDet hg hk r]
  have hholds_k : holds k = tokensOf I ins view := by
    rw [hk, hholds, ite_eq_left_iff.mpr (fun hn => absurd hlen hn)]
  have hagree : ∀ tok ∈ tokensOf I ins view, r'.extraction tok = r.extraction tok := by
    intro tok htok
    exact Record.extraction_eq_of_extends hext (hmarked tok (hholds_k ▸ htok))
  have hins : I.beside ins r'.extraction = I.beside ins r.extraction :=
    I.beside_inputs ins r'.extraction r.extraction fun tok htok =>
      hagree tok (List.mem_append_left _ htok)
  have hsh := pairShape_map_eq_of_agree ins view hagree
  rw [hins, hsh]

omit [Fintype Code] [Nonempty Code] in
theorem goodTwKey_eq_twKey (hDet : T.Determines) {inputs sent : ℕ}
    {ins : Ins} {view : List (Seen M Code)} (s : Site)
    (hlen : (tokensOf I ins view).length ≤ inputs + sent) (hnp : viewHasNoPair I view)
    (rec : Record S) :
    let h : IsGoodKey T I inputs sent (T.key ins view s) := ⟨ins, view, s, rfl, hlen, hnp⟩
    goodTwKey T I inputs sent (T.key ins view s) rec h =
      (writtenTable T I).key (I.beside ins rec.extraction) (pairView I rec.extraction view) s := by
  intro h
  rw [goodTwKey_eq_of_witness hDet h rfl rec]
  simp only [writtenTable, I.forget_beside, unpairView_pairView _ _ hnp, map_shape_pairView]

/-! ### 4. The written adversary `advW` (explicit `StateT` form for `rfl` unfolding) -/

structure WState (T : KeyedTable M Ins dec) (S : Commitment M) where
  hCache : (ofFn fun _ : S.Query => S.Reply).QueryCache
  junkCache : (ofFn T.Cell).QueryCache
  record : Record S

noncomputable def advWImpl (T : KeyedTable M Ins dec) (S : Commitment M)
    (I : Tokens S Ins InsW) (holds : T.Key → List (S.Cfg × S.Digest)) (inputs sent : ℕ) :
    QueryImpl (cspec T S) (StateT (WState T S) (OracleComp (writtenTable T I).spec)) :=
  ⟨fun
    | .inl n => fun st =>
        (fun u => (u, st)) <$> liftM ((writtenTable T I).spec.query (.inl n))
    | .inr (.inr q) => fun st =>
        match st.hCache q with
        | some r => pure (r, { st with record := { st.record with log := st.record.log ++ [(q, (r : S.Reply))] } })
        | none =>
            (fun r : S.Reply => (r, { st with
              hCache := st.hCache.cacheQuery q r
              record := { st.record with log := st.record.log ++ [(q, r)] } })) <$>
              liftComp ($ᵗ S.Reply) (writtenTable T I).spec
    | .inr (.inl k) => fun st =>
        let st1 : WState T S := { st with record := st.record.mark (holds k) }
        if hk : IsGoodKey T I inputs sent k then
          let twk := goodTwKey T I inputs sent k st1.record hk
          (fun u => (u, st1)) <$> liftM ((writtenTable T I).spec.query (.inr twk))
        else
          match st1.junkCache k with
          | some u => pure (u, st1)
          | none =>
              (fun u => (u, { st1 with junkCache := st1.junkCache.cacheQuery k u })) <$>
                liftComp ($ᵗ (T.Cell k)) (writtenTable T I).spec⟩

noncomputable def advW (T : KeyedTable M Ins dec) (S : Commitment M)
    (I : Tokens S Ins InsW) (holds : T.Key → List (S.Cfg × S.Digest)) (inputs sent : ℕ)
    (adversary : OracleComp (cspec T S) (Claim M Ins)) :
    OracleComp (writtenTable T I).spec (Claim M InsW) := do
  let res ← (simulateQ (advWImpl T S I holds inputs sent) adversary).run ⟨∅, ∅, ⟨[], []⟩⟩
  pure (I.beside res.1.1 res.2.record.extraction, pairMessages I res.2.record.extraction res.1.2)

theorem isQueryBoundP_advWImpl (holds : T.Key → List (S.Cfg × S.Digest)) (inputs sent : ℕ)
    {A : Type} (oa : OracleComp (cspec T S) A) (Q : ℕ) (st : WState T S)
    (hQ : IsQueryBoundP oa (isTableQuery ·) Q) :
    IsQueryBoundP ((simulateQ (advWImpl T S I holds inputs sent) oa).run st) (·.isRight) Q := by
  induction oa using OracleComp.inductionOn generalizing Q st with
  | pure a => simp [IsQueryBoundP]
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    obtain ⟨hcan, hnext⟩ := hQ
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with n | k | hq
    · have hn : isTableQuery (T := T) (S := S) (.inl n) = false := rfl
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at hnext
      change IsQueryBoundP (((fun u => (u, st)) <$>
        liftM ((writtenTable T I).spec.query (.inl n))) >>=
        fun p => (simulateQ (advWImpl T S I holds inputs sent) (next p.1)).run p.2) (·.isRight) Q
      rw [bind_map_left, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun u => ih u Q st (hnext u)⟩
    · have hk : isTableQuery (T := T) (S := S) (.inr (.inl k)) = true := rfl
      simp only [hk, ↓reduceIte] at hcan hnext
      have hpos : 0 < Q := hcan.resolve_left (by simp)
      set st1 : WState T S := { st with record := st.record.mark (holds k) }
      by_cases hgood : IsGoodKey T I inputs sent k
      · change IsQueryBoundP ((if hk' : IsGoodKey T I inputs sent k then
            (fun u => (u, st1)) <$>
              liftM ((writtenTable T I).spec.query (.inr (goodTwKey T I inputs sent k st1.record hk')))
          else _) >>= fun p => (simulateQ (advWImpl T S I holds inputs sent) (next p.1)).run p.2)
          (·.isRight) Q
        simp only [hgood, ↓reduceDIte, bind_map_left]
        erw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr hpos, fun u => ih u (Q - 1) st1 (hnext u)⟩
      · change IsQueryBoundP ((if hk' : IsGoodKey T I inputs sent k then _ else
            match st1.junkCache k with
            | some u => pure (u, st1)
            | none => (fun u => (u, { st1 with junkCache := st1.junkCache.cacheQuery k u })) <$>
                liftComp ($ᵗ (T.Cell k)) (writtenTable T I).spec) >>=
          fun p => (simulateQ (advWImpl T S I holds inputs sent) (next p.1)).run p.2) (·.isRight) Q
        simp only [hgood, ↓reduceDIte]
        cases st1.junkCache k with
        | some u =>
          rw [pure_bind]
          exact (ih u (Q - 1) st1 (hnext u)).mono (Nat.sub_le Q 1)
        | none =>
          rw [bind_map_left]
          have h0 : IsQueryBoundP
              (liftComp ($ᵗ (T.Cell k)) (writtenTable T I).spec :
                OracleComp (writtenTable T I).spec (T.Cell k)) (·.isRight) 0 :=
            isQueryBoundP_liftM_isRight ($ᵗ (T.Cell k))
          have h1 := isQueryBoundP_bind h0 (fun u _ =>
            (ih u (Q - 1) { st1 with junkCache := st1.junkCache.cacheQuery k u } (hnext u)).mono
              (Nat.sub_le Q 1))
          simpa using h1
    · have hh : isTableQuery (T := T) (S := S) (.inr (.inr hq)) = false := rfl
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at hnext
      change IsQueryBoundP ((match st.hCache hq with
          | some r => pure (r, { st with record := { st.record with log := st.record.log ++ [(hq, (r : S.Reply))] } })
          | none => (fun r : S.Reply => (r, { st with
              hCache := st.hCache.cacheQuery hq r
              record := { st.record with log := st.record.log ++ [(hq, r)] } })) <$>
              liftComp ($ᵗ S.Reply) (writtenTable T I).spec) >>=
        fun p => (simulateQ (advWImpl T S I holds inputs sent) (next p.1)).run p.2) (·.isRight) Q
      cases st.hCache hq with
      | some r =>
        rw [pure_bind]
        exact ih r Q { st with record := { st.record with log := st.record.log ++ [(hq, (r : S.Reply))] } } (hnext r)
      | none =>
        rw [bind_map_left]
        have h0 : IsQueryBoundP
            (liftComp ($ᵗ S.Reply) (writtenTable T I).spec :
              OracleComp (writtenTable T I).spec S.Reply) (·.isRight) 0 :=
          isQueryBoundP_liftM_isRight ($ᵗ S.Reply)
        have h1 := isQueryBoundP_bind h0 (fun r _ =>
          ih r Q { st with
            hCache := st.hCache.cacheQuery hq r
            record := { st.record with log := st.record.log ++ [(hq, r)] } } (hnext r))
        simpa using h1

theorem isQueryBoundP_advW (holds : T.Key → List (S.Cfg × S.Digest)) (inputs sent : ℕ)
    (adversary : OracleComp (cspec T S) (Claim M Ins)) (Q : ℕ)
    (hQ : IsQueryBoundP adversary (isTableQuery ·) Q) :
    IsQueryBoundP (advW T S I holds inputs sent adversary) (·.isRight) Q := by
  unfold advW
  have h1 := isQueryBoundP_bind
    (isQueryBoundP_advWImpl (I := I) holds inputs sent adversary Q ⟨∅, ∅, ⟨[], []⟩⟩ hQ)
    (fun (res : Claim M Ins × WState T S) _ =>
      (by simp [IsQueryBoundP] : IsQueryBoundP
        (pure (I.beside res.1.1 res.2.record.extraction,
          pairMessages I res.2.record.extraction res.1.2) :
          OracleComp (writtenTable T I).spec (Claim M InsW))
        (·.isRight) 0))
  simpa using h1

/-! ### 5. Exact cache-splitting correspondence across `adversary` -/

def GoodMarked (T : KeyedTable M Ins dec) (S : Commitment M) (I : Tokens S Ins InsW)
    (holds : T.Key → List (S.Cfg × S.Digest)) (inputs sent : ℕ)
    (c : (ofFn (CCell T S)).QueryCache) (rec : Record S) : Prop :=
  ∀ k : T.Key, IsGoodKey T I inputs sent k → c (.inl k) ≠ none →
    ∀ tok ∈ holds k, rec.marks.any (fun m => decide (m.1 = tok)) = true

omit [Fintype Code] [Nonempty Code] in
theorem goodMarked_empty (holds : T.Key → List (S.Cfg × S.Digest)) (inputs sent : ℕ) :
    GoodMarked T S I holds inputs sent ∅ ⟨[], []⟩ := by
  intro k _ hne; exact absurd rfl hne

def splitHCache (c : (ofFn (CCell T S)).QueryCache) :
    (ofFn fun _ : S.Query => S.Reply).QueryCache :=
  .ofFn fun q => c (.inr q)

noncomputable def splitJunkCache (T : KeyedTable M Ins dec) (S : Commitment M)
    (I : Tokens S Ins InsW) (inputs sent : ℕ) (c : (ofFn (CCell T S)).QueryCache) :
    (ofFn T.Cell).QueryCache :=
  .ofFn fun k => if IsGoodKey T I inputs sent k then none else c (.inl k)

noncomputable def splitTwCache (T : KeyedTable M Ins dec) (S : Commitment M)
    (I : Tokens S Ins InsW) (inputs sent : ℕ)
    (c : (ofFn (CCell T S)).QueryCache) (rec : Record S) :
    (ofFn (writtenTable T I).Cell).QueryCache :=
  .ofFn fun twk =>
    if ∃ hk : IsGoodKey T I inputs sent twk.1, twk = goodTwKey T I inputs sent twk.1 rec hk
    then c (.inl twk.1) else none

noncomputable def mapAdvOut (T : KeyedTable M Ins dec) (S : Commitment M)
    (I : Tokens S Ins InsW) (inputs sent : ℕ) {A : Type} :
    (A × Record S) × (ofFn (CCell T S)).QueryCache →
      (A × WState T S) × (ofFn (writtenTable T I).Cell).QueryCache
  | ((a, rec), c) =>
      ((a, ⟨splitHCache c, splitJunkCache T S I inputs sent c, rec⟩),
        splitTwCache T S I inputs sent c rec)

omit [Fintype Code] [Nonempty Code] in
theorem splitTwCache_eq_of_extends (hDet : T.Determines) {inputs sent : ℕ}
    {holds : T.Key → List (S.Cfg × S.Digest)}
    (hholds : ∀ ins view s, holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ inputs + sent then tokensOf I ins view else [])
    {c : (ofFn (CCell T S)).QueryCache} {r r' : Record S}
    (hgm : GoodMarked T S I holds inputs sent c r) (hext : r.Extends r') :
    splitTwCache T S I inputs sent c r' = splitTwCache T S I inputs sent c r := by
  apply queryCache_ext_fn; intro twk
  simp only [splitTwCache, QueryCache.toFn_ofFn]
  by_cases h1 : ∃ hk : IsGoodKey T I inputs sent twk.1, twk = goodTwKey T I inputs sent twk.1 r' hk
  · simp only [h1, ↓reduceIte]
    obtain ⟨hk, htwk⟩ := h1
    cases hc : c (.inl twk.1) with
    | none =>
      by_cases h2 : ∃ hk' : IsGoodKey T I inputs sent twk.1,
          twk = goodTwKey T I inputs sent twk.1 r hk'
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, ↓reduceIte]; rfl
    | some u =>
      have heq := goodTwKey_eq_of_extends hDet hholds hk hext (hgm twk.1 hk (by simp [hc]))
      have h2 : ∃ hk' : IsGoodKey T I inputs sent twk.1,
          twk = goodTwKey T I inputs sent twk.1 r hk' := ⟨hk, htwk.trans heq⟩
      simp only [h2, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ∃ hk : IsGoodKey T I inputs sent twk.1,
        twk = goodTwKey T I inputs sent twk.1 r hk
    · simp only [h2, ↓reduceIte]
      obtain ⟨hk, htwk⟩ := h2
      cases hc : c (.inl twk.1) with
      | none => rfl
      | some u =>
        have heq := goodTwKey_eq_of_extends hDet hholds hk hext (hgm twk.1 hk (by simp [hc]))
        exact absurd ⟨hk, htwk.trans heq.symm⟩ h1
    · simp only [h2, ↓reduceIte]

omit [Fintype Code] [Nonempty Code] in
theorem splitTwCache_cacheQuery_good (hDet : T.Determines) {inputs sent : ℕ}
    {holds : T.Key → List (S.Cfg × S.Digest)}
    (hholds : ∀ ins view s, holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ inputs + sent then tokensOf I ins view else [])
    {c : (ofFn (CCell T S)).QueryCache} {r : Record S}
    (hgm : GoodMarked T S I holds inputs sent c r)
    {k : T.Key} (hk : IsGoodKey T I inputs sent k) (u : T.Cell k) :
    let r' := r.mark (holds k)
    splitTwCache T S I inputs sent (c.cacheQuery (.inl k) u) r' =
      (splitTwCache T S I inputs sent c r).cacheQuery (goodTwKey T I inputs sent k r' hk) u := by
  intro r'
  rw [← splitTwCache_eq_of_extends hDet hholds hgm (Record.extends_mark r (holds k))]
  apply queryCache_ext_fn; intro twk
  by_cases htw : twk = goodTwKey T I inputs sent k r' hk
  · subst htw
    change (if ∃ hk' : IsGoodKey T I inputs sent k,
        goodTwKey T I inputs sent k r' hk = goodTwKey T I inputs sent k r' hk'
      then (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) (.inl k) else none) =
      ((splitTwCache T S I inputs sent c r').cacheQuery
        (goodTwKey T I inputs sent k r' hk) (u : (writtenTable T I).Cell (goodTwKey T I inputs sent k r' hk)))
        (goodTwKey T I inputs sent k r' hk)
    rw [ite_eq_left ⟨hk, rfl⟩]
    simp [QueryCache.cacheQuery, Function.update]; rfl
  · change (splitTwCache T S I inputs sent (c.cacheQuery (.inl k) u) r') twk =
      ((splitTwCache T S I inputs sent c r').cacheQuery (goodTwKey T I inputs sent k r' hk) u) twk
    rw [cacheQuery_apply_ne (splitTwCache T S I inputs sent c r')
        (goodTwKey T I inputs sent k r' hk) u htw]
    change (if ∃ hk' : IsGoodKey T I inputs sent twk.1, twk = goodTwKey T I inputs sent twk.1 r' hk'
      then (c.cacheQuery (.inl k) u) (.inl twk.1) else none) =
      (if ∃ hk' : IsGoodKey T I inputs sent twk.1, twk = goodTwKey T I inputs sent twk.1 r' hk'
      then c (.inl twk.1) else none)
    by_cases hk1 : twk.1 = k
    · have hnot : ¬ ∃ hk' : IsGoodKey T I inputs sent twk.1,
          twk = goodTwKey T I inputs sent twk.1 r' hk' := by
        rintro ⟨hk', heq⟩
        apply htw
        cases twk with | mk k1 rest =>
          dsimp at hk1 heq
          subst hk1
          exact heq
      simp only [hnot, ↓reduceIte]
    · have hne : (Sum.inl twk.1 : CKey T S) ≠ Sum.inl k := fun e => hk1 (Sum.inl.inj e)
      by_cases h1 : ∃ hk' : IsGoodKey T I inputs sent twk.1,
          twk = goodTwKey T I inputs sent twk.1 r' hk'
      · simp only [h1, ↓reduceIte]
        exact cacheQuery_apply_ne c (.inl k) u hne
      · simp only [h1, ↓reduceIte]

theorem romImpl_run_state_inl {D σ : Type} {R : D → Type} [DecidableEq D]
    [∀ d, SampleableType (R d)] (n : ℕ) (s : σ) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl
        ((liftM ((unifSpec + ofFn R).query (.inl n)) :
          StateT σ (OracleComp (unifSpec + ofFn R)) (Fin (n + 1))).run s)).run c =
      (fun u => ((u, s), c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  change (simulateQ (ofFn R).romImpl
      (liftM ((unifSpec + ofFn R).query (.inl n)) >>= fun a => pure (a, s))).run c = _
  rw [simulateQ_bind, StateT.run_bind, romImpl_query_inl]
  simp [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp]

theorem romImpl_run_state_inr {D σ : Type} {R : D → Type} [DecidableEq D]
    [∀ d, SampleableType (R d)] (d : D) (s : σ) (c : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl
        ((liftM ((unifSpec + ofFn R).query (.inr d)) :
          StateT σ (OracleComp (unifSpec + ofFn R)) (R d)).run s)).run c =
      (fun p => ((p.1, s), p.2)) <$> ((ofFn R).randomOracle d).run c := by
  change (simulateQ (ofFn R).romImpl
      (liftM ((unifSpec + ofFn R).query (.inr d)) >>= fun a => pure (a, s))).run c = _
  rw [simulateQ_bind, StateT.run_bind, romImpl_query_inr]
  simp [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp]

theorem advW_sim_eq_and_goodMarked (hDet : T.Determines) {inputs sent : ℕ}
    {holds : T.Key → List (S.Cfg × S.Digest)}
    (hholds : ∀ ins view s, holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ inputs + sent then tokensOf I ins view else [])
    {A : Type} (oa : OracleComp (cspec T S) A)
    (rec : Record S) (c : (ofFn (CCell T S)).QueryCache)
    (hgm : GoodMarked T S I holds inputs sent c rec) :
    mapAdvOut T S I inputs sent <$>
      (simulateQ (ofFn (CCell T S)).romImpl ((simulateQ (watch T S holds) oa).run rec)).run c =
      (simulateQ (ofFn (writtenTable T I).Cell).romImpl
        ((simulateQ (advWImpl T S I holds inputs sent) oa).run
          ⟨splitHCache c, splitJunkCache T S I inputs sent c, rec⟩)).run
        (splitTwCache T S I inputs sent c rec) ∧
    ∀ z ∈ support ((simulateQ (ofFn (CCell T S)).romImpl
        ((simulateQ (watch T S holds) oa).run rec)).run c),
      GoodMarked T S I holds inputs sent z.2 z.1.2 ∧ rec.Extends z.1.2 := by
  induction oa using OracleComp.inductionOn generalizing rec c with
  | pure a =>
    refine ⟨by simp [mapAdvOut], ?_⟩
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hgm, Record.extends_refl rec⟩
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with n | k | hq
    · -- Uniform draw
      have hlhs := romImpl_run_state_inl (R := CCell T S) n rec c
      have hrhs : (simulateQ (ofFn (writtenTable T I).Cell).romImpl
          ((advWImpl T S I holds inputs sent (.inl n)).run
            ⟨splitHCache c, splitJunkCache T S I inputs sent c, rec⟩)).run
            (splitTwCache T S I inputs sent c rec) =
          (fun u => ((u, ⟨splitHCache c, splitJunkCache T S I inputs sent c, rec⟩),
            splitTwCache T S I inputs sent c rec)) <$>
            (unifSpec.query n : ProbComp (Fin (n + 1))) := by
        change (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            ((fun u => (u, WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec)) <$>
              liftM ((writtenTable T I).spec.query (.inl n)))).run
              (splitTwCache T S I inputs sent c rec) = _
        rw [simulateQ_map, StateT.run_map, romImpl_query_inl]
        simp [map_eq_bind_pure_comp, bind_assoc]
      constructor
      · rw [map_bind]
        erw [hlhs, hrhs]
        rw [bind_map_left, bind_map_left]
        exact bind_congr fun u => (ih u rec c hgm).1
      · intro z hz
        erw [hlhs] at hz
        rw [bind_map_left, mem_support_bind_iff] at hz
        obtain ⟨u, _, hzu⟩ := hz
        exact (ih u rec c hgm).2 z hzu
    · -- Table query `k`
      set rec' := rec.mark (holds k)
      have hext1 : rec.Extends rec' := Record.extends_mark rec (holds k)
      have hgm1 : GoodMarked T S I holds inputs sent c rec' := by
        intro k' hk' hne tok htok
        have hm := hgm k' hk' hne tok htok
        rw [List.any_eq_true] at hm ⊢
        obtain ⟨m, hmem, hp⟩ := hm
        exact ⟨m, Record.marks_subset_mark rec (holds k) m hmem, hp⟩
      have hlhs : (simulateQ (ofFn (CCell T S)).romImpl
          ((watch T S holds (.inr (.inl k))).run rec)).run c =
          (fun p => ((p.1, rec'), p.2)) <$> ((ofFn (CCell T S)).randomOracle (.inl k)).run c := by
        dsimp [watch]
        simp only [pure_bind]
        exact romImpl_run_state_inr (R := CCell T S) (.inl k) rec' c
      by_cases hgood : IsGoodKey T I inputs sent k
      · set twk := goodTwKey T I inputs sent k rec' hgood
        have htw_eq : splitTwCache T S I inputs sent c rec' = splitTwCache T S I inputs sent c rec :=
          splitTwCache_eq_of_extends hDet hholds hgm hext1
        have hrhs : (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            ((advWImpl T S I holds inputs sent (.inr (.inl k))).run
              ⟨splitHCache c, splitJunkCache T S I inputs sent c, rec⟩)).run
              (splitTwCache T S I inputs sent c rec) =
            (fun p => ((p.1, ⟨splitHCache c, splitJunkCache T S I inputs sent c, rec'⟩), p.2)) <$>
              ((ofFn (writtenTable T I).Cell).randomOracle twk).run
                (splitTwCache T S I inputs sent c rec) := by
          have hrun : (advWImpl T S I holds inputs sent (.inr (.inl k))).run
                (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec) =
              (fun u : T.Cell k => (u, WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec')) <$>
                (liftM ((writtenTable T I).spec.query (.inr twk)) :
                  OracleComp (writtenTable T I).spec (T.Cell k)) := by
            unfold advWImpl
            dsimp only [StateT.run]
            simp only [hgood, ↓reduceDIte]
            rfl
          rw [hrun]
          erw [simulateQ_map, StateT.run_map, romImpl_query_inr twk (splitTwCache T S I inputs sent c rec)]
          rfl
        cases hck : c (.inl k) with
        | some u =>
          have htw_some : (splitTwCache T S I inputs sent c rec) twk = some u := by
            rw [← htw_eq]
            change (if ∃ hk' : IsGoodKey T I inputs sent k,
                twk = goodTwKey T I inputs sent k rec' hk'
              then c (.inl k) else none) = some u
            rw [ite_eq_left ⟨hgood, rfl⟩, hck]
          have hstepL : ((ofFn (CCell T S)).randomOracle (.inl k)).run c = pure (u, c) := by
            rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hck]
          have hstepR : ((ofFn (writtenTable T I).Cell).randomOracle twk).run
              (splitTwCache T S I inputs sent c rec) =
              pure (u, splitTwCache T S I inputs sent c rec) := by
            rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ htw_some]
            rfl
          constructor
          · rw [map_bind]
            erw [hlhs, hrhs, hstepL, hstepR]
            simp only [map_pure, pure_bind]
            rw [← htw_eq]
            exact (ih u rec' c hgm1).1
          · intro z hz
            erw [hlhs, hstepL] at hz
            simp only [map_pure, pure_bind] at hz
            obtain ⟨hgm2, hext2⟩ := (ih u rec' c hgm1).2 z hz
            exact ⟨hgm2, Record.extends_trans hext1 hext2⟩
        | none =>
          have htw_none : (splitTwCache T S I inputs sent c rec) twk = none := by
            rw [← htw_eq]
            change (if ∃ hk' : IsGoodKey T I inputs sent k,
                twk = goodTwKey T I inputs sent k rec' hk'
              then c (.inl k) else none) = none
            rw [ite_eq_left ⟨hgood, rfl⟩, hck]
          have hstepL : ((ofFn (CCell T S)).randomOracle (.inl k)).run c =
              (fun u => (u, c.cacheQuery (.inl k) u)) <$> ($ᵗ (T.Cell k)) := by
            rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hck]; rfl
          have hstepR : ((ofFn (writtenTable T I).Cell).randomOracle twk).run
              (splitTwCache T S I inputs sent c rec) =
              (fun u => (u, (splitTwCache T S I inputs sent c rec).cacheQuery twk u)) <$>
                ($ᵗ (T.Cell k)) := by
            rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ htw_none]; rfl
          have hgm_u : ∀ u : T.Cell k,
              GoodMarked T S I holds inputs sent (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) rec' := by
            intro u k' hk' hne tok htok
            by_cases heq : k' = k
            · subst heq
              exact Record.marked_after_mark rec (holds k') htok
            · have hne' : (Sum.inl k' : CKey T S) ≠ Sum.inl k := fun e => heq (Sum.inl.inj e)
              rw [cacheQuery_apply_ne c (.inl k) u hne'] at hne
              exact hgm1 k' hk' hne tok htok
          have hsh_u : ∀ u : T.Cell k,
              splitHCache (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) = splitHCache c := by
            intro u; apply queryCache_ext_fn; intro q
            exact cacheQuery_apply_ne c (.inl k) u Sum.inr_ne_inl
          have hsj_u : ∀ u : T.Cell k,
              splitJunkCache T S I inputs sent (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) =
                splitJunkCache T S I inputs sent c := by
            intro u; apply queryCache_ext_fn; intro k'
            simp only [splitJunkCache, QueryCache.toFn_ofFn]
            by_cases hk' : IsGoodKey T I inputs sent k'
            · simp only [hk', ↓reduceIte]
            · have hne : (Sum.inl k' : CKey T S) ≠ Sum.inl k := fun e =>
                hk' (Sum.inl.inj e ▸ hgood)
              simp only [hk', ↓reduceIte]
              exact cacheQuery_apply_ne c (.inl k) u hne
          constructor
          · rw [map_bind]
            erw [hlhs, hrhs, hstepL, hstepR]
            have hbindR : ∀ {α β γ δ : Type} (mx : ProbComp α) (f : α → β) (g : β → γ)
                (h : γ → ProbComp δ),
                (((g <$> (f <$> mx)) >>= h)) = mx >>= fun a => h (g (f a)) := by
              intro α β γ δ mx f g h
              rw [bind_map_left, bind_map_left]
            erw [hbindR ($ᵗ (T.Cell k)), hbindR ($ᵗ (T.Cell k))]
            refine bind_congr fun u => ?_
            have h1 := (ih u rec' (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) (hgm_u u)).1
            rw [hsh_u u, hsj_u u, splitTwCache_cacheQuery_good hDet hholds hgm hgood u] at h1
            exact h1
          · intro z hz
            erw [hlhs, hstepL] at hz
            have hbindR : ∀ {α β γ δ : Type} (mx : ProbComp α) (f : α → β) (g : β → γ)
                (h : γ → ProbComp δ),
                (((g <$> (f <$> mx)) >>= h)) = mx >>= fun a => h (g (f a)) := by
              intro α β γ δ mx f g h
              rw [bind_map_left, bind_map_left]
            erw [hbindR ($ᵗ (T.Cell k))] at hz
            erw [mem_support_bind_iff] at hz
            obtain ⟨u, _, hzu⟩ := hz
            obtain ⟨hgm2, hext2⟩ := (ih u rec' (c.cacheQuery (.inl k) (u : CCell T S (.inl k)))
              (hgm_u u)).2 z hzu
            exact ⟨hgm2, Record.extends_trans hext1 hext2⟩
      · -- Non-good (junk) table key
        have htw_eq : splitTwCache T S I inputs sent c rec' = splitTwCache T S I inputs sent c rec :=
          splitTwCache_eq_of_extends hDet hholds hgm hext1
        have hjunk : (splitJunkCache T S I inputs sent c) k = c (.inl k) := by
          simp [splitJunkCache, hgood]; rfl
        cases hck : c (.inl k) with
        | some u =>
          have hstepL : ((ofFn (CCell T S)).randomOracle (.inl k)).run c = pure (u, c) := by
            rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hck]
          have hrhs : (simulateQ (ofFn (writtenTable T I).Cell).romImpl
              ((advWImpl T S I holds inputs sent (.inr (.inl k))).run
                (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec))).run
                (splitTwCache T S I inputs sent c rec) =
              pure ((u, WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec'),
                splitTwCache T S I inputs sent c rec) := by
            have hrun : (advWImpl T S I holds inputs sent (.inr (.inl k))).run
                  (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec) =
                pure (u, WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec') := by
              unfold advWImpl
              dsimp only [StateT.run]
              simp only [hgood, ↓reduceDIte, hjunk, hck]
              rfl
            rw [hrun, simulateQ_pure, StateT.run_pure]
          constructor
          · rw [map_bind]
            erw [hlhs, hrhs, hstepL]
            simp only [map_pure, pure_bind]
            rw [← htw_eq]
            exact (ih u rec' c hgm1).1
          · intro z hz
            erw [hlhs, hstepL] at hz
            simp only [map_pure, pure_bind] at hz
            obtain ⟨hgm2, hext2⟩ := (ih u rec' c hgm1).2 z hz
            exact ⟨hgm2, Record.extends_trans hext1 hext2⟩
        | none =>
          have hstepL : ((ofFn (CCell T S)).randomOracle (.inl k)).run c =
              (fun u => (u, c.cacheQuery (.inl k) u)) <$> ($ᵗ (T.Cell k)) := by
            rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hck]; rfl
          have hrhs : (simulateQ (ofFn (writtenTable T I).Cell).romImpl
              ((advWImpl T S I holds inputs sent (.inr (.inl k))).run
                (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec))).run
                (splitTwCache T S I inputs sent c rec) =
              (fun u => ((u, WState.mk (splitHCache c) ((splitJunkCache T S I inputs sent c).cacheQuery k u)
                rec'), splitTwCache T S I inputs sent c rec)) <$> ($ᵗ (T.Cell k)) := by
            have hrun : (advWImpl T S I holds inputs sent (.inr (.inl k))).run
                  (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec) =
                (fun u => (u, WState.mk (splitHCache c) ((splitJunkCache T S I inputs sent c).cacheQuery k u)
                  rec')) <$> liftComp ($ᵗ (T.Cell k)) (writtenTable T I).spec := by
              unfold advWImpl
              dsimp only [StateT.run]
              simp only [hgood, ↓reduceDIte, hjunk, hck]
              rfl
            rw [hrun]
            erw [simulateQ_map, StateT.run_map, romImpl_liftComp]
            simp [map_eq_bind_pure_comp, bind_assoc]
          have hgm_u : ∀ u : T.Cell k,
              GoodMarked T S I holds inputs sent (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) rec' := by
            intro u k' hk' hne tok htok
            have hne' : (Sum.inl k' : CKey T S) ≠ Sum.inl k := fun e =>
              hgood (Sum.inl.inj e ▸ hk')
            rw [cacheQuery_apply_ne c (.inl k) u hne'] at hne
            exact hgm1 k' hk' hne tok htok
          have hsh_u : ∀ u : T.Cell k,
              splitHCache (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) = splitHCache c := by
            intro u; apply queryCache_ext_fn; intro q
            exact cacheQuery_apply_ne c (.inl k) u Sum.inr_ne_inl
          have hsj_u : ∀ u : T.Cell k,
              splitJunkCache T S I inputs sent (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) =
                (splitJunkCache T S I inputs sent c).cacheQuery k u := by
            intro u; apply queryCache_ext_fn; intro k'
            by_cases heq : k' = k
            · subst heq
              change (if IsGoodKey T I inputs sent k' then none
                else (c.cacheQuery (.inl k') (u : CCell T S (.inl k'))) (.inl k')) =
                ((splitJunkCache T S I inputs sent c).cacheQuery k' u) k'
              rw [ite_eq_right hgood]
              simp [QueryCache.cacheQuery, Function.update]
            · rw [cacheQuery_apply_ne (splitJunkCache T S I inputs sent c) k u heq]
              simp only [splitJunkCache, QueryCache.ofFn_apply]
              have hne : (Sum.inl k' : CKey T S) ≠ Sum.inl k := fun e => heq (Sum.inl.inj e)
              by_cases hk' : IsGoodKey T I inputs sent k'
              · simp only [hk', ↓reduceIte]
              · simp only [hk', ↓reduceIte]
                exact cacheQuery_apply_ne c (.inl k) u hne
          have htw_u : ∀ u : T.Cell k,
              splitTwCache T S I inputs sent (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) rec' =
                splitTwCache T S I inputs sent c rec := by
            intro u
            rw [← htw_eq]
            apply queryCache_ext_fn; intro twk
            simp only [splitTwCache, QueryCache.toFn_ofFn]
            by_cases h1 : ∃ hk' : IsGoodKey T I inputs sent twk.1,
                twk = goodTwKey T I inputs sent twk.1 rec' hk'
            · simp only [h1, ↓reduceIte]
              obtain ⟨hk', _⟩ := h1
              have hne : (Sum.inl twk.1 : CKey T S) ≠ Sum.inl k := fun e =>
                hgood (Sum.inl.inj e ▸ hk')
              exact cacheQuery_apply_ne c (.inl k) u hne
            · simp only [h1, ↓reduceIte]
          constructor
          · rw [map_bind]
            erw [hlhs, hrhs, hstepL]
            have hbind2 : ∀ {α β γ δ : Type} (mx : ProbComp α) (f : α → β) (g : β → γ)
                (h : γ → ProbComp δ),
                (((g <$> (f <$> mx)) >>= h)) = mx >>= fun a => h (g (f a)) := by
              intro α β γ δ mx f g h
              rw [bind_map_left, bind_map_left]
            have hbind1 : ∀ {α β δ : Type} (mx : ProbComp α) (f : α → β) (h : β → ProbComp δ),
                ((f <$> mx) >>= h) = mx >>= fun a => h (f a) := by
              intro α β δ mx f h
              rw [bind_map_left]
            erw [hbind2 ($ᵗ (T.Cell k)), hbind1 ($ᵗ (T.Cell k))]
            refine bind_congr fun u => ?_
            have h1 := (ih u rec' (c.cacheQuery (.inl k) (u : CCell T S (.inl k))) (hgm_u u)).1
            rw [hsh_u u, hsj_u u, htw_u u] at h1
            exact h1
          · intro z hz
            erw [hlhs, hstepL] at hz
            have hbindR : ∀ {α β γ δ : Type} (mx : ProbComp α) (f : α → β) (g : β → γ)
                (h : γ → ProbComp δ),
                (((g <$> (f <$> mx)) >>= h)) = mx >>= fun a => h (g (f a)) := by
              intro α β γ δ mx f g h
              rw [bind_map_left, bind_map_left]
            erw [hbindR ($ᵗ (T.Cell k))] at hz
            erw [mem_support_bind_iff] at hz
            obtain ⟨u, _, hzu⟩ := hz
            obtain ⟨hgm2, hext2⟩ := (ih u rec' (c.cacheQuery (.inl k) (u : CCell T S (.inl k)))
              (hgm_u u)).2 z hzu
            exact ⟨hgm2, Record.extends_trans hext1 hext2⟩
    · -- Hash query `hq`
      have hlhs : (simulateQ (ofFn (CCell T S)).romImpl
          ((watch T S holds (.inr (.inr hq))).run rec)).run c =
          (fun p : S.Reply × (ofFn (CCell T S)).QueryCache =>
            ((p.1, { rec with log := rec.log ++ [(hq, p.1)] }), p.2)) <$>
            ((ofFn (CCell T S)).randomOracle (.inr hq)).run c := by
        have hrun : (watch T S holds (.inr (.inr hq))).run rec =
            (liftM ((cspec T S).query (.inr (.inr hq))) : OracleComp (cspec T S) S.Reply) >>= fun r =>
              pure (r, { rec with log := rec.log ++ [(hq, r)] }) := rfl
        rw [hrun]
        erw [simulateQ_bind, StateT.run_bind, romImpl_query_inr (.inr hq) c]
        simp [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp]
      cases hcq : c (.inr hq) with
      | some r =>
        let rVal : S.Reply := r
        set rec' : Record S := { rec with log := rec.log ++ [(hq, rVal)] }
        have hstepL : ((ofFn (CCell T S)).randomOracle (.inr hq)).run c = pure (rVal, c) := by
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hcq]; rfl
        have hrhs : (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            ((advWImpl T S I holds inputs sent (.inr (.inr hq))).run
              (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec))).run
              (splitTwCache T S I inputs sent c rec) =
            pure ((rVal, WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec'),
              splitTwCache T S I inputs sent c rec) := by
          have hhc : (splitHCache c) hq = some rVal := hcq
          have hrun : (advWImpl T S I holds inputs sent (.inr (.inr hq))).run
                (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec) =
              pure (rVal, WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec') := by
            unfold advWImpl
            dsimp only [StateT.run]
            rw [hhc]
            rfl
          rw [hrun]
          erw [simulateQ_pure, StateT.run_pure]; rfl
        have htw_eq : splitTwCache T S I inputs sent c rec' = splitTwCache T S I inputs sent c rec :=
          splitTwCache_eq_of_extends hDet hholds hgm (Record.extends_appendLog rec (hq, rVal))
        constructor
        · rw [map_bind]
          erw [hlhs, hrhs, hstepL]
          erw [map_pure]
          simp only []
          rw [← htw_eq]
          exact (ih rVal rec' c hgm).1
        · intro z hz
          erw [hlhs, hstepL] at hz
          erw [map_pure] at hz
          simp only [] at hz
          obtain ⟨hgm2, hext2⟩ := (ih rVal rec' c hgm).2 z hz
          exact ⟨hgm2, Record.extends_trans (Record.extends_appendLog rec (hq, rVal)) hext2⟩
      | none =>
        have hstepL : ((ofFn (CCell T S)).randomOracle (.inr hq)).run c =
            (fun r : S.Reply => (r, c.cacheQuery (.inr hq) r)) <$> ($ᵗ S.Reply) := by
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hcq]; rfl
        have hrhs : (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            ((advWImpl T S I holds inputs sent (.inr (.inr hq))).run
              (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec))).run
              (splitTwCache T S I inputs sent c rec) =
            (fun r : S.Reply => ((r, WState.mk ((splitHCache c).cacheQuery hq r)
              (splitJunkCache T S I inputs sent c)
              { rec with log := rec.log ++ [(hq, r)] }),
              splitTwCache T S I inputs sent c rec)) <$> ($ᵗ S.Reply) := by
          have hhc : (splitHCache c) hq = none := hcq
          have hrun : (advWImpl T S I holds inputs sent (.inr (.inr hq))).run
                (WState.mk (splitHCache c) (splitJunkCache T S I inputs sent c) rec) =
              (fun r : S.Reply => (r, WState.mk ((splitHCache c).cacheQuery hq r)
                (splitJunkCache T S I inputs sent c)
                { rec with log := rec.log ++ [(hq, r)] })) <$>
                liftComp ($ᵗ S.Reply) (writtenTable T I).spec := by
            unfold advWImpl
            dsimp only [StateT.run]
            rw [hhc]
            rfl
          rw [hrun]
          erw [simulateQ_map, StateT.run_map, romImpl_liftComp]
          simp [map_eq_bind_pure_comp, bind_assoc]
        have hgm_r : ∀ r : S.Reply,
            GoodMarked T S I holds inputs sent (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq)))
              { rec with log := rec.log ++ [(hq, r)] } := by
          intro r k' hk' hne tok htok
          rw [cacheQuery_apply_ne c (.inr hq) r Sum.inl_ne_inr] at hne
          exact hgm k' hk' hne tok htok
        have hsh_r : ∀ r : S.Reply,
            splitHCache (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq))) =
              (splitHCache c).cacheQuery hq r := by
          intro r; apply queryCache_ext_fn; intro q'
          by_cases heq : q' = hq
          · subst heq
            simp [splitHCache, QueryCache.cacheQuery, Function.update]
          · change (c.cacheQuery (.inr hq) r) (.inr q') = ((splitHCache c).cacheQuery hq r) q'
            rw [cacheQuery_apply_ne (splitHCache c) hq r heq]
            exact cacheQuery_apply_ne c (.inr hq) r (fun e => heq (Sum.inr.inj e))
        have hsj_r : ∀ r : S.Reply,
            splitJunkCache T S I inputs sent (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq))) =
              splitJunkCache T S I inputs sent c := by
          intro r; apply queryCache_ext_fn; intro k'
          simp only [splitJunkCache, QueryCache.toFn_ofFn]
          by_cases hk' : IsGoodKey T I inputs sent k'
          · simp only [hk', ↓reduceIte]
          · simp only [hk', ↓reduceIte]
            exact cacheQuery_apply_ne c (.inr hq) r Sum.inl_ne_inr
        have htw_r : ∀ r : S.Reply,
            splitTwCache T S I inputs sent (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq)))
              { rec with log := rec.log ++ [(hq, r)] } =
              splitTwCache T S I inputs sent c rec := by
          intro r
          rw [splitTwCache_eq_of_extends hDet hholds
            (by intro k' hk' hne tok htok
                rw [cacheQuery_apply_ne c (.inr hq) r Sum.inl_ne_inr] at hne
                exact hgm k' hk' hne tok htok)
            (Record.extends_appendLog rec (hq, r))]
          apply queryCache_ext_fn; intro twk
          simp only [splitTwCache, QueryCache.toFn_ofFn]
          by_cases h1 : ∃ hk' : IsGoodKey T I inputs sent twk.1,
              twk = goodTwKey T I inputs sent twk.1 rec hk'
          · simp only [h1, ↓reduceIte]
            exact cacheQuery_apply_ne c (.inr hq) r Sum.inl_ne_inr
          · simp only [h1, ↓reduceIte]
        constructor
        · rw [map_bind]
          erw [hlhs, hrhs, hstepL]
          have hbind2 : ∀ {α β γ δ : Type} (mx : ProbComp α) (f : α → β) (g : β → γ)
              (h : γ → ProbComp δ),
              (((g <$> (f <$> mx)) >>= h)) = mx >>= fun a => h (g (f a)) := by
            intro α β γ δ mx f g h
            rw [bind_map_left, bind_map_left]
          have hbind1 : ∀ {α β δ : Type} (mx : ProbComp α) (f : α → β) (h : β → ProbComp δ),
              ((f <$> mx) >>= h) = mx >>= fun a => h (f a) := by
            intro α β δ mx f h
            rw [bind_map_left]
          erw [hbind2 ($ᵗ S.Reply), hbind1 ($ᵗ S.Reply)]
          refine bind_congr fun r => ?_
          have h1 := (ih r { rec with log := rec.log ++ [(hq, r)] }
            (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq))) (hgm_r r)).1
          rw [hsh_r r, hsj_r r, htw_r r] at h1
          exact h1
        · intro z hz
          erw [hlhs, hstepL] at hz
          have hbindR : ∀ {α β γ δ : Type} (mx : ProbComp α) (f : α → β) (g : β → γ)
              (h : γ → ProbComp δ),
              (((g <$> (f <$> mx)) >>= h)) = mx >>= fun a => h (g (f a)) := by
            intro α β γ δ mx f g h
            rw [bind_map_left, bind_map_left]
          erw [hbindR ($ᵗ S.Reply)] at hz
          erw [mem_support_bind_iff] at hz
          obtain ⟨r, _, hzr⟩ := hz
          obtain ⟨hgm2, hext2⟩ := (ih r { rec with log := rec.log ++ [(hq, r)] }
            (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq))) (hgm_r r)).2 z hzr
          exact ⟨hgm2, Record.extends_trans (Record.extends_appendLog rec (hq, r)) hext2⟩

/-! ### 6. Reader induction: `Pr[committed ∧ ¬ disagreed] ≤ Pr[written]` -/

noncomputable def runWrittenFrom (Tw : KeyedTable M InsW dec) (S : Commitment M)
    (I : Tokens S Ins InsW) (draws : LawDraws M) (insW : InsW)
    (p : Program M Out) (kept : Kept S) (sW : Feed M Code) :
    OracleComp Tw.spec (Option (Out ⊕ Stop)) :=
  (fun r => r.map (·.1)) <$>
    runFrom (plainArms Tw draws) insW (((idealService S I).run p kept).map (·.1)) sW

omit [Fintype Code] [Nonempty Code] in
theorem runVerifier_written_eq (Tw : KeyedTable M InsW dec) (reader : Ins → Program M Out)
    (insW : InsW) (messagesW : List ((τ : V.Ty) × M.Val τ)) :
    runVerifier (plainArms Tw draws) (written S I reader) insW messagesW =
      runWrittenFrom Tw S I draws insW (reader (I.forget insW)) (I.first insW)
        ⟨messagesW, [], 0⟩ := rfl

omit [Fintype Code] [Nonempty Code] in
theorem runWrittenFrom_done (Tw : KeyedTable M InsW dec) (insW : InsW) (a : Out)
    (kept : Kept S) (sW : Feed M Code) :
    runWrittenFrom Tw S I draws insW (.done a) kept sW = pure (some (.inl a)) := by
  simp [runWrittenFrom, Channel.run, Process.map, runFrom, embed]

omit [Fintype Code] [Nonempty Code] in
theorem runWrittenFrom_halt (Tw : KeyedTable M InsW dec) (insW : InsW) (why : Stop)
    (kept : Kept S) (sW : Feed M Code) :
    runWrittenFrom Tw S I draws insW (.halt why : Program M Out) kept sW =
      pure (some (.inr why)) := by
  simp [runWrittenFrom, Channel.run, Process.map, runFrom, embed]

omit [Fintype Code] [Nonempty Code] in
theorem runWrittenFrom_call_forward (Tw : KeyedTable M InsW dec) (insW : InsW)
    (op : ROp M) (k : (RSig M).Reply op → Program M Out) (kept : Kept S) (sW : Feed M Code)
    (hfwd : (idealService S I).clause op kept = .call op fun x => .done (x, kept)) :
    runWrittenFrom Tw S I draws insW (.call op k) kept sW =
      step (plainArms Tw draws) insW op sW >>= fun o =>
        o.elim (pure none) fun x => runWrittenFrom Tw S I draws insW (k x.1) kept x.2 := by
  have hproc : (((idealService S I).run (.call op k) kept).map (·.1)) =
      .call op fun x => (((idealService S I).run (k x) kept).map (·.1)) := by
    simp [Channel.run, hfwd, Process.bind, Process.map]
  unfold runWrittenFrom
  rw [hproc]
  have hrf : runFrom (plainArms Tw draws) insW
        (.call op fun x => ((idealService S I).run (k x) kept).map (·.1)) sW =
      step (plainArms Tw draws) insW op sW >>= fun o =>
        o.elim (pure none) fun x =>
          runFrom (plainArms Tw draws) insW (((idealService S I).run (k x.1) kept).map (·.1)) x.2 := by
    show ((answer (plainArms Tw draws) insW op >>= fun r =>
      simulateQ (answer (plainArms Tw draws) insW) (embed _)).run sW).run = _
    simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
    refine bind_congr fun o => ?_
    cases o <;> rfl
  rw [hrf, map_bind]
  refine bind_congr fun o => ?_
  cases o <;> simp

omit [Fintype Code] [Nonempty Code] in
theorem runWrittenFrom_call_get_token (Tw : KeyedTable M InsW dec) (insW : InsW)
    (kind : FlowKind) (giver : Role) (at_ : Occurrence) (τ : V.Ty) (cfg : S.Cfg)
    (hcfg : I.config τ = some cfg)
    (k : M.Val τ → Program M Out) (kept : Kept S) (sW : Feed M Code) :
    runWrittenFrom Tw S I draws insW (.call (.get kind giver at_ τ) k) kept sW =
      step (plainArms Tw draws) insW (.get kind giver at_ (I.pair τ)) sW >>= fun o =>
        o.elim (pure none) fun x =>
          match kept.table (cfg, I.digest τ (I.split τ x.1).2) with
          | none =>
              runWrittenFrom Tw S I draws insW (k (I.split τ x.1).2)
                (((cfg, I.digest τ (I.split τ x.1).2), (I.split τ x.1).1) :: kept) x.2
          | some table =>
              if table = (I.split τ x.1).1 then
                runWrittenFrom Tw S I draws insW (k (I.split τ x.1).2) kept x.2
              else pure (some (.inr (.declared .reject at_))) := by
  have hproc : (((idealService S I).run (.call (.get kind giver at_ τ) k) kept).map (·.1)) =
      .call (.get kind giver at_ (I.pair τ)) fun x =>
        match kept.table (cfg, I.digest τ (I.split τ x).2) with
        | none =>
            ((idealService S I).run (k (I.split τ x).2)
              (((cfg, I.digest τ (I.split τ x).2), (I.split τ x).1) :: kept)).map (·.1)
        | some table =>
            if table = (I.split τ x).1 then
              ((idealService S I).run (k (I.split τ x).2) kept).map (·.1)
            else .halt (.declared .reject at_) := by
    simp only [Channel.run, idealService, hcfg, Process.bind, Process.map]
    congr 1; funext x
    cases htab : kept.table (cfg, I.digest τ (I.split τ x).2) with
    | none => simp [Process.bind]
    | some table =>
      by_cases heq : table = (I.split τ x).1
      · simp [heq, Process.bind]
      · simp [heq, Process.bind, Process.map]
  unfold runWrittenFrom
  rw [hproc]
  let cont : M.Val (I.pair τ) → Program M Out := fun x =>
    match kept.table (cfg, I.digest τ (I.split τ x).2) with
    | none =>
        ((idealService S I).run (k (I.split τ x).2)
          (((cfg, I.digest τ (I.split τ x).2), (I.split τ x).1) :: kept)).map (·.1)
    | some table =>
        if table = (I.split τ x).1 then
          ((idealService S I).run (k (I.split τ x).2) kept).map (·.1)
        else .halt (.declared .reject at_)
  have hrf : runFrom (plainArms Tw draws) insW (.call (.get kind giver at_ (I.pair τ)) cont) sW =
      step (plainArms Tw draws) insW (.get kind giver at_ (I.pair τ)) sW >>= fun o =>
        o.elim (pure none) fun x =>
          runFrom (plainArms Tw draws) insW (cont x.1) x.2 := by
    show ((answer (plainArms Tw draws) insW (.get kind giver at_ (I.pair τ)) >>= fun r =>
      simulateQ (answer (plainArms Tw draws) insW) (embed (cont r))).run sW).run = _
    simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
    refine bind_congr fun o => ?_
    cases o <;> rfl
  rw [hrf, map_bind]
  refine bind_congr fun o => ?_
  cases o with
  | none => simp
  | some x =>
    dsimp only [Option.elim, cont]
    cases kept.table (cfg, I.digest τ (I.split τ x.1).2) with
    | none => rfl
    | some table =>
      by_cases heq : table = (I.split τ x.1).1
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte, runFrom, embed, simulateQ_pure, StateT.run_pure, OptionT.run_pure,
          map_pure, Option.map_some]

omit [Fintype Code] [Nonempty Code] in
theorem runWrittenFrom_call_check_pass (Tw : KeyedTable M InsW dec) (insW : InsW)
    (kept : Kept S) (service : Key) (hearers : List Role) (at_ : Occurrence)
    (operands : List V.Ty) (payload : HList M.Val operands) (τ : V.Ty)
    (opening : S.Opening) (unit : M.Val τ) (table : S.Table)
    (hopen : S.opened service operands payload = some opening)
    (hack : S.ack τ = some unit)
    (hkept : kept.table (S.names opening) = some table)
    (hagrees : S.agrees opening table = true)
    (k : M.Val τ → Program M Out) (sW : Feed M Code) :
    runWrittenFrom Tw S I draws insW
      (.call (.own (.request service) hearers at_ operands payload τ) k) kept sW =
      runWrittenFrom Tw S I draws insW (k unit) kept sW := by
  unfold runWrittenFrom
  congr 2
  simp [Channel.run, idealService, hopen, hack, hkept, hagrees, Process.bind]

/-- Written key tuple directly from `(k, ins, view, ext)` — definitionally same `Cell` as `k`! -/
def mkTwKey (I : Tokens S Ins InsW) (ext : S.Cfg × S.Digest → S.Table)
    (k : T.Key) (ins : Ins) (view : List (Seen M Code)) : (writtenTable T I).Key :=
  (k, I.beside ins ext, (view.map Seen.shape).map (pairShape I ext))

omit [Fintype Code] [Nonempty Code] in
theorem mkTwKey_eq_writtenTable_key (ext : S.Cfg × S.Digest → S.Table)
    (ins : Ins) (view : List (Seen M Code)) (s : Site) (hnp : viewHasNoPair I view) :
    mkTwKey I ext (T.key ins view s) ins view =
      (writtenTable T I).key (I.beside ins ext) (pairView I ext view) s := by
  simp only [mkTwKey, writtenTable, I.forget_beside, unpairView_pairView _ _ hnp, map_shape_pairView]

/-- Cache agreement with definitionally matching cell types `Option (T.Cell (T.key ins view s))`! -/
def GoodCacheAgree (T : KeyedTable M Ins dec) (S : Commitment M) (I : Tokens S Ins InsW)
    (inputs sent : ℕ) (ext : S.Cfg × S.Digest → S.Table)
    (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache) : Prop :=
  ∀ ins view s, (tokensOf I ins view).length ≤ inputs + sent → viewHasNoPair I view →
    c (.inl (T.key ins view s)) = twc (mkTwKey I ext (T.key ins view s) ins view)

omit [Fintype Code] [Nonempty Code] in
theorem goodCacheAgree_of_splitTwCache (hDet : T.Determines) {inputs sent : ℕ}
    {c : (ofFn (CCell T S)).QueryCache} {rec : Record S} :
    GoodCacheAgree T S I inputs sent rec.extraction c (splitTwCache T S I inputs sent c rec) := by
  intro ins view s hlen hnp
  have hgood : IsGoodKey T I inputs sent (T.key ins view s) := ⟨ins, view, s, rfl, hlen, hnp⟩
  have hmk : mkTwKey I rec.extraction (T.key ins view s) ins view =
      goodTwKey T I inputs sent (T.key ins view s) rec hgood :=
    (goodTwKey_eq_of_witness hDet hgood rfl rec).symm
  change c (.inl (T.key ins view s)) =
    if ∃ hk : IsGoodKey T I inputs sent (T.key ins view s),
      mkTwKey I rec.extraction (T.key ins view s) ins view =
        goodTwKey T I inputs sent (T.key ins view s) rec hk
    then c (.inl (T.key ins view s)) else none
  rw [ite_eq_left ⟨hgood, hmk⟩]

omit [Fintype Code] [Nonempty Code] in
theorem goodCacheAgree_cacheQuery (hDet : T.Determines) {inputs sent : ℕ}
    {ext : S.Cfg × S.Digest → S.Table}
    {c : (ofFn (CCell T S)).QueryCache} {twc : (ofFn (writtenTable T I).Cell).QueryCache}
    (hagree : GoodCacheAgree T S I inputs sent ext c twc)
    {ins : Ins} {view : List (Seen M Code)} {s : Site}
    (hlen : (tokensOf I ins view).length ≤ inputs + sent)
    (u : T.Cell (T.key ins view s)) :
    GoodCacheAgree T S I inputs sent ext
      (c.cacheQuery (.inl (T.key ins view s)) (u : CCell T S (.inl (T.key ins view s))))
      (twc.cacheQuery (mkTwKey I ext (T.key ins view s) ins view)
        (u : (writtenTable T I).Cell (mkTwKey I ext (T.key ins view s) ins view))) := by
  intro ins' view' s' hlen' hnp'
  by_cases hk : T.key ins' view' s' = T.key ins view s
  · obtain ⟨rfl, hsh, rfl⟩ := hDet ins' ins view' view s' s hk
    have htw : mkTwKey I ext (T.key ins' view' s') ins' view' =
        mkTwKey I ext (T.key ins' view s') ins' view := by
      simp only [mkTwKey, hk, hsh]
      rfl
    have heqBoth : ∀ {tw₁ tw₂ : (writtenTable T I).Key}
        (htw' : tw₁ = tw₂) (u' : T.Cell tw₂.1),
        (c.cacheQuery (.inl tw₂.1) (u' : CCell T S (.inl tw₂.1))) (.inl tw₁.1) =
          (twc.cacheQuery tw₂ u') tw₁ := by
      intro tw₁ tw₂ htw' u'
      subst htw'
      simp [QueryCache.cacheQuery, Function.update]; rfl
    exact heqBoth htw u
  · have hne1 : (Sum.inl (T.key ins' view' s') : CKey T S) ≠ Sum.inl (T.key ins view s) :=
      fun e => hk (Sum.inl.inj e)
    have hne2 : mkTwKey I ext (T.key ins' view' s') ins' view' ≠
        mkTwKey I ext (T.key ins view s) ins view := fun e => hk (congrArg Prod.fst e)
    rw [cacheQuery_apply_ne c (.inl (T.key ins view s)) u hne1,
      cacheQuery_apply_ne twc (mkTwKey I ext (T.key ins view s) ins view) u hne2]
    exact hagree ins' view' s' hlen' hnp'

def Term1Ev (lost : InsW → Out → Prop) (insW : InsW)
    (r : (Option (Out ⊕ Stop) × Bool) × (ofFn (CCell T S)).QueryCache) : Prop :=
  ∃ a, r.1.1 = some (.inl a) ∧ ¬ lost insW a ∧ r.1.2 = false

def WrittenEv (lost : InsW → Out → Prop) (insW : InsW)
    (r : Option (Out ⊕ Stop) × (ofFn (writtenTable T I).Cell).QueryCache) : Prop :=
  ∃ a, r.1 = some (.inl a) ∧ ¬ lost insW a

omit [Fintype Code] [Nonempty Code] in
theorem prEvent_term1_none (lost : InsW → Out → Prop) (insW : InsW)
    (c : (ofFn (CCell T S)).QueryCache) :
    Pr{let r ← (pure ((none, false), c) : ProbComp _)}[Term1Ev (T := T) (S := S) lost insW r] = 0 := by
  rw [prEvent_eq_zero_iff]; simp [Term1Ev]

omit [Fintype Code] [Nonempty Code] in
/-- Fast step helpers for `.get` so `prEvent_runChecked_le_written` never blows heartbeats. -/
theorem step_get_nil {ι : Type} {spec : OracleSpec ι} (arms : Arms T spec) (ins : Ins)
    (kind : FlowKind) (giver : Role) (at_ : Occurrence) (τ : V.Ty)
    (view : List (Seen M Code)) (priv : ℕ) :
    step arms ins (.get kind giver at_ τ) ⟨[], view, priv⟩ = pure none := rfl

omit [Fintype Code] [Nonempty Code] in
theorem step_get_cons_eq {ι : Type} {spec : OracleSpec ι} (arms : Arms T spec) (ins : Ins)
    (kind : FlowKind) (giver : Role) (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ)
    (rest : List ((τ' : V.Ty) × M.Val τ')) (view : List (Seen M Code)) (priv : ℕ)
    (hval : M.Valid τ x) :
    step arms ins (.get kind giver at_ τ) ⟨⟨τ, x⟩ :: rest, view, priv⟩ =
      pure (some (x, ⟨rest, view ++ [.message at_.site τ x], priv⟩)) := by
  simp [step, hval]

omit [Fintype Code] [Nonempty Code] in
theorem step_get_cons_invalid {ι : Type} {spec : OracleSpec ι} (arms : Arms T spec) (ins : Ins)
    (kind : FlowKind) (giver : Role) (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ)
    (rest : List ((τ' : V.Ty) × M.Val τ')) (view : List (Seen M Code)) (priv : ℕ)
    (hnval : ¬ M.Valid τ x) :
    step arms ins (.get kind giver at_ τ) ⟨⟨τ, x⟩ :: rest, view, priv⟩ = pure none := by
  simp [step, hnval]

omit [Fintype Code] [Nonempty Code] in
theorem step_get_cons_ne {ι : Type} {spec : OracleSpec ι} (arms : Arms T spec) (ins : Ins)
    (kind : FlowKind) (giver : Role) (at_ : Occurrence) (τ τ' : V.Ty) (x : M.Val τ')
    (rest : List ((σ : V.Ty) × M.Val σ)) (view : List (Seen M Code)) (priv : ℕ)
    (hne : τ' ≠ τ) :
    step arms ins (.get kind giver at_ τ) ⟨⟨τ', x⟩ :: rest, view, priv⟩ = pure none := by
  simp [step, hne]

/-- Step lemma for `.get` in `prEvent_runChecked_le_written`. -/
private theorem prEvent_runChecked_get_le {inputs sent : ℕ}
    (lost : InsW → Out → Prop) (ext : S.Cfg × S.Digest → S.Table) (ins : Ins)
    (kind : FlowKind) (giver : Role) (at_ : Occurrence) (τ : V.Ty)
    (k : M.Val τ → Program M Out)
    (ih : ∀ (x : M.Val τ) (s : Feed M Code) (kept : Kept S) (sentRem : ℕ)
      (known : List (S.Cfg × S.Digest))
      (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache),
      CountedAtMost (isToken I) sentRem (k x) →
      CountedAtMost (isPair I) 0 (k x) →
      ChecksKnown I known (k x) →
      (tokensOf I ins s.view).length + sentRem ≤ inputs + sent →
      viewHasNoPair I s.view →
      (∀ tok ∈ known, kept.table tok = some (ext tok)) →
      (∀ tok tbl, kept.table tok = some tbl → tbl = ext tok) →
      GoodCacheAgree T S I inputs sent ext c twc →
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (runChecked T S draws ext ins (k x) s false)).run c}[
          Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
      Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            (runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k x) kept
              ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩)).run twc}[
          WrittenEv (T := T) (I := I) lost (I.beside ins ext) r])
    (s : Feed M Code) (kept : Kept S) (sentRem : ℕ) (known : List (S.Cfg × S.Digest))
    (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache)
    (hTokPos : isToken I (.get kind giver at_ τ) = true → 1 ≤ sentRem)
    (hTokNext : ∀ x, CountedAtMost (isToken I)
      (if isToken I (.get kind giver at_ τ) then sentRem - 1 else sentRem) (k x))
    (hPairFalse : isPair I (.get kind giver at_ τ) = false)
    (hPairNext : ∀ x, CountedAtMost (isPair I)
      (if isPair I (.get kind giver at_ τ) then 0 - 1 else 0) (k x))
    (hRest : ∀ x, ChecksKnown I (known ++ gotToken I (.get kind giver at_ τ) x) (k x))
    (hLen : (tokensOf I ins s.view).length + sentRem ≤ inputs + sent)
    (hNp : viewHasNoPair I s.view)
    (hKMem : ∀ tok ∈ known, kept.table tok = some (ext tok))
    (hKAll : ∀ tok tbl, kept.table tok = some tbl → tbl = ext tok)
    (hAgree : GoodCacheAgree T S I inputs sent ext c twc) :
    Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
          (runChecked T S draws ext ins (.call (.get kind giver at_ τ) k) s false)).run c}[
        Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
    Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
          (runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext)
            (.call (.get kind giver at_ τ) k) kept
            ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩)).run twc}[
        WrittenEv (T := T) (I := I) lost (I.beside ins ext) r] := by
  have hUnpair : I.unpair τ = none := by
    dsimp [isPair] at hPairFalse
    cases hu : I.unpair τ with
    | none => rfl
    | some _ => simp [hu] at hPairFalse
  cases s with | mk msgs view priv =>
  dsimp only at hLen hNp ⊢
  cases hcfg : I.config τ with
  | none =>
    rw [runWrittenFrom_call_forward _ _ _ _ _ _ (by simp [idealService, hcfg])]
    cases msgs with
    | nil =>
      simp only [runChecked, step_get_nil, pure_bind, simulateQ_pure, StateT.run_pure]
      rw [prEvent_term1_none]; exact zero_le
    | cons hd rest =>
      obtain ⟨τ', x⟩ := hd
      by_cases hsame : τ' = τ
      · subst hsame
        by_cases hval : M.Valid τ' x
        · have hpm : pairMessages I ext (⟨τ', x⟩ :: rest) = ⟨τ', x⟩ :: pairMessages I ext rest := by
            simp [pairMessages, hcfg]
          rw [hpm]
          have hL : runChecked T S draws ext ins (.call (.get kind giver at_ τ') k)
              ⟨⟨τ', x⟩ :: rest, view, priv⟩ false =
              runChecked T S draws ext ins (k x) ⟨rest, view ++ [.message at_.site τ' x], priv⟩ false := by
            conv_lhs => simp only [runChecked]
            rw [step_get_cons_eq (committedArms T S draws) ins kind giver at_ τ' x rest view priv hval,
              pure_bind]
          have hR : (step (plainArms (writtenTable T I) draws) (I.beside ins ext)
                (.get kind giver at_ τ') ⟨⟨τ', x⟩ :: pairMessages I ext rest, pairView I ext view, priv⟩ >>=
              fun o => o.elim (pure none) fun x' =>
                runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k x'.1) kept x'.2) =
              runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k x) kept
                ⟨pairMessages I ext rest, pairView I ext view ++ [.message at_.site τ' x], priv⟩ := by
            rw [step_get_cons_eq (plainArms (writtenTable T I) draws) (I.beside ins ext) kind giver at_ τ' x
              (pairMessages I ext rest) (pairView I ext view) priv hval, pure_bind]
            rfl
          rw [hL, hR]
          have hlen' : (tokensOf I ins (view ++ [.message at_.site τ' x])).length + sentRem ≤
              inputs + sent := by
            rw [tokensOf_append_message_none ins view at_.site τ' x hcfg]; exact hLen
          have hnp' : viewHasNoPair I (view ++ [.message at_.site τ' x]) := by
            intro e he
            rw [messagesOf_append] at he
            rcases List.mem_append.mp he with h1 | h2
            · exact hNp e h1
            · simp [messagesOf] at h2; subst h2; exact hUnpair
          have hview' : pairView I ext (view ++ [.message at_.site τ' x]) =
              pairView I ext view ++ [.message at_.site τ' x] := by
            simp [pairView, pairEntry, hcfg]
          have hgoal := ih x ⟨rest, view ++ [.message at_.site τ' x], priv⟩ kept sentRem known c twc
            (by simpa [isToken, hcfg] using hTokNext x)
            (by simpa [hPairFalse] using hPairNext x)
            (by simpa [gotToken, hcfg] using hRest x)
            hlen' hnp' hKMem hKAll hAgree
          rw [hview'] at hgoal
          exact hgoal
        · simp only [runChecked, step_get_cons_invalid _ _ _ _ _ _ _ _ _ _ hval, pure_bind,
            simulateQ_pure, StateT.run_pure]
          rw [prEvent_term1_none]; exact zero_le
      · simp only [runChecked, step_get_cons_ne _ _ _ _ _ _ _ _ _ _ _ hsame, pure_bind,
          simulateQ_pure, StateT.run_pure]
        rw [prEvent_term1_none]; exact zero_le
  | some cfg =>
    rw [runWrittenFrom_call_get_token _ _ _ _ _ _ cfg hcfg]
    have htok_t : isToken I (.get kind giver at_ τ) = true := by simp [isToken, hcfg]
    have hpos : 1 ≤ sentRem := hTokPos htok_t
    cases msgs with
    | nil =>
      simp only [runChecked, step_get_nil, pure_bind, simulateQ_pure, StateT.run_pure]
      rw [prEvent_term1_none]; exact zero_le
    | cons hd rest =>
      obtain ⟨τ', x⟩ := hd
      by_cases hsame : τ' = τ
      · subst hsame
        by_cases hval : M.Valid τ' x
        · have hvalW : M.Valid (I.pair τ') (I.mkPair τ' (ext (cfg, I.digest τ' x)) x) :=
            I.valid_mkPair τ' (ext (cfg, I.digest τ' x)) x hval
          have hpm : pairMessages I ext (⟨τ', x⟩ :: rest) =
              ⟨I.pair τ', I.mkPair τ' (ext (cfg, I.digest τ' x)) x⟩ :: pairMessages I ext rest := by
            simp [pairMessages, hcfg]
          rw [hpm]
          have hL : runChecked T S draws ext ins (.call (.get kind giver at_ τ') k)
              ⟨⟨τ', x⟩ :: rest, view, priv⟩ false =
              runChecked T S draws ext ins (k x) ⟨rest, view ++ [.message at_.site τ' x], priv⟩ false := by
            conv_lhs => simp only [runChecked]
            rw [step_get_cons_eq (committedArms T S draws) ins kind giver at_ τ' x rest view priv hval,
              pure_bind]
          rw [hL, step_get_cons_eq (plainArms (writtenTable T I) draws) (I.beside ins ext) kind giver at_ (I.pair τ')
            (I.mkPair τ' (ext (cfg, I.digest τ' x)) x)
            (pairMessages I ext rest) (pairView I ext view) priv hvalW]
          simp only [pure_bind, Option.elim, I.split_mkPair]
          have hlen' : (tokensOf I ins (view ++ [.message at_.site τ' x])).length +
              (sentRem - 1) ≤ inputs + sent := by
            rw [tokensOf_append_message_some ins view at_.site τ' x cfg hcfg, List.length_append]
            simp only [List.length_singleton]; omega
          have hnp' : viewHasNoPair I (view ++ [.message at_.site τ' x]) := by
            intro e he
            rw [messagesOf_append] at he
            rcases List.mem_append.mp he with h1 | h2
            · exact hNp e h1
            · simp [messagesOf] at h2; subst h2; exact hUnpair
          have hview' : pairView I ext (view ++ [.message at_.site τ' x]) =
              pairView I ext view ++
                [.message at_.site (I.pair τ') (I.mkPair τ' (ext (cfg, I.digest τ' x)) x)] := by
            simp [pairView, pairEntry, hcfg]
          cases hkt : kept.table (cfg, I.digest τ' x) with
          | none =>
            have hKMem' : ∀ tok ∈ known ++ [(cfg, I.digest τ' x)],
                Kept.table (((cfg, I.digest τ' x), ext (cfg, I.digest τ' x)) :: kept) tok =
                  some (ext tok) := by
              intro tok htok
              rcases List.mem_append.mp htok with h1 | h2
              · by_cases heq : tok = (cfg, I.digest τ' x)
                · subst heq; simp [Kept.table]
                · rw [Kept.table, List.find?_cons]
                  simp only [Ne.symm heq, decide_false]
                  exact hKMem tok h1
              · simp at h2; subst h2; simp [Kept.table]
            have hKAll' : ∀ tok tbl,
                Kept.table (((cfg, I.digest τ' x), ext (cfg, I.digest τ' x)) :: kept) tok = some tbl →
                  tbl = ext tok := by
              intro tok tbl htbl
              by_cases heq : tok = (cfg, I.digest τ' x)
              · subst heq; simp [Kept.table] at htbl; exact htbl.symm
              · rw [Kept.table, List.find?_cons] at htbl
                simp only [Ne.symm heq, decide_false] at htbl
                exact hKAll tok tbl htbl
            have hgoal := ih x ⟨rest, view ++ [.message at_.site τ' x], priv⟩
              (((cfg, I.digest τ' x), ext (cfg, I.digest τ' x)) :: kept)
              (sentRem - 1) (known ++ [(cfg, I.digest τ' x)]) c twc
              (by simpa [htok_t] using hTokNext x)
              (by simpa [hPairFalse] using hPairNext x)
              (by simpa [gotToken, hcfg] using hRest x)
              hlen' hnp' hKMem' hKAll' hAgree
            rw [hview'] at hgoal
            exact hgoal
          | some tbl =>
            have htbl_eq : tbl = ext (cfg, I.digest τ' x) := hKAll _ _ hkt
            simp only [htbl_eq, ↓reduceIte]
            have hKMem' : ∀ tok ∈ known ++ [(cfg, I.digest τ' x)],
                kept.table tok = some (ext tok) := by
              intro tok htok
              rcases List.mem_append.mp htok with h1 | h2
              · exact hKMem tok h1
              · simp at h2; subst h2; exact htbl_eq ▸ hkt
            have hgoal := ih x ⟨rest, view ++ [.message at_.site τ' x], priv⟩
              kept (sentRem - 1) (known ++ [(cfg, I.digest τ' x)]) c twc
              (by simpa [htok_t] using hTokNext x)
              (by simpa [hPairFalse] using hPairNext x)
              (by simpa [gotToken, hcfg] using hRest x)
              hlen' hnp' hKMem' hKAll hAgree
            rw [hview'] at hgoal
            exact hgoal
        · simp only [runChecked, step_get_cons_invalid _ _ _ _ _ _ _ _ _ _ hval, pure_bind,
            simulateQ_pure, StateT.run_pure]
          rw [prEvent_term1_none]; exact zero_le
      · simp only [runChecked, step_get_cons_ne _ _ _ _ _ _ _ _ _ _ _ hsame, pure_bind,
          simulateQ_pure, StateT.run_pure]
        rw [prEvent_term1_none]; exact zero_le

/-- Step lemma for `.own (.request service)` in `prEvent_runChecked_le_written`. -/
private theorem prEvent_runChecked_request_le {inputs sent : ℕ}
    (lost : InsW → Out → Prop) (ext : S.Cfg × S.Digest → S.Table) (ins : Ins)
    (service : Key) (hearers : List Role) (at_ : Occurrence)
    (operands : List V.Ty) (payload : HList M.Val operands) (τ : V.Ty)
    (k : M.Val τ → Program M Out)
    (ih : ∀ (x : M.Val τ) (s : Feed M Code) (kept : Kept S) (sentRem : ℕ)
      (known : List (S.Cfg × S.Digest))
      (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache),
      CountedAtMost (isToken I) sentRem (k x) →
      CountedAtMost (isPair I) 0 (k x) →
      ChecksKnown I known (k x) →
      (tokensOf I ins s.view).length + sentRem ≤ inputs + sent →
      viewHasNoPair I s.view →
      (∀ tok ∈ known, kept.table tok = some (ext tok)) →
      (∀ tok tbl, kept.table tok = some tbl → tbl = ext tok) →
      GoodCacheAgree T S I inputs sent ext c twc →
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (runChecked T S draws ext ins (k x) s false)).run c}[
          Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
      Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            (runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k x) kept
              ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩)).run twc}[
          WrittenEv (T := T) (I := I) lost (I.beside ins ext) r])
    (s : Feed M Code) (kept : Kept S) (sentRem : ℕ) (known : List (S.Cfg × S.Digest))
    (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache)
    (hTokNext : ∀ x, CountedAtMost (isToken I) sentRem (k x))
    (hPairNext : ∀ x, CountedAtMost (isPair I) 0 (k x))
    (hHere : ∀ tok, checkOf S (.own (.request service) hearers at_ operands payload τ) = some tok →
      S.names tok ∈ known)
    (hRest : ∀ x, ChecksKnown I known (k x))
    (hLen : (tokensOf I ins s.view).length + sentRem ≤ inputs + sent)
    (hNp : viewHasNoPair I s.view)
    (hKMem : ∀ tok ∈ known, kept.table tok = some (ext tok))
    (hKAll : ∀ tok tbl, kept.table tok = some tbl → tbl = ext tok)
    (hAgree : GoodCacheAgree T S I inputs sent ext c twc) :
    Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
          (runChecked T S draws ext ins
            (.call (.own (.request service) hearers at_ operands payload τ) k) s false)).run c}[
        Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
    Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
          (runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext)
            (.call (.own (.request service) hearers at_ operands payload τ) k) kept
            ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩)).run twc}[
        WrittenEv (T := T) (I := I) lost (I.beside ins ext) r] := by
  cases hopen : S.opened service operands payload with
  | none =>
    simp only [runChecked, hopen, simulateQ_pure, StateT.run_pure]
    rw [prEvent_term1_none]; exact zero_le
  | some opening =>
    cases hack : S.ack τ with
    | none =>
      simp only [runChecked, hopen, hack, simulateQ_pure, StateT.run_pure]
      rw [prEvent_term1_none]; exact zero_le
    | some unit =>
      have hmem : S.names opening ∈ known := hHere opening (by simpa [checkOf] using hopen)
      have hkt : kept.table (S.names opening) = some (ext (S.names opening)) := hKMem _ hmem
      cases hag : S.agrees opening (ext (S.names opening)) with
      | false =>
        have hz : Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (runChecked T S draws ext ins
              (.call (.own (.request service) hearers at_ operands payload τ) k) s false)).run c}[
            Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] = 0 := by
          rw [prEvent_eq_zero_iff]
          intro r hr hwin
          simp only [runChecked, hopen, hack, simulateQ_bind, StateT.run_bind,
            mem_support_bind_iff] at hr
          obtain ⟨⟨ok, c'⟩, _, hr'⟩ := hr
          cases ok with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure,
              support_pure, Set.mem_singleton_iff] at hr'
            subst hr'; obtain ⟨_, hsome, _⟩ := hwin; cases hsome
          | true =>
            simp only [↓reduceIte, hag, Bool.not_false, Bool.false_or] at hr'
            have hbt := runChecked_bad_true (T := T) (S := S) (draws := draws)
              ext ins (k unit) s c' r hr'
            obtain ⟨_, _, _, hbf⟩ := hwin
            rw [hbt] at hbf; cases hbf
        rw [hz]; exact zero_le
      | true =>
        rw [runWrittenFrom_call_check_pass _ _ kept _ _ _ _ _ _ opening unit _ hopen hack hkt hag]
        simp only [runChecked, hopen, hack, hag, Bool.not_true, Bool.or_false,
          simulateQ_bind, StateT.run_bind]
        rw [map_bind]
        refine prEvent_bind_le_const _ _ fun ⟨ok, c'⟩ hok => ?_
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure]
          rw [prEvent_term1_none]; exact zero_le
        | true =>
          simp only [↓reduceIte]
          have hAgree' : GoodCacheAgree T S I inputs sent ext c' twc := by
            intro ins' view' s' hlen' hnp'
            rw [hashed_preserves_tableCache (S.check opening) c (true, c') hok _]
            exact hAgree ins' view' s' hlen' hnp'
          exact ih unit s kept sentRem known c' twc
            (hTokNext unit) (hPairNext unit) (hRest unit)
            hLen hNp hKMem hKAll hAgree'

/-- Step lemma for `.own (.coin law)` in `prEvent_runChecked_le_written`. -/
private theorem prEvent_runChecked_coin_le (hDet : T.Determines) {inputs sent : ℕ}
    (lost : InsW → Out → Prop) (ext : S.Cfg × S.Digest → S.Table) (ins : Ins)
    (law : V.LawKey) (hearers : List Role) (at_ : Occurrence)
    (operands : List V.Ty) (payload : HList M.Val operands) (τ : V.Ty)
    (k : M.Val τ → Program M Out)
    (ih : ∀ (x : M.Val τ) (s : Feed M Code) (kept : Kept S) (sentRem : ℕ)
      (known : List (S.Cfg × S.Digest))
      (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache),
      CountedAtMost (isToken I) sentRem (k x) →
      CountedAtMost (isPair I) 0 (k x) →
      ChecksKnown I known (k x) →
      (tokensOf I ins s.view).length + sentRem ≤ inputs + sent →
      viewHasNoPair I s.view →
      (∀ tok ∈ known, kept.table tok = some (ext tok)) →
      (∀ tok tbl, kept.table tok = some tbl → tbl = ext tok) →
      GoodCacheAgree T S I inputs sent ext c twc →
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (runChecked T S draws ext ins (k x) s false)).run c}[
          Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
      Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            (runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k x) kept
              ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩)).run twc}[
          WrittenEv (T := T) (I := I) lost (I.beside ins ext) r])
    (s : Feed M Code) (kept : Kept S) (sentRem : ℕ) (known : List (S.Cfg × S.Digest))
    (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache)
    (hTokNext : ∀ x, CountedAtMost (isToken I) sentRem (k x))
    (hPairNext : ∀ x, CountedAtMost (isPair I) 0 (k x))
    (hRest : ∀ x, ChecksKnown I known (k x))
    (hLen : (tokensOf I ins s.view).length + sentRem ≤ inputs + sent)
    (hNp : viewHasNoPair I s.view)
    (hKMem : ∀ tok ∈ known, kept.table tok = some (ext tok))
    (hKAll : ∀ tok tbl, kept.table tok = some tbl → tbl = ext tok)
    (hAgree : GoodCacheAgree T S I inputs sent ext c twc) :
    Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
          (runChecked T S draws ext ins
            (.call (.own (.coin law) hearers at_ operands payload τ) k) s false)).run c}[
        Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
    Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
          (runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext)
            (.call (.own (.coin law) hearers at_ operands payload τ) k) kept
            ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩)).run twc}[
        WrittenEv (T := T) (I := I) lost (I.beside ins ext) r] := by
  rw [runWrittenFrom_call_forward _ _ _ _ _ _ rfl]
  cases hearers with
  | nil =>
    simp only [runChecked, step, committedArms, plainArms]
    cases hdraw : draws law operands payload τ with
    | none =>
      simp only [map_pure, Option.map_none, pure_bind, Option.elim, simulateQ_pure, StateT.run_pure]
      have hz : prEvent (pure (Term1Ev (T := T) (S := S) lost (I.beside ins ext) ((none, false), c)) :
          ProbComp Prop) = 0 := by simp [Term1Ev]
      rw [hz]; exact zero_le
    | some draw =>
      simp only [Functor.map_map, Option.map_some, bind_map_left, Option.elim, simulateQ_bind,
        StateT.run_bind]
      rw [romImpl_liftComp, romImpl_liftComp, bind_map_left, bind_map_left, map_bind, map_bind]
      refine prEvent_bind_mono_of_support draw _ _ fun v _ => ?_
      exact ih v ⟨s.messages, s.view, s.privates + 1⟩ kept sentRem known c twc
        (hTokNext v) (hPairNext v) (hRest v)
        hLen hNp hKMem hKAll hAgree
  | cons h₀ hs =>
    simp only [runChecked, step, committedArms, plainArms, codesAt]
    by_cases hreach : dec.reach at_.site = 0
    · simp only [hreach, ↓reduceIte, pure_bind]
      cases hrun : (dec.reader at_ law τ).runOn [] with
      | none =>
        simp only [pure_bind, Option.elim, simulateQ_pure, StateT.run_pure]
        rw [prEvent_term1_none]; exact zero_le
      | some v =>
        have hL : runChecked T S draws ext ins (.call (.own (.coin law) (h₀ :: hs) at_ operands payload τ) k) s false =
            runChecked T S draws ext ins (k v)
              ⟨s.messages, s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])], s.privates⟩ false := by
          conv_lhs => simp only [runChecked, step, committedArms, codesAt, hreach, ↓reduceIte, pure_bind, hrun]
        have hR : (step (plainArms (writtenTable T I) draws) (I.beside ins ext)
              (.own (.coin law) (h₀ :: hs) at_ operands payload τ)
              ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩ >>= fun o =>
              o.elim (pure none) fun x =>
                runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k x.1) kept x.2) =
            runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k v) kept
              ⟨pairMessages I ext s.messages,
                pairView I ext s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])],
                s.privates⟩ := by
          simp only [step, codesAt, hreach, ↓reduceIte, pure_bind, hrun, Option.elim]
        have hlen' : (tokensOf I ins
            (s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])])).length +
            sentRem ≤ inputs + sent := by
          rw [tokensOf_append_coin]; exact hLen
        have hnp' : viewHasNoPair I
            (s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])]) := by
          intro e he
          rw [messagesOf_append] at he
          rcases List.mem_append.mp he with h1 | h2
          · exact hNp e h1
          · simp [messagesOf] at h2
        have hview' : pairView I ext
            (s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])]) =
            pairView I ext s.view ++
              [.coin at_.site τ v ((dec.reader at_ law τ).reads [])] := by
          simp [pairView, pairEntry]
        -- Reset goal directly using `hL` and `hR`
        have hgoal := ih v ⟨s.messages, s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])], s.privates⟩
          kept sentRem known c twc (hTokNext v) (hPairNext v) (hRest v)
          hlen' hnp' hKMem hKAll hAgree
        rw [hview'] at hgoal
        simpa only [runChecked, step, committedArms, plainArms, codesAt, hreach, ↓reduceIte,
          bind_assoc, pure_bind, hrun, Option.elim] using hgoal
    · simp only [hreach, ↓reduceIte, bind_assoc, bind_map_left, simulateQ_bind,
        StateT.run_bind]
      have hlen0 : (tokensOf I ins s.view).length ≤ inputs + sent := by omega
      set kL := T.key ins s.view at_.site
      set kR := mkTwKey I ext kL ins s.view
      have hkR_eq : (writtenTable T I).key (I.beside ins ext) (pairView I ext s.view) at_.site = kR :=
        (mkTwKey_eq_writtenTable_key ext ins s.view at_.site hNp).symm
      rw [hkR_eq]
      have hcEq : c (.inl kL) = twc kR := hAgree ins s.view at_.site hlen0 hNp
      erw [romImpl_query_inr (.inl kL) c, romImpl_query_inr kR twc]
      have hcont : ∀ (cell : T.Cell kL) (c' : (ofFn (CCell T S)).QueryCache)
          (twc' : (ofFn (writtenTable T I).Cell).QueryCache),
          GoodCacheAgree T S I inputs sent ext c' twc' →
          Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
              (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
                | some value =>
                    runChecked T S draws ext ins (k value)
                      { s with view := s.view ++
                        [.coin at_.site τ value ((dec.reader at_ law τ).reads (List.ofFn cell))] }
                      false
                | none => pure (none, false))).run c'}[
              Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
          Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
              (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
                | some value =>
                    runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k value) kept
                      { messages := pairMessages I ext s.messages
                        view := pairView I ext s.view ++
                          [.coin at_.site τ value ((dec.reader at_ law τ).reads (List.ofFn cell))]
                        privates := s.privates }
                | none => pure none)).run twc'}[
              WrittenEv (T := T) (I := I) lost (I.beside ins ext) r] := by
        intro cell c' twc' hAgree'
        cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
        | none =>
          simp only [simulateQ_pure, StateT.run_pure]
          rw [prEvent_term1_none]; exact zero_le
        | some v =>
          dsimp only
          have hlen' : (tokensOf I ins
              (s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))])).length +
              sentRem ≤ inputs + sent := by
            rw [tokensOf_append_coin]; exact hLen
          have hnp' : viewHasNoPair I
              (s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))]) := by
            intro e he
            rw [messagesOf_append] at he
            rcases List.mem_append.mp he with h1 | h2
            · exact hNp e h1
            · simp [messagesOf] at h2
          have hview' : pairView I ext
              (s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))]) =
              pairView I ext s.view ++
                [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))] := by
            simp [pairView, pairEntry]
          have hgoal := ih v ⟨s.messages,
              s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))],
              s.privates⟩ kept sentRem
            known c' twc' (hTokNext v) (hPairNext v) (hRest v)
            hlen' hnp' hKMem hKAll hAgree'
          rw [hview'] at hgoal
          exact hgoal
      have hbodyL : ∀ (cell : T.Cell kL) (c' : (ofFn (CCell T S)).QueryCache),
          ((simulateQ (ofFn (CCell T S)).romImpl
              (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
                | some value => pure (some (value, { s with view := s.view ++
                    [Seen.coin at_.site τ value ((dec.reader at_ law τ).reads (List.ofFn cell))] }))
                | none => pure none)).run c' >>= fun p =>
              (simulateQ (ofFn (CCell T S)).romImpl
                (match p.1 with
                  | some (v, s') => runChecked T S draws ext ins (k v) s' false
                  | none => pure (none, false))).run p.2) =
          (simulateQ (ofFn (CCell T S)).romImpl
            (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | some value => runChecked T S draws ext ins (k value)
                  { s with view := s.view ++
                    [Seen.coin at_.site τ value ((dec.reader at_ law τ).reads (List.ofFn cell))] } false
              | none => pure (none, false))).run c' := by
        intro cell c'; cases (dec.reader at_ law τ).runOn (List.ofFn cell) <;>
          simp [simulateQ_pure, StateT.run_pure, pure_bind]
      have hbodyR : ∀ (cell : T.Cell kL) (twc' : (ofFn (writtenTable T I).Cell).QueryCache),
          ((simulateQ (ofFn (writtenTable T I).Cell).romImpl
              (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
                | some value => pure (some (value, Feed.mk (pairMessages I ext s.messages)
                    (pairView I ext s.view ++
                      [Seen.coin at_.site τ value ((dec.reader at_ law τ).reads (List.ofFn cell))])
                    s.privates))
                | none => pure none)).run twc' >>= fun p =>
              (simulateQ (ofFn (writtenTable T I).Cell).romImpl
                (p.1.elim (pure none) fun x =>
                  runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k x.1) kept x.2)).run p.2) =
          (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | some value => runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) (k value) kept
                  (Feed.mk (pairMessages I ext s.messages)
                    (pairView I ext s.view ++
                      [Seen.coin at_.site τ value ((dec.reader at_ law τ).reads (List.ofFn cell))])
                    s.privates)
              | none => pure none)).run twc' := by
        intro cell twc'; cases (dec.reader at_ law τ).runOn (List.ofFn cell) <;>
          simp [simulateQ_pure, StateT.run_pure, pure_bind]
      cases hck : c (.inl kL) with
      | some cell =>
        have htwk : twc kR = some cell := hcEq.symm.trans hck
        rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
          QueryImpl.withCaching_run_some _ hck, QueryImpl.withCaching_run_some _ htwk]
        erw [pure_bind, pure_bind]
        dsimp only
        have hstep := hcont cell c twc hAgree
        cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
        | none =>
          rw [hrun] at hstep
          erw [hrun]
          simp only [simulateQ_pure, StateT.run_pure, pure_bind] at hstep ⊢
          exact hstep
        | some v =>
          rw [hrun] at hstep
          erw [hrun]
          simp only [simulateQ_pure, StateT.run_pure, pure_bind, Option.elim] at hstep ⊢
          exact hstep
      | none =>
        have htwk : twc kR = none := hcEq.symm.trans hck
        have hstepL : ((ofFn (CCell T S)).randomOracle (.inl kL)).run c =
            (fun cell : T.Cell kL => (cell, c.cacheQuery (.inl kL) cell)) <$> ($ᵗ (T.Cell kL)) := by
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hck]; rfl
        have hstepR : ((ofFn (writtenTable T I).Cell).randomOracle kR).run twc =
            (fun cell : T.Cell kL => (cell, twc.cacheQuery kR cell)) <$> ($ᵗ (T.Cell kL)) := by
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ htwk]; rfl
        rw [hstepL, hstepR]
        have hbm : ∀ {α β γ : Type} (mx : ProbComp α) (f : α → β) (g : β → ProbComp γ),
            ((f <$> mx) >>= g) = mx >>= fun a => g (f a) := fun mx f g => by rw [bind_map_left]
        erw [hbm ($ᵗ (T.Cell kL)), hbm ($ᵗ (T.Cell kL))]
        rw [map_bind, map_bind]
        refine prEvent_bind_mono_of_support ($ᵗ (T.Cell kL)) _ _ fun cell _ => ?_
        dsimp only
        have hstep := hcont cell (c.cacheQuery (.inl kL) cell) (twc.cacheQuery kR cell)
          (goodCacheAgree_cacheQuery hDet hAgree hlen0 cell)
        cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
        | none =>
          rw [hrun] at hstep
          erw [hrun]
          simp only [simulateQ_pure, StateT.run_pure, pure_bind] at hstep ⊢
          exact hstep
        | some v =>
          rw [hrun] at hstep
          erw [hrun]
          simp only [simulateQ_pure, StateT.run_pure, pure_bind, Option.elim] at hstep ⊢
          exact hstep

theorem prEvent_runChecked_le_written (hDet : T.Determines) {inputs sent : ℕ}
    (lost : InsW → Out → Prop) (ext : S.Cfg × S.Digest → S.Table) (ins : Ins)
    (p : Program M Out) :
    ∀ (s : Feed M Code) (kept : Kept S) (sentRem : ℕ) (known : List (S.Cfg × S.Digest))
      (c : (ofFn (CCell T S)).QueryCache) (twc : (ofFn (writtenTable T I).Cell).QueryCache),
      CountedAtMost (isToken I) sentRem p →
      CountedAtMost (isPair I) 0 p →
      ChecksKnown I known p →
      (tokensOf I ins s.view).length + sentRem ≤ inputs + sent →
      viewHasNoPair I s.view →
      (∀ tok ∈ known, kept.table tok = some (ext tok)) →
      (∀ tok tbl, kept.table tok = some tbl → tbl = ext tok) →
      GoodCacheAgree T S I inputs sent ext c twc →
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (runChecked T S draws ext ins p s false)).run c}[
          Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] ≤
      Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
            (runWrittenFrom (writtenTable T I) S I draws (I.beside ins ext) p kept
              ⟨pairMessages I ext s.messages, pairView I ext s.view, s.privates⟩)).run twc}[
          WrittenEv (T := T) (I := I) lost (I.beside ins ext) r] := by
  induction p with
  | done a =>
    intro s kept sentRem known c twc _ _ _ _ _ _ _ _
    rw [runWrittenFrom_done]
    simp only [runChecked, simulateQ_pure, StateT.run_pure]
    by_cases hl : lost (I.beside ins ext) a
    · have h1 : Pr{let r ← (pure ((some (.inl a), false), c) : ProbComp _)}[
          Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] = 0 := by
        rw [prEvent_eq_zero_iff]; simp [Term1Ev, hl]
      rw [h1]; exact zero_le
    · have h1 : Pr{let r ← (pure ((some (.inl a), false), c) : ProbComp _)}[
          Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] = 1 := by
        rw [prEvent_eq_one_iff]; simp [Term1Ev, hl]
      have h2 : Pr{let r ← (pure (some (.inl a), twc) : ProbComp _)}[
          WrittenEv (T := T) (I := I) lost (I.beside ins ext) r] = 1 := by
        rw [prEvent_eq_one_iff]; simp [WrittenEv, hl]
      rw [h1, h2]
  | halt why =>
    intro s kept sentRem known c twc _ _ _ _ _ _ _ _
    rw [runWrittenFrom_halt]
    simp only [runChecked, simulateQ_pure, StateT.run_pure]
    have h1 : Pr{let r ← (pure ((some (.inr why), false), c) : ProbComp _)}[
        Term1Ev (T := T) (S := S) lost (I.beside ins ext) r] = 0 := by
      rw [prEvent_eq_zero_iff]; simp [Term1Ev]
    rw [h1]; exact zero_le
  | call op k ih =>
    intro s kept sentRem known c twc hTok hPair hKnown hLen hNp hKMem hKAll hAgree
    obtain ⟨hPairPos, hPairNext⟩ := countedAtMost_call_inv hPair
    have hPairFalse : isPair I op = false := by
      cases hp : isPair I op with
      | false => rfl
      | true => have := hPairPos hp; omega
    obtain ⟨hTokPos, hTokNext⟩ := countedAtMost_call_inv hTok
    cases hKnown with
    | call _ _ _ hHere hRest =>
    rcases op with ⟨kind, getters, at_, τ, value⟩ | ⟨kind, giver, at_, τ⟩ |
      ⟨kind, hearers, at_, operands, payload, τ⟩ | ⟨kind, owner, at_, τ⟩ | ⟨at_⟩ | ⟨at_⟩
    · rw [runWrittenFrom_call_forward _ _ _ _ _ _ rfl]
      simp only [runChecked, step, pure_bind, Option.elim]
      exact ih () s kept sentRem known c twc
        (by simpa [isToken] using hTokNext ())
        (by simpa [hPairFalse] using hPairNext ())
        (by simpa [gotToken] using hRest ())
        hLen hNp hKMem hKAll hAgree
    · exact prEvent_runChecked_get_le lost ext ins kind giver at_ τ k ih s kept sentRem known c twc
        hTokPos hTokNext hPairFalse hPairNext hRest hLen hNp hKMem hKAll hAgree
    · cases kind with
      | request service =>
        exact prEvent_runChecked_request_le lost ext ins service hearers at_ operands payload τ k ih
          s kept sentRem known c twc
          (fun x => by simpa [isToken] using hTokNext x)
          (fun x => by simpa [hPairFalse] using hPairNext x)
          hHere (fun x => by simpa [gotToken] using hRest x)
          hLen hNp hKMem hKAll hAgree
      | coin law =>
        exact prEvent_runChecked_coin_le hDet lost ext ins law hearers at_ operands payload τ k ih
          s kept sentRem known c twc
          (fun x => by simpa [isToken] using hTokNext x)
          (fun x => by simpa [hPairFalse] using hPairNext x)
          (fun x => by simpa [gotToken] using hRest x)
          hLen hNp hKMem hKAll hAgree
    · rw [runWrittenFrom_call_forward _ _ _ _ _ _ rfl]
      simp only [runChecked, step, pure_bind, Option.elim, simulateQ_pure, StateT.run_pure]
      rw [prEvent_term1_none]; exact zero_le
    · rw [runWrittenFrom_call_forward _ _ _ _ _ _ rfl]
      simp only [runChecked, step, pure_bind, Option.elim]
      exact ih 0 s kept sentRem known c twc
        (by simpa [isToken] using hTokNext 0)
        (by simpa [hPairFalse] using hPairNext 0)
        (by simpa [gotToken] using hRest 0)
        hLen hNp hKMem hKAll hAgree
    · rw [runWrittenFrom_call_forward _ _ _ _ _ _ rfl]
      simp only [runChecked, step, pure_bind, Option.elim]
      exact ih () s kept sentRem known c twc
        (by simpa [isToken] using hTokNext ())
        (by simpa [hPairFalse] using hPairNext ())
        (by simpa [gotToken] using hRest ())
        hLen hNp hKMem hKAll hAgree

/-! ### 7. The first term's bound -/

theorem kept_table_map_mem (f : S.Cfg × S.Digest → S.Table) :
    ∀ (l : List (S.Cfg × S.Digest)) (tok : S.Cfg × S.Digest),
      tok ∈ l → Kept.table (l.map fun t => (t, f t)) tok = some (f tok)
  | [], _, h => nomatch h
  | hd :: tl, tok, h => by
    by_cases heq : hd = tok
    · subst heq; simp [Kept.table]
    · rcases List.mem_cons.mp h with rfl | htl
      · exact absurd rfl heq
      · simp only [List.map_cons, Kept.table, List.find?_cons, heq]
        exact kept_table_map_mem f tl tok htl

theorem kept_table_map_eq (f : S.Cfg × S.Digest → S.Table) :
    ∀ (l : List (S.Cfg × S.Digest)) (tok : S.Cfg × S.Digest) (tbl : S.Table),
      Kept.table (l.map fun t => (t, f t)) tok = some tbl → tbl = f tok
  | [], _, _, h => by simp [Kept.table] at h
  | hd :: tl, tok, tbl, h => by
    by_cases heq : hd = tok
    · subst heq; simp [Kept.table] at h; exact h.symm
    · simp only [List.map_cons, Kept.table, List.find?_cons, heq] at h
      exact kept_table_map_eq f tl tok tbl h

theorem term1_le_written (hDet : T.Determines)
    {holds : T.Key → List (S.Cfg × S.Digest)}
    {reader : Ins → Program M Out}
    {valid rejected : InsW → Prop} {lost : InsW → Out → Prop}
    {εw : ℕ → ℝ≥0∞} {inputs sent : ℕ}
    (hInputs : ∀ ins, (I.inputs ins).length ≤ inputs)
    (hSent : ∀ ins, CountedAtMost (isToken I) sent (reader ins))
    (hNoPair : ∀ ins, CountedAtMost (isPair I) 0 (reader ins))
    (hKnown : ∀ ins, ChecksKnown I (I.inputs ins) (reader ins))
    (hholds : ∀ ins view s, holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ inputs + sent then tokensOf I ins view else [])
    (hWritten : ∀ Tw : KeyedTable M InsW dec, Tw.Determines →
      Sound Tw draws (written S I reader) valid rejected lost εw)
    (Q : ℕ) (adversary : OracleComp (cspec T S) (Claim M Ins))
    (hQ : IsQueryBoundP adversary (isTableQuery ·) Q) :
    Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
          (committedGameChecked T S draws holds reader adversary)).run ∅}[
        CommittedWins I.beside valid rejected lost r.1.1 ∧ r.1.2 = false] ≤ εw Q := by
  have hSound := hWritten (writtenTable T I) (writtenTable_determines T I)
    Q (advW T S I holds inputs sent adversary)
    (isQueryBoundP_advW (I := I) holds inputs sent adversary Q hQ)
  rw [prEvent_randomOracleLoggedRun_fst] at hSound
  refine le_trans ?_ hSound
  unfold committedGameChecked game gameOver advW
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  obtain ⟨hAdvEq, hAdvGM⟩ := advW_sim_eq_and_goodMarked (I := I) hDet hholds adversary ⟨[], []⟩ ∅
    (goodMarked_empty holds inputs sent)
  have hAdvEq' : (simulateQ (ofFn (writtenTable T I).Cell).romImpl
      ((simulateQ (advWImpl T S I holds inputs sent) adversary).run ⟨∅, ∅, ⟨[], []⟩⟩)).run ∅ =
      mapAdvOut T S I inputs sent <$>
        (simulateQ (ofFn (CCell T S)).romImpl
          ((simulateQ (watch T S holds) adversary).run ⟨[], []⟩)).run ∅ := by
    have h0 : splitHCache (T := T) (S := S) ∅ = ∅ := queryCache_ext_fn fun _ => rfl
    have h1 : splitJunkCache T S I inputs sent ∅ = ∅ :=
      queryCache_ext_fn fun _ => by simp [splitJunkCache]
    have h2 : splitTwCache T S I inputs sent ∅ ⟨[], []⟩ = ∅ :=
      queryCache_ext_fn fun twk => by
        simp only [splitTwCache, QueryCache.toFn_ofFn]
        by_cases h : ∃ hk : IsGoodKey T I inputs sent twk.1,
            twk = goodTwKey T I inputs sent twk.1 ⟨[], []⟩ hk
        · simp only [h, ↓reduceIte]; rfl
        · simp only [h, ↓reduceIte]; rfl
    rw [h0, h1, h2] at hAdvEq
    exact hAdvEq.symm
  rw [hAdvEq', bind_map_left, map_bind, map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun ⟨⟨⟨ins, messages⟩, rec⟩, c⟩ hz => ?_
  obtain ⟨hgm, _⟩ := hAdvGM _ hz
  dsimp only [mapAdvOut]
  set insW := I.beside ins rec.extraction
  by_cases hvr : valid insW ∧ rejected insW
  · have hstep := prEvent_runChecked_le_written (draws := draws) (I := I) hDet (inputs := inputs) (sent := sent)
      lost rec.extraction ins (reader ins)
      ⟨messages, [], 0⟩ (I.first insW) sent (I.inputs ins) c (splitTwCache T S I inputs sent c rec)
      (hSent ins) (hNoPair ins) (hKnown ins)
      (by simp only [tokensOf, messagesOf, List.filterMap_nil, List.append_nil]
          exact Nat.add_le_add_right (hInputs ins) sent)
      (by intro e he; simp [messagesOf] at he)
      (by intro tok htok; rw [I.first_beside]; exact kept_table_map_mem rec.extraction _ tok htok)
      (by intro tok tbl htbl; rw [I.first_beside] at htbl
          exact kept_table_map_eq rec.extraction _ tok tbl htbl)
      (goodCacheAgree_of_splitTwCache hDet)
    rw [runVerifier_written_eq, I.forget_beside]
    have hL : Pr{let x ← ((simulateQ (ofFn (CCell T S)).romImpl
          (runChecked T S draws rec.extraction ins (reader ins) ⟨messages, [], 0⟩ false)).run c >>=
          fun x => pure (((ins, rec.extraction, x.1.1), x.1.2), x.2))}[
        CommittedWins I.beside valid rejected lost x.1.1 ∧ x.1.2 = false] =
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
          (runChecked T S draws rec.extraction ins (reader ins) ⟨messages, [], 0⟩ false)).run c}[
        Term1Ev (T := T) (S := S) lost insW r] := by
      simp only [bind_pure_comp, Functor.map_map]
      refine prEvent_congr _ _ _ fun r => ?_
      simp [CommittedWins, Term1Ev, insW, hvr.1, hvr.2]
      tauto
    have hR : Pr{let x ← ((simulateQ (ofFn (writtenTable T I).Cell).romImpl
          (runWrittenFrom (writtenTable T I) S I draws insW (reader ins) (I.first insW)
            ⟨pairMessages I rec.extraction messages, [], 0⟩)).run
          (splitTwCache T S I inputs sent c rec) >>=
          fun x => pure ((insW, x.1), x.2))}[Wins valid rejected lost x.1] =
      Pr{let r ← (simulateQ (ofFn (writtenTable T I).Cell).romImpl
          (runWrittenFrom (writtenTable T I) S I draws insW (reader ins) (I.first insW)
            ⟨pairMessages I rec.extraction messages, [], 0⟩)).run
          (splitTwCache T S I inputs sent c rec)}[
        WrittenEv (T := T) (I := I) lost insW r] := by
      simp only [bind_pure_comp, Functor.map_map]
      refine prEvent_congr _ _ _ fun r => ?_
      simp [Wins, WrittenEv, hvr.1, hvr.2]
    change Pr{let x ← _}[_] ≤ Pr{let x ← _}[_]
    rw [hL, hR]
    exact hstep
  · have hz : Pr{let x ← ((simulateQ (ofFn (CCell T S)).romImpl
          (runChecked T S draws rec.extraction ins (reader ins) ⟨messages, [], 0⟩ false)).run c >>=
          fun x => pure (((ins, rec.extraction, x.1.1), x.1.2), x.2))}[
        CommittedWins I.beside valid rejected lost x.1.1 ∧ x.1.2 = false] = 0 := by
      rw [prEvent_eq_zero_iff]
      intro r hr hwin
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr
      exact hvr ⟨hwin.1.1, hwin.1.2.1⟩
    change Pr{let x ← _}[_] ≤ _
    rw [hz]; exact zero_le

end WrittenReduction

end ZkcFormal.Committed
