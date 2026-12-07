module

public import ZkcFormal.Committed.WrittenReduction
import all Init.Data.List.Control

@[expose] public section

/-!
The second term of `commitStep`'s bound:
`Pr[disagreed = true] ≤ εS ((Q + 1) * (inputs + sent)) (Qh + own)` (`term2_le_extract`). The
probability that a check passes on an opening that disagrees with the extraction is at most
the module's extraction bound.

We construct `extractComp : OracleComp (bspec S) (List S.Opening)`:
1. Simulate `adversary` (local table cache `tCache`, forwarding hash queries and naming `holds k`
   on every table query).
2. Name all input tokens `I.inputs ins` and the first `sent` token-typed messages of `messages`
   (at most `inputs + sent` terminal namings, so total namings `≤ (Q + 1) * (inputs + sent)`).
3. Simulate `reader ins` up to the FIRST check opening that disagrees with the frozen extraction
   `ext` — returning `[opening]` UNCHECKED so `extractionGame`'s `filterM` runs `S.check opening`
   once, keeping total hash queries of `extractionGame S extractComp` within `Qh + own`.
-/


namespace ZkcFormal.Committed
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal Classical

section ExtractReduction
variable {V : Vocabulary} {M : Model V} {Ins InsW Out Code : Type}
  [Fintype Code] [Nonempty Code] {dec : Decoding M Code}
  {T : KeyedTable M Ins dec} {S : Commitment M} {draws : LawDraws M}
  {I : Tokens S Ins InsW}

@[simp] theorem filterM_nil_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) : ([] : List α).filterM p = pure [] := by
  simp [List.filterM, List.filterAuxM]

@[simp] theorem filterM_singleton_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) (a : α) :
    ([a] : List α).filterM p = p a >>= fun b => pure (if b then [a] else []) := by
  simp only [List.filterM, List.filterAuxM]
  rw [bind_assoc]
  refine bind_congr fun b => ?_
  cases b <;> simp

/-! ### 1. First `sent` token messages & `nameList` -/

/-- The first `n` token-typed messages of a message stream, in order. -/
def firstTokenMsgs (I : Tokens S Ins InsW) :
    ℕ → List ((τ : V.Ty) × M.Val τ) → List (S.Cfg × S.Digest)
  | 0, _ => []
  | _, [] => []
  | n + 1, ⟨τ, x⟩ :: rest =>
      match I.config τ with
      | none => firstTokenMsgs I (n + 1) rest
      | some cfg => (cfg, I.digest τ x) :: firstTokenMsgs I n rest

theorem firstTokenMsgs_length_le (I : Tokens S Ins InsW) (n : ℕ)
    (msgs : List ((τ : V.Ty) × M.Val τ)) :
    (firstTokenMsgs I n msgs).length ≤ n := by
  induction msgs generalizing n with
  | nil => cases n <;> simp [firstTokenMsgs]
  | cons hd rest ih =>
    obtain ⟨τ, x⟩ := hd
    cases n with
    | zero => simp [firstTokenMsgs]
    | succ m =>
      dsimp [firstTokenMsgs]
      cases I.config τ with
      | none => exact ih (m + 1)
      | some cfg =>
        simp only [List.length_cons]
        exact Nat.succ_le_succ (ih m)

theorem firstTokenMsgs_cons_none (I : Tokens S Ins InsW) (n : ℕ)
    (τ : V.Ty) (x : M.Val τ) (rest : List ((σ : V.Ty) × M.Val σ))
    (hnone : I.config τ = none) :
    firstTokenMsgs I n (⟨τ, x⟩ :: rest) = firstTokenMsgs I n rest := by
  cases n with
  | zero => simp [firstTokenMsgs]
  | succ m => simp [firstTokenMsgs, hnone]

theorem firstTokenMsgs_cons_some (I : Tokens S Ins InsW) {n : ℕ} (hpos : 1 ≤ n)
    (τ : V.Ty) (x : M.Val τ) (rest : List ((σ : V.Ty) × M.Val σ))
    (cfg : S.Cfg) (hsome : I.config τ = some cfg) :
    firstTokenMsgs I n (⟨τ, x⟩ :: rest) = (cfg, I.digest τ x) :: firstTokenMsgs I (n - 1) rest := by
  cases n with
  | zero => omega
  | succ m => simp [firstTokenMsgs, hsome]

/-- Name a list of tokens via `bspec S`'s naming oracle. -/
noncomputable def nameList (S : Commitment M) :
    List (S.Cfg × S.Digest) → OracleComp (bspec S) Unit
  | [] => pure ()
  | tok :: rest => liftM ((bspec S).query (.inr (.inr tok))) >>= fun _ => nameList S rest

theorem isQueryBoundP_nameList_naming (toks : List (S.Cfg × S.Digest)) :
    IsQueryBoundP (nameList S toks) (isNaming ·) toks.length := by
  induction toks with
  | nil => simp [nameList, IsQueryBoundP]
  | cons tok rest ih =>
    simp only [nameList, List.length_cons, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr (Nat.succ_pos _), fun _ => ?_⟩
    have hn : isNaming (S := S) (.inr (.inr tok)) = true := rfl
    simpa [hn] using ih

theorem isQueryBoundP_nameList_hash (toks : List (S.Cfg × S.Digest)) :
    IsQueryBoundP (nameList S toks) (isHashB ·) 0 := by
  induction toks with
  | nil => simp [nameList, IsQueryBoundP]
  | cons tok rest ih =>
    simp only [nameList, isQueryBoundP_query_bind_iff]
    have hh : isHashB (S := S) (.inr (.inr tok)) = false := rfl
    refine ⟨Or.inl (by simp [hh]), fun _ => by simpa [hh] using ih⟩

theorem watchNames_preserves_isHashB {A : Type} (oa : OracleComp (bspec S) A)
    (rec : Record S) (n : ℕ) (h : IsQueryBoundP oa (isHashB ·) n) :
    IsQueryBoundP ((simulateQ (watchNames S) oa).run rec) (isHashB ·) n := by
  induction oa using OracleComp.inductionOn generalizing rec n with
  | pure a => simp [IsQueryBoundP]
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hcan, hnext⟩ := h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with u | hq | tok
    · have hf : isHashB (S := S) (.inl u) = false := rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnext
      change IsQueryBoundP (liftM ((bspec S).query (.inl u)) >>= fun v =>
        (simulateQ (watchNames S) (next v)).run rec) (isHashB ·) n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [hf]), fun v => ih v rec n (hnext v)⟩
    · have ht : isHashB (S := S) (.inr (.inl hq)) = true := rfl
      simp only [ht, ↓reduceIte] at hcan hnext
      have hpos : 0 < n := hcan.resolve_left (by simp)
      change IsQueryBoundP (liftM ((bspec S).query (.inr (.inl hq))) >>= fun r : S.Reply =>
        (simulateQ (watchNames S) (next r)).run { rec with log := rec.log ++ [(hq, r)] })
        (isHashB ·) n
      erw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr hpos, fun r =>
        let r' : S.Reply := r
        ih r' { rec with log := rec.log ++ [(hq, r')] } (n - 1) (hnext r')⟩
    · have hf : isHashB (S := S) (.inr (.inr tok)) = false := rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnext
      change IsQueryBoundP (liftM ((bspec S).query (.inr (.inr tok))) >>= fun u =>
        (simulateQ (watchNames S) (next u)).run (rec.mark [tok])) (isHashB ·) n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [hf]), fun u => ih u (rec.mark [tok]) n (hnext u)⟩

/-! ### 2. Adversary & Reader simulation inside `bspec S` -/

/-- State carried by `advBImpl`: local table cache + mirror of `Record S`. -/
structure BState (T : KeyedTable M Ins dec) (S : Commitment M) where
  tCache : (ofFn T.Cell).QueryCache
  record : Record S

noncomputable def advBImpl (T : KeyedTable M Ins dec) (S : Commitment M)
    (holds : T.Key → List (S.Cfg × S.Digest)) :
    QueryImpl (cspec T S) (StateT (BState T S) (OracleComp (bspec S))) :=
  ⟨fun
    | .inl n => fun st =>
        (fun u => (u, st)) <$> liftM ((bspec S).query (.inl n))
    | .inr (.inr q) => fun st =>
        (fun r : S.Reply => (r, { st with record := { st.record with log := st.record.log ++ [(q, r)] } })) <$>
          liftM ((bspec S).query (.inr (.inl q)))
    | .inr (.inl k) => fun st =>
        let st1 : BState T S := { st with record := st.record.mark (holds k) }
        nameList S (holds k) >>= fun _ =>
          match st1.tCache k with
          | some u => pure (u, st1)
          | none =>
              (fun u => (u, { st1 with tCache := st1.tCache.cacheQuery k u })) <$>
                liftComp ($ᵗ (T.Cell k)) (bspec S)⟩

/-- Reader simulator for the second term: stops at the FIRST check opening that disagrees with `ext` and
returns `[opening]` UNCHECKED (so `extractionGame` runs `S.check opening` exactly once!). -/
noncomputable def simReader (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) (ext : S.Cfg × S.Digest → S.Table) (ins : Ins) :
    Program M Out → Feed M Code → (ofFn T.Cell).QueryCache → OracleComp (bspec S) (List S.Opening)
  | .done _, _, _ => pure []
  | .halt _, _, _ => pure []
  | .call op k, s, tc =>
      match op, k with
      | .own (.request service) _ _ operands payload τ, k =>
          match S.opened service operands payload, S.ack τ with
          | some opening, some unit =>
              if S.agrees opening (ext (S.names opening)) then do
                let ok ← hashedB S (S.check opening)
                if ok then simReader T S draws ext ins (k unit) s tc else pure []
              else pure [opening]
          | _, _ => pure []
      | .own (.coin law) [] _ operands payload τ, k =>
          match draws law operands payload τ with
          | some draw =>
              liftComp draw (bspec S) >>= fun v =>
                simReader T S draws ext ins (k v) { s with privates := s.privates + 1 } tc
          | none => pure []
      | .own (.coin law) (_ :: _) at_ _ _ τ, k =>
          if dec.reach at_.site = 0 then
            match (dec.reader at_ law τ).runOn [] with
            | some v =>
                simReader T S draws ext ins (k v)
                  { s with view := s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])] }
                  tc
            | none => pure []
          else
            let key := T.key ins s.view at_.site
            let stepCell (cell : T.Cell key) (tc' : (ofFn T.Cell).QueryCache) :=
              match (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | some v =>
                  simReader T S draws ext ins (k v)
                    { s with view := s.view ++
                        [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))] }
                    tc'
              | none => pure []
            match tc key with
            | some cell => stepCell cell tc
            | none => liftComp ($ᵗ (T.Cell key)) (bspec S) >>= fun cell =>
                stepCell cell (tc.cacheQuery key cell)
      | .give .., k => simReader T S draws ext ins (k ()) s tc
      | .get _ _ at_ τ, k =>
          match s.messages with
          | [] => pure []
          | ⟨τ', x⟩ :: rest =>
              if same : τ' = τ then
                if M.Valid τ (same ▸ x) then
                  simReader T S draws ext ins (k (same ▸ x))
                    { s with messages := rest, view := s.view ++ [.message at_.site τ (same ▸ x)] }
                    tc
                else pure []
              else pure []
      | .hear .., _ => pure []
      | .begin _, k => simReader T S draws ext ins (k 0) s tc
      | .settle _, k => simReader T S draws ext ins (k ()) s tc

/-- The full extraction computation fed to `extractionGame S`. -/
noncomputable def extractComp (T : KeyedTable M Ins dec) (S : Commitment M)
    (I : Tokens S Ins InsW) (draws : LawDraws M) (holds : T.Key → List (S.Cfg × S.Digest))
    (reader : Ins → Program M Out) (sent : ℕ)
    (adversary : OracleComp (cspec T S) (Claim M Ins)) :
    OracleComp (bspec S) (List S.Opening) := do
  let res ← (simulateQ (advBImpl T S holds) adversary).run ⟨∅, ⟨[], []⟩⟩
  let ins := res.1.1
  let messages := res.1.2
  let endToks := I.inputs ins ++ firstTokenMsgs I sent messages
  let _ ← nameList S endToks
  let recEnd := res.2.record.mark endToks
  simReader T S draws recEnd.extraction ins (reader ins) ⟨messages, [], 0⟩ res.2.tCache

/-! ### 3. Query bounds for `extractComp` and `extractionGame S extractComp` -/

theorem isQueryBoundP_advBImpl_naming {holds : T.Key → List (S.Cfg × S.Digest)}
    {m : ℕ} (hHoldsLen : ∀ key, (holds key).length ≤ m)
    {A : Type} (oa : OracleComp (cspec T S) A) (Q : ℕ) (st : BState T S)
    (hQ : IsQueryBoundP oa (isTableQuery ·) Q) :
    IsQueryBoundP ((simulateQ (advBImpl T S holds) oa).run st) (isNaming ·) (Q * m) := by
  induction oa using OracleComp.inductionOn generalizing Q st with
  | pure a => simp [IsQueryBoundP]
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    obtain ⟨hcan, hnext⟩ := hQ
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with n | k | hq
    · have hf : isTableQuery (T := T) (S := S) (.inl n) = false := rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnext
      change IsQueryBoundP (((fun u => (u, st)) <$> liftM ((bspec S).query (.inl n))) >>=
        fun p => (simulateQ (advBImpl T S holds) (next p.1)).run p.2) (isNaming ·) (Q * m)
      rw [bind_map_left, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isNaming]), fun u => ih u Q st (hnext u)⟩
    · have ht : isTableQuery (T := T) (S := S) (.inr (.inl k)) = true := rfl
      simp only [ht, ↓reduceIte] at hcan hnext
      have hpos : 0 < Q := hcan.resolve_left (by simp)
      set st1 : BState T S := { st with record := st.record.mark (holds k) }
      have hEq : Q * m = m + (Q - 1) * m := by
        cases Q with | zero => omega | succ q' => simp [Nat.succ_mul, Nat.add_comm]
      rw [hEq]
      have hName : IsQueryBoundP (nameList S (holds k)) (isNaming ·) m :=
        (isQueryBoundP_nameList_naming (holds k)).mono (hHoldsLen k)
      change IsQueryBoundP ((nameList S (holds k) >>= fun _ => _) >>=
        fun p : (cspec T S).Range (.inr (.inl k)) × BState T S =>
        (simulateQ (advBImpl T S holds) (next p.1)).run p.2) (isNaming ·) (m + (Q - 1) * m)
      rw [bind_assoc]
      refine isQueryBoundP_bind hName fun _ _ => ?_
      cases st1.tCache k with
      | some u =>
        rw [pure_bind]
        exact ih u (Q - 1) st1 (hnext u)
      | none =>
        dsimp only
        erw [bind_map_left]
        have h0 : IsQueryBoundP (liftComp ($ᵗ (T.Cell k)) (bspec S) :
            OracleComp (bspec S) (T.Cell k)) (isNaming ·) 0 := by
          have := isQueryBoundP_liftM_isRight (hs := ofFn (BCell S)) ($ᵗ (T.Cell k))
          rw [isQueryBoundP_iff_isChargeBound] at this ⊢
          refine this.mono_charge (fun t => ?_)
          rcases t with _ | _ | _ <;> simp [isNaming]
        simpa using isQueryBoundP_bind h0 (fun u _ =>
          ih u (Q - 1) { st1 with tCache := st1.tCache.cacheQuery k u } (hnext u))
    · have hf : isTableQuery (T := T) (S := S) (.inr (.inr hq)) = false := rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnext
      change IsQueryBoundP (((fun r : S.Reply => (r, { st with
          record := { st.record with log := st.record.log ++ [(hq, r)] } })) <$>
        liftM ((bspec S).query (.inr (.inl hq)))) >>=
        fun p => (simulateQ (advBImpl T S holds) (next p.1)).run p.2) (isNaming ·) (Q * m)
      rw [bind_map_left]
      erw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isNaming]), fun r =>
        let r' : S.Reply := r
        ih r' Q { st with record := { st.record with log := st.record.log ++ [(hq, r')] } }
          (hnext r')⟩

theorem isQueryBoundP_simReader_naming (ext : S.Cfg × S.Digest → S.Table) (ins : Ins)
    (p : Program M Out) (s : Feed M Code) (tc : (ofFn T.Cell).QueryCache) :
    IsQueryBoundP (simReader T S draws ext ins p s tc) (isNaming ·) 0 := by
  have hlift0 : ∀ {α : Type} (oa : ProbComp α),
      IsQueryBoundP (liftComp oa (bspec S)) (isNaming ·) 0 := by
    intro α oa
    have := isQueryBoundP_liftM_isRight (hs := ofFn (BCell S)) oa
    rw [isQueryBoundP_iff_isChargeBound] at this ⊢
    refine this.mono_charge (fun t => ?_)
    rcases t with _ | _ | _ <;> simp [isNaming]
  have hhashed0 : ∀ {α : Type} (oa : OracleComp (S.Query →ₒ S.Reply) α),
      IsQueryBoundP (hashedB S oa) (isNaming ·) 0 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => simp [hashedB, IsQueryBoundP]
    | query_bind q next ih =>
      simp only [hashedB, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      erw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isNaming]), fun r => ih r⟩
  induction p generalizing s tc with
  | done _ => simp [simReader, IsQueryBoundP]
  | halt _ => simp [simReader, IsQueryBoundP]
  | call op k ih =>
    rcases op with ⟨kind, getters, at_, τ, value⟩ | ⟨kind, giver, at_, τ⟩ |
      ⟨kind, hearers, at_, operands, payload, τ⟩ | ⟨kind, owner, at_, τ⟩ | ⟨at_⟩ | ⟨at_⟩
    · exact ih () s tc
    · simp only [simReader]
      cases s.messages with
      | nil => simp [IsQueryBoundP]
      | cons hd rest =>
        obtain ⟨τ', x⟩ := hd
        by_cases hsame : τ' = τ
        · subst hsame; simp only [dite_true]
          by_cases hval : M.Valid τ' x
          · simp only [ite_eq_left hval]; exact ih x _ tc
          · simp [hval, IsQueryBoundP]
        · simp [hsame, IsQueryBoundP]
    · cases kind with
      | request service =>
        simp only [simReader]
        cases hopen : S.opened service operands payload <;> cases hack : S.ack τ <;>
          simp only []
        · simp [IsQueryBoundP]
        · simp [IsQueryBoundP]
        · simp [IsQueryBoundP]
        · rename_i opening unit
          by_cases hag : S.agrees opening (ext (S.names opening)) = true
          · simp only [hag, ↓reduceIte]
            simpa using isQueryBoundP_bind (hhashed0 (S.check opening)) fun ok _ => by
              cases ok with
              | false => simp [IsQueryBoundP]
              | true => exact ih unit s tc
          · simp [hag, IsQueryBoundP]
      | coin law =>
        cases hearers with
        | nil =>
          simp only [simReader]
          cases draws law operands payload τ with
          | none => simp [IsQueryBoundP]
          | some draw => simpa using isQueryBoundP_bind (hlift0 draw) fun v _ => ih v _ tc
        | cons _ _ =>
          simp only [simReader]
          by_cases hreach : dec.reach at_.site = 0
          · simp only [hreach, ↓reduceIte]
            cases (dec.reader at_ law τ).runOn [] with
            | none => simp [IsQueryBoundP]
            | some v => exact ih v _ tc
          · simp only [hreach, ↓reduceIte]
            cases htc : tc (T.key ins s.view at_.site) with
            | some cell =>
              simp only []
              cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | none => simp [IsQueryBoundP]
              | some v => exact ih v _ tc
            | none =>
              simp only []
              simpa using isQueryBoundP_bind (hlift0 ($ᵗ (T.Cell (T.key ins s.view at_.site))))
                fun cell _ => by
                  cases (dec.reader at_ law τ).runOn (List.ofFn cell) with
                  | none => simp [IsQueryBoundP]
                  | some v => exact ih v _ _
    · simp [simReader, IsQueryBoundP]
    · exact ih 0 s tc
    · exact ih () s tc

theorem isQueryBoundP_extractComp_naming {holds : T.Key → List (S.Cfg × S.Digest)}
    {reader : Ins → Program M Out} {inputs sent : ℕ}
    (hInputs : ∀ ins, (I.inputs ins).length ≤ inputs)
    (hHoldsLen : ∀ key, (holds key).length ≤ inputs + sent)
    (Q : ℕ) (adversary : OracleComp (cspec T S) (Claim M Ins))
    (hQ : IsQueryBoundP adversary (isTableQuery ·) Q) :
    IsQueryBoundP (extractComp T S I draws holds reader sent adversary) (isNaming ·)
      ((Q + 1) * (inputs + sent)) := by
  unfold extractComp
  have h1 := isQueryBoundP_advBImpl_naming hHoldsLen adversary Q ⟨∅, ⟨[], []⟩⟩ hQ
  have hEq : (Q + 1) * (inputs + sent) = Q * (inputs + sent) + (inputs + sent) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hEq]
  refine isQueryBoundP_bind h1 fun res _ => ?_
  have hLen : (I.inputs res.1.1 ++ firstTokenMsgs I sent res.1.2).length ≤ inputs + sent := by
    rw [List.length_append]
    exact Nat.add_le_add (hInputs res.1.1) (firstTokenMsgs_length_le I sent res.1.2)
  have h2 := (isQueryBoundP_nameList_naming (I.inputs res.1.1 ++ firstTokenMsgs I sent res.1.2)).mono hLen
  simpa using isQueryBoundP_bind h2 fun _ _ =>
    isQueryBoundP_simReader_naming _ res.1.1 (reader res.1.1) ⟨res.1.2, [], 0⟩ res.2.tCache

theorem isQueryBoundP_advBImpl_hash (holds : T.Key → List (S.Cfg × S.Digest))
    {A : Type} (oa : OracleComp (cspec T S) A) (Qh : ℕ) (st : BState T S)
    (hQh : IsQueryBoundP oa (isHashQuery ·) Qh) :
    IsQueryBoundP ((simulateQ (advBImpl T S holds) oa).run st) (isHashB ·) Qh := by
  induction oa using OracleComp.inductionOn generalizing Qh st with
  | pure a => simp [IsQueryBoundP]
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at hQh
    obtain ⟨hcan, hnext⟩ := hQh
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with n | k | hq
    · have hf : isHashQuery (T := T) (S := S) (.inl n) = false := rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnext
      change IsQueryBoundP (((fun u => (u, st)) <$> liftM ((bspec S).query (.inl n))) >>=
        fun p => (simulateQ (advBImpl T S holds) (next p.1)).run p.2) (isHashB ·) Qh
      rw [bind_map_left, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isHashB]), fun u => ih u Qh st (hnext u)⟩
    · have hf : isHashQuery (T := T) (S := S) (.inr (.inl k)) = false := rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnext
      set st1 : BState T S := { st with record := st.record.mark (holds k) }
      change IsQueryBoundP ((nameList S (holds k) >>= fun _ => _) >>=
        fun p : (cspec T S).Range (.inr (.inl k)) × BState T S =>
        (simulateQ (advBImpl T S holds) (next p.1)).run p.2) (isHashB ·) Qh
      rw [bind_assoc]
      have hName := isQueryBoundP_nameList_hash (S := S) (holds k)
      have hCont : ∀ (_ : Unit) (_ : () ∈ support (nameList S (holds k))),
          IsQueryBoundP ((match st1.tCache k with
            | some u => pure (u, st1)
            | none => (fun u => (u, { st1 with tCache := st1.tCache.cacheQuery k u })) <$>
                liftComp ($ᵗ (T.Cell k)) (bspec S)) >>= fun p =>
            (simulateQ (advBImpl T S holds) (next p.1)).run p.2) (isHashB ·) Qh := by
        intro _ _
        cases st1.tCache k with
        | some u => rw [pure_bind]; exact ih u Qh st1 (hnext u)
        | none =>
          rw [bind_map_left]
          have h0 : IsQueryBoundP (liftComp ($ᵗ (T.Cell k)) (bspec S) :
              OracleComp (bspec S) (T.Cell k)) (isHashB ·) 0 := by
            have := isQueryBoundP_liftM_isRight (hs := ofFn (BCell S)) ($ᵗ (T.Cell k))
            rw [isQueryBoundP_iff_isChargeBound] at this ⊢
            refine this.mono_charge (fun t => ?_)
            rcases t with _ | _ | _ <;> simp [isHashB]
          simpa using isQueryBoundP_bind h0 fun u _ =>
            ih u Qh { st1 with tCache := st1.tCache.cacheQuery k u } (hnext u)
      simpa using isQueryBoundP_bind hName hCont
    · have ht : isHashQuery (T := T) (S := S) (.inr (.inr hq)) = true := rfl
      simp only [ht, ↓reduceIte] at hcan hnext
      have hpos : 0 < Qh := hcan.resolve_left (by simp)
      change IsQueryBoundP (((fun r : S.Reply => (r, { st with
          record := { st.record with log := st.record.log ++ [(hq, r)] } })) <$>
        liftM ((bspec S).query (.inr (.inl hq)))) >>=
        fun p => (simulateQ (advBImpl T S holds) (next p.1)).run p.2) (isHashB ·) Qh
      rw [bind_map_left]
      erw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr hpos, fun r =>
        let r' : S.Reply := r
        ih r' (Qh - 1)
          { st with record := { st.record with log := st.record.log ++ [(hq, r')] } }
          (hnext r')⟩

omit [Fintype Code] [Nonempty Code] in
/-- Helper: transporting a hash query bound from `hashed T S oa >>= cont₁` to
`hashedB S oa >>= cont₂`. -/
theorem isQueryBoundP_hashed_transport {α β γ : Type}
    (oa : OracleComp (S.Query →ₒ S.Reply) α)
    (cont₁ : α → OracleComp (cspec T S) β) (cont₂ : α → OracleComp (bspec S) γ) (n : ℕ)
    (h1 : IsQueryBoundP (hashed T S oa >>= cont₁) (isHashQuery ·) n)
    (hcont : ∀ a m, IsQueryBoundP (cont₁ a) (isHashQuery ·) m →
      IsQueryBoundP (cont₂ a) (isHashB ·) m) :
    IsQueryBoundP (hashedB S oa >>= cont₂) (isHashB ·) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    simp only [hashed, hashedB, simulateQ_pure, pure_bind] at h1 ⊢
    exact hcont a n h1
  | query_bind q next ih =>
    simp only [hashed, hashedB, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, bind_assoc] at h1 ⊢
    erw [isQueryBoundP_query_bind_iff] at h1 ⊢
    obtain ⟨hcan, hnext⟩ := h1
    have ht1 : isHashQuery (T := T) (S := S) (.inr (.inr q)) = true := rfl
    have ht2 : isHashB (S := S) (.inr (.inl q)) = true := rfl
    simp only [ht1, ↓reduceIte] at hcan hnext
    simp only [ht2, ↓reduceIte]
    exact ⟨hcan, fun r => ih r (n - 1) (hnext r)⟩

/-- Helper: extracting a query bound of a continuation after a 0-hash-query prefix `oa`. -/
theorem isQueryBoundP_of_bind_zero_hash {ι : Type} {spec : OracleSpec ι} {p : ι → Prop}
    [DecidablePred p] {α β : Type} (oa : OracleComp spec α) (ob : α → OracleComp spec β) (n : ℕ)
    (h0 : IsQueryBoundP oa p 0) (hbind : IsQueryBoundP (oa >>= ob) p n) :
    ∀ a ∈ support oa, IsQueryBoundP (ob a) p n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro x hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; simpa using hbind
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    have hnot : ¬ p q := by
      rcases h0.1 with hn | hpos
      · exact hn
      · omega
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at hbind
    intro x hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, _, hux⟩ := hx
    have hnext := hbind.2 u
    simp only [hnot, ↓reduceIte] at hnext
    have h0u := h0.2 u
    simp only [hnot, ↓reduceIte] at h0u
    exact ih u h0u hnext x hux

/-- Core hash-budget lemma: running `simReader` followed by `filterM S.check` uses at most as
many hash queries as `runCommittedFrom`! (Stops at the first disagreeing opening unchecked, so
`filterM` runs `S.check` on it exactly once — matching `Qh + own`, not `Qh + 2 * own`!) -/
theorem isQueryBoundP_simReader_then_filterM {α : Type}
    (post : List S.Opening → Record S → α)
    (ext : S.Cfg × S.Digest → S.Table) (ins : Ins)
    (p : Program M Out) :
    ∀ (s : Feed M Code) (tc : (ofFn T.Cell).QueryCache) (rec : Record S) (n : ℕ),
      IsQueryBoundP (runCommittedFrom T S draws ins p s) (isHashQuery ·) n →
      IsQueryBoundP
        (((simulateQ (watchNames S) (simReader T S draws ext ins p s tc)).run rec) >>=
          fun given => (given.1.filterM fun o => hashedB S (S.check o)) >>=
            fun acc => pure (post acc given.2)) (isHashB ·) n := by
  have hliftB0 : ∀ {β : Type} (oa : ProbComp β),
      IsQueryBoundP (liftComp oa (bspec S)) (isHashB ·) 0 := by
    intro β oa
    have := isQueryBoundP_liftM_isRight (hs := ofFn (BCell S)) oa
    rw [isQueryBoundP_iff_isChargeBound] at this ⊢
    refine this.mono_charge (fun t => ?_)
    rcases t with _ | _ | _ <;> simp [isHashB]
  have hliftC0 : ∀ {β : Type} (oa : ProbComp β),
      IsQueryBoundP (liftComp oa (cspec T S)) (isHashQuery ·) 0 := by
    intro β oa
    have := isQueryBoundP_liftM_isRight (hs := ofFn (CCell T S)) oa
    rw [isQueryBoundP_iff_isChargeBound] at this ⊢
    refine this.mono_charge (fun t => ?_)
    rcases t with _ | _ | _ <;> simp [isHashQuery]
  induction p with
  | done _ =>
    intro s tc rec n _
    simp [simReader, IsQueryBoundP]
  | halt _ =>
    intro s tc rec n _
    simp [simReader, IsQueryBoundP]
  | call op k ih =>
    intro s tc rec n hBound
    rw [runCommittedFrom_call] at hBound
    rcases op with ⟨kind, getters, at_, τ, value⟩ | ⟨kind, giver, at_, τ⟩ |
      ⟨kind, hearers, at_, operands, payload, τ⟩ | ⟨kind, owner, at_, τ⟩ | ⟨at_⟩ | ⟨at_⟩
    · simp only [committedStep, step, pure_bind] at hBound
      exact ih () s tc rec n hBound
    · simp only [simReader, committedStep, step] at hBound ⊢
      cases hmsg : s.messages with
      | nil => simp [IsQueryBoundP]
      | cons hd rest =>
        obtain ⟨τ', x⟩ := hd
        simp only [hmsg] at hBound
        by_cases hsame : τ' = τ
        · subst hsame
          by_cases hval : M.Valid τ' x
          · simp only [dite_true, ite_eq_left hval, pure_bind] at hBound ⊢
            exact ih x _ tc rec n hBound
          · simp [hval, IsQueryBoundP]
        · simp [hsame, IsQueryBoundP]
    · cases kind with
      | request service =>
        simp only [simReader, committedStep] at hBound ⊢
        cases hopen : S.opened service operands payload with
        | none => simp [IsQueryBoundP]
        | some opening =>
          cases hack : S.ack τ with
          | none => simp [IsQueryBoundP]
          | some unit =>
            simp only [hopen, hack, bind_assoc] at hBound ⊢
            have hBound' : IsQueryBoundP (hashed T S (S.check opening) >>= fun ok =>
                if ok = true then runCommittedFrom T S draws ins (k unit) s else pure none)
                (isHashQuery ·) n := by
              refine Eq.mp ?_ hBound
              congr 1; refine bind_congr fun ok => ?_; cases ok <;> simp
            by_cases hag : S.agrees opening (ext (S.names opening)) = true
            · simp only [hag, ↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
              have hwatch_hashed : ∀ (oa : OracleComp (S.Query →ₒ S.Reply) Bool)
                  (cont : Bool → Record S → OracleComp (bspec S) α) (m : ℕ),
                  IsQueryBoundP (hashed T S oa >>= fun ok =>
                    if ok = true then runCommittedFrom T S draws ins (k unit) s else pure none)
                    (isHashQuery ·) m →
                  (∀ ok r m', IsQueryBoundP
                      (if ok = true then runCommittedFrom T S draws ins (k unit) s else pure none)
                      (isHashQuery ·) m' →
                    IsQueryBoundP (cont ok r) (isHashB ·) m') →
                  IsQueryBoundP (((simulateQ (watchNames S) (hashedB S oa)).run rec) >>=
                    fun p => cont p.1 p.2) (isHashB ·) m := by
                intro oa cont m hB hC
                induction oa using OracleComp.inductionOn generalizing rec m with
                | pure a =>
                  simp only [hashed, hashedB, simulateQ_pure, StateT.run_pure, pure_bind] at hB ⊢
                  exact hC a rec m hB
                | query_bind q next ihq =>
                  simp only [hashed, hashedB, simulateQ_bind, simulateQ_query,
                    OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind,
                    bind_assoc] at hB ⊢
                  erw [isQueryBoundP_query_bind_iff] at hB
                  obtain ⟨hcan, hnext⟩ := hB
                  have ht1 : isHashQuery (T := T) (S := S) (.inr (.inr q)) = true := rfl
                  simp only [ht1, ↓reduceIte] at hcan hnext
                  have hpos : 0 < m := hcan.resolve_left (by simp)
                  change IsQueryBoundP (liftM ((bspec S).query (.inr (.inl q))) >>= fun r : S.Reply =>
                    ((simulateQ (watchNames S) (hashedB S (next r))).run
                      { rec with log := rec.log ++ [(q, r)] }) >>= fun p => cont p.1 p.2)
                    (isHashB ·) m
                  erw [isQueryBoundP_query_bind_iff]
                  exact ⟨Or.inr hpos, fun r =>
                    let r' : S.Reply := r
                    let q' : S.Query := q
                    ihq r' { rec with log := rec.log ++ [(q', r')] } (m - 1)
                      (hnext r')⟩
              refine hwatch_hashed (S.check opening)
                (fun ok r =>
                  ((simulateQ (watchNames S)
                    (if ok = true then simReader T S draws ext ins (k unit) s tc else pure [])).run r) >>=
                    fun given => (given.1.filterM fun o => hashedB S (S.check o)) >>=
                      fun acc => pure (post acc given.2)) n hBound' fun ok r m' hm' => ?_
              · cases ok with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure,
                    pure_bind, filterM_nil_eq]
                  simp [IsQueryBoundP]
                | true =>
                  simp only [↓reduceIte] at hm' ⊢
                  exact ih unit s tc r m' hm'
            · simp only [hag, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure,
                pure_bind, filterM_singleton_eq, bind_assoc]
              refine isQueryBoundP_hashed_transport (S.check opening)
                (fun ok => if ok = true then runCommittedFrom T S draws ins (k unit) s else pure none)
                (fun ok => pure (post (if ok = true then [opening] else []) rec)) n hBound'
                (fun _ _ _ => by simp [IsQueryBoundP])
      | coin law =>
        cases hearers with
        | nil =>
          simp only [simReader, committedStep, step, committedArms] at hBound ⊢
          cases hdraw : draws law operands payload τ with
          | none => simp [IsQueryBoundP]
          | some draw =>
            simp only [hdraw, bind_map_left, simulateQ_bind, StateT.run_bind,
              bind_assoc] at hBound ⊢
            have hCont := isQueryBoundP_of_bind_zero_hash (liftComp draw (cspec T S)) _ n
              (hliftC0 draw) hBound
            have hWatch0 : IsQueryBoundP
                ((simulateQ (watchNames S) (liftComp draw (bspec S))).run rec) (isHashB ·) 0 :=
              watchNames_preserves_isHashB _ rec 0 (hliftB0 draw)
            have hSim : IsQueryBoundP
                (((simulateQ (watchNames S) (liftComp draw (bspec S))).run rec) >>= fun p =>
                  ((simulateQ (watchNames S)
                    (simReader T S draws ext ins (k p.1) { s with privates := s.privates + 1 } tc)).run
                    p.2) >>= fun given => (given.1.filterM fun o => hashedB S (S.check o)) >>=
                      fun acc => pure (post acc given.2))
                (isHashB ·) (0 + n) := by
              refine isQueryBoundP_bind hWatch0 fun ⟨v, r'⟩ hv => ?_
              have hv_draw : v ∈ support (liftComp draw (cspec T S)) := by
                have hsupp : ∀ {α : Type} (oa : ProbComp α) (r : Record S) (x : α × Record S),
                    x ∈ support ((simulateQ (watchNames S) (liftComp oa (bspec S))).run r) →
                      x.1 ∈ support oa := by
                  intro α oa
                  induction oa using OracleComp.inductionOn with
                  | pure a =>
                    intro r x hx
                    simp only [liftComp_pure, simulateQ_pure, StateT.run_pure, support_pure,
                      Set.mem_singleton_iff] at hx
                    subst hx; simp
                  | query_bind u next ihu =>
                    intro r x hx
                    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind] at hx
                    change x ∈ support (liftM ((bspec S).query (.inl u)) >>= fun v =>
                      (simulateQ (watchNames S) (liftComp (next v) (bspec S))).run r) at hx
                    rw [mem_support_bind_iff] at hx
                    obtain ⟨v, hv', hx'⟩ := hx
                    rw [mem_support_bind_iff]
                    exact ⟨v, by simp, ihu v r x hx'⟩
                have hd := hsupp draw rec (v, r') hv
                have hliftMem : ∀ {α : Type} (oa : ProbComp α) (a : α),
                    a ∈ support oa → a ∈ support (liftComp oa (cspec T S)) := by
                  intro α oa
                  induction oa using OracleComp.inductionOn with
                  | pure x => intro a ha; simp at ha ⊢; exact ha
                  | query_bind u next ihu =>
                    intro a ha
                    rw [mem_support_bind_iff] at ha
                    obtain ⟨w, _, hwa⟩ := ha
                    rw [liftComp_bind, mem_support_bind_iff]
                    refine ⟨w, ?_, ihu w a hwa⟩
                    change w ∈ support (liftM ((cspec T S).query (.inl u)) :
                      OracleComp (cspec T S) (Fin (u + 1)))
                    rw [OracleComp.support_liftM_query]; trivial
                exact hliftMem draw v hd
              exact ih v { s with privates := s.privates + 1 } tc r' n (hCont v hv_draw)
            simpa using hSim
        | cons h₀ hs =>
          simp only [simReader, committedStep, step, committedArms, codesAt] at hBound ⊢
          by_cases hreach : dec.reach at_.site = 0
          · simp only [hreach, ↓reduceIte, pure_bind] at hBound ⊢
            cases hrun : (dec.reader at_ law τ).runOn [] with
            | none => simp [IsQueryBoundP]
            | some v =>
              simp only [hrun, pure_bind] at hBound ⊢
              exact ih v _ tc rec n hBound
          · simp only [hreach, ↓reduceIte, bind_map_left, bind_assoc] at hBound ⊢
            have hq0 : IsQueryBoundP
                (liftM ((cspec T S).query (.inr (.inl (T.key ins s.view at_.site)))) :
                  OracleComp (cspec T S) (T.Cell (T.key ins s.view at_.site))) (isHashQuery ·) 0 := by
              erw [isQueryBoundP_query_iff]; intro h; cases h
            have hCellBound := isQueryBoundP_of_bind_zero_hash _ _ n hq0 hBound
            have hEachCell : ∀ (cell : T.Cell (T.key ins s.view at_.site))
                (tc' : (ofFn T.Cell).QueryCache) (r' : Record S),
                IsQueryBoundP
                  (((simulateQ (watchNames S)
                    (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
                      | some v => simReader T S draws ext ins (k v)
                          { s with view := s.view ++
                            [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))] } tc'
                      | none => pure [])).run r') >>=
                    fun given => (given.1.filterM fun o => hashedB S (S.check o)) >>=
                      fun acc => pure (post acc given.2)) (isHashB ·) n := by
              intro cell tc' r'
              have hmemCell : cell ∈ support (liftM ((cspec T S).query (.inr (.inl (T.key ins s.view at_.site)))) :
                  OracleComp (cspec T S) (T.Cell (T.key ins s.view at_.site))) := by
                erw [OracleComp.support_liftM_query]; trivial
              have hc := hCellBound cell hmemCell
              cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | none => simp [IsQueryBoundP]
              | some v =>
                simp only [hrun, pure_bind] at hc ⊢
                exact ih v _ tc' r' n hc
            cases tc (T.key ins s.view at_.site) with
            | some cell => exact hEachCell cell tc rec
            | none =>
              simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
              have hW0 : IsQueryBoundP
                  ((simulateQ (watchNames S)
                    (liftComp ($ᵗ (T.Cell (T.key ins s.view at_.site))) (bspec S))).run rec)
                  (isHashB ·) 0 :=
                watchNames_preserves_isHashB _ rec 0 (hliftB0 _)
              exact (isQueryBoundP_bind hW0 fun x _ =>
                hEachCell x.1 (tc.cacheQuery (T.key ins s.view at_.site) x.1) x.2).mono (by omega)
    · simp [simReader, IsQueryBoundP]
    · simp only [committedStep, step, pure_bind] at hBound
      exact ih 0 s tc rec n hBound
    · simp only [committedStep, step, pure_bind] at hBound
      exact ih () s tc rec n hBound

theorem isQueryBoundP_extractionGame_extractComp
    {holds : T.Key → List (S.Cfg × S.Digest)} {reader : Ins → Program M Out}
    {sent own : ℕ}
    (hOwn : ∀ ins messages,
      IsQueryBoundP (committedRun T S draws reader ins messages) (isHashQuery ·) own)
    (Qh : ℕ) (adversary : OracleComp (cspec T S) (Claim M Ins))
    (hQh : IsQueryBoundP adversary (isHashQuery ·) Qh) :
    IsQueryBoundP
      (extractionGame S (extractComp T S I draws holds reader sent adversary))
      (isHashB ·) (Qh + own) := by
  unfold extractionGame extractComp
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  have h1 : IsQueryBoundP
      ((simulateQ (watchNames S) ((simulateQ (advBImpl T S holds) adversary).run ⟨∅, ⟨[], []⟩⟩)).run
        ⟨[], []⟩) (isHashB ·) Qh :=
    watchNames_preserves_isHashB _ ⟨[], []⟩ Qh
      (isQueryBoundP_advBImpl_hash holds adversary Qh ⟨∅, ⟨[], []⟩⟩ hQh)
  refine isQueryBoundP_bind h1 fun ⟨⟨⟨ins, messages⟩, bst⟩, rec⟩ _ => ?_
  have h2 : IsQueryBoundP
      ((simulateQ (watchNames S) (nameList S (I.inputs ins ++ firstTokenMsgs I sent messages))).run rec)
      (isHashB ·) 0 :=
    watchNames_preserves_isHashB _ rec 0 (isQueryBoundP_nameList_hash _)
  have h3 := isQueryBoundP_bind h2 fun x _ =>
    isQueryBoundP_simReader_then_filterM (draws := draws)
      (fun accepted r => accepted.any fun opening =>
        r.marks.any (fun m => decide (m.1 = S.names opening)) &&
          !S.agrees opening (r.extraction (S.names opening)))
      (bst.record.mark (I.inputs ins ++ firstTokenMsgs I sent messages)).extraction ins
      (reader ins) ⟨messages, [], 0⟩ bst.tCache x.2 own (hOwn ins messages)
  simpa only [Nat.zero_add, bind_assoc] using h3

/-! ### 4. Exact probability equality for the second term -/

/-- Cache agreement between committed cache `c`, local table cache `tc`, and `bspec` cache `bc`. -/
def BCacheAgree (c : (ofFn (CCell T S)).QueryCache)
    (tc : (ofFn T.Cell).QueryCache) (bc : (ofFn (BCell S)).QueryCache) : Prop :=
  (∀ k : T.Key, c (.inl k) = tc k) ∧ (∀ q : S.Query, c (.inr q) = bc (.inl q))

omit [Fintype Code] [Nonempty Code] in
theorem bCacheAgree_empty :
    BCacheAgree (T := T) (S := S) ∅ ∅ ∅ := ⟨fun _ => rfl, fun _ => rfl⟩

omit [Fintype Code] [Nonempty Code] in
/-- Running `nameList S toks` under `watchNames` and `romImpl` preserves `BCacheAgree` and
updates `rec ↦ rec.mark toks` deterministically. -/
theorem prEvent_nameList_bind
    (toks : List (S.Cfg × S.Digest)) (rec : Record S)
    (c : (ofFn (CCell T S)).QueryCache) (tc : (ofFn T.Cell).QueryCache)
    (bc : (ofFn (BCell S)).QueryCache)
    (hAgree : BCacheAgree c tc bc)
    (cont : Record S → (ofFn (BCell S)).QueryCache → ProbComp Prop)
    (p : ℝ≥0∞)
    (hCont : ∀ bc', BCacheAgree c tc bc' → prEvent (cont (rec.mark toks) bc') = p) :
    prEvent (((simulateQ (ofFn (BCell S)).romImpl
        ((simulateQ (watchNames S) (nameList S toks)).run rec)).run bc) >>=
      fun x => cont x.1.2 x.2) = p := by
  induction toks generalizing rec bc with
  | nil =>
    simp only [nameList, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hCont bc hAgree
  | cons tok rest ih =>
    simp only [nameList, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    have hstep : (simulateQ (ofFn (BCell S)).romImpl
        ((watchNames S (.inr (.inr tok))).run rec)).run bc =
        (fun x => ((x.1, rec.mark [tok]), x.2)) <$>
          ((ofFn (BCell S)).randomOracle (.inr tok)).run bc := by
      dsimp [watchNames]
      simp only [pure_bind]
      exact romImpl_run_state_inr (R := BCell S) (.inr tok) (rec.mark [tok]) bc
    erw [hstep]
    rw [bind_map_left]
    have hEq : (rec.mark [tok]).mark rest = rec.mark (tok :: rest) := by
      simp [Record.mark]
    cases hbc : bc (.inr tok) with
    | some u =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hbc, pure_bind]
      exact ih (rec.mark [tok]) bc hAgree (hEq ▸ hCont)
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hbc, bind_map_left]
      have hEach : ∀ u : BCell S (.inr tok),
          prEvent (((simulateQ (ofFn (BCell S)).romImpl
              ((simulateQ (watchNames S) (nameList S rest)).run (rec.mark [tok]))).run
              (bc.cacheQuery (.inr tok) u)) >>= fun x => cont x.1.2 x.2) = p := by
        intro u
        refine ih (rec.mark [tok]) (bc.cacheQuery (.inr tok) u) ?_ (hEq ▸ hCont)
        refine ⟨hAgree.1, fun q => ?_⟩
        rw [cacheQuery_apply_ne bc (.inr tok) u Sum.inl_ne_inr]
        exact hAgree.2 q
      rw [prEvent_bind_eq_tsum_prEvent]
      simp only [hEach]
      rw [ENNReal.tsum_mul_right]
      have hsum : ∑' x : BCell S (.inr tok), Pr{let z ← ($ᵗ (BCell S (.inr tok)))}[z = x] = 1 := by
        have ht := prEvent_bind_eq_tsum_prEvent ($ᵗ (BCell S (.inr tok))) (fun _ => pure True)
        have hpt : prEvent (pure True : ProbComp Prop) = 1 := by simp
        simp only [hpt, mul_one] at ht
        rw [OracleComp.prEvent_bind_const, hpt] at ht
        exact ht.symm
      erw [hsum, one_mul]

/-- Exact probability equality across `adversary`: any continuation invariant under `BCacheAgree`
gives the same probability under `watch` (LHS) as under `watchNames ∘ advBImpl` (RHS). -/
theorem prEvent_advB_eq {holds : T.Key → List (S.Cfg × S.Digest)}
    {A : Type} (oa : OracleComp (cspec T S) A)
    (contL : A → Record S → (ofFn (CCell T S)).QueryCache → ProbComp Prop)
    (contR : A → BState T S → Record S → (ofFn (BCell S)).QueryCache → ProbComp Prop)
    (hCont : ∀ a rec c tc bc, BCacheAgree c tc bc →
      prEvent (contL a rec c) = prEvent (contR a ⟨tc, rec⟩ rec bc)) :
    ∀ (rec : Record S) (c : (ofFn (CCell T S)).QueryCache)
      (tc : (ofFn T.Cell).QueryCache) (bc : (ofFn (BCell S)).QueryCache),
      BCacheAgree c tc bc →
      prEvent (((simulateQ (ofFn (CCell T S)).romImpl
          ((simulateQ (watch T S holds) oa).run rec)).run c) >>= fun x => contL x.1.1 x.1.2 x.2) =
      prEvent (((simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S) ((simulateQ (advBImpl T S holds) oa).run ⟨tc, rec⟩)).run
            rec)).run bc) >>= fun x => contR x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rec c tc bc hAgree
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hCont a rec c tc bc hAgree
  | query_bind q next ih =>
    intro rec c tc bc hAgree
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    rcases q with n | k | hq
    · -- Uniform draw
      have hL := romImpl_run_state_inl (R := CCell T S) n rec c
      have hR : (simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S) ((advBImpl T S holds (.inl n)).run ⟨tc, rec⟩)).run rec)).run bc =
          (fun u => (((u, BState.mk tc rec), rec), bc)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
        change (simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S) ((fun u => (u, BState.mk tc rec)) <$>
            liftM ((bspec S).query (.inl n)))).run rec)).run bc = _
        erw [simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map,
          romImpl_run_state_inl (R := BCell S) n rec bc]
        simp [map_eq_bind_pure_comp, bind_assoc]
      erw [hL, hR]
      erw [bind_map_left, bind_map_left]
      exact prEvent_bind_congr_of_support _ _ _ fun u _ => ih u rec c tc bc hAgree
    · -- Table query `k`
      set rec' := rec.mark (holds k)
      have hL : (simulateQ (ofFn (CCell T S)).romImpl
          ((watch T S holds (.inr (.inl k))).run rec)).run c =
          (fun p => ((p.1, rec'), p.2)) <$> ((ofFn (CCell T S)).randomOracle (.inl k)).run c := by
        dsimp [watch]
        simp only [pure_bind]
        exact romImpl_run_state_inr (R := CCell T S) (.inl k) rec' c
      erw [hL]
      rw [bind_map_left]
      have hstepR : ((simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S) ((advBImpl T S holds (.inr (.inl k))).run ⟨tc, rec⟩)).run rec)).run bc) =
          (((simulateQ (ofFn (BCell S)).romImpl
            ((simulateQ (watchNames S) (nameList S (holds k))).run rec)).run bc) >>= fun x =>
            (simulateQ (ofFn (BCell S)).romImpl
              ((simulateQ (watchNames S) (match tc k with
                | some u => pure (u, BState.mk tc rec')
                | none => (fun u => (u, BState.mk (tc.cacheQuery k u) rec')) <$>
                    liftComp ($ᵗ (T.Cell k)) (bspec S))).run x.1.2)).run x.2) := by
        change (simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S) (nameList S (holds k) >>= fun _ =>
            match tc k with
            | some u => pure (u, BState.mk tc rec')
            | none => (fun u => (u, BState.mk (tc.cacheQuery k u) rec')) <$>
                liftComp ($ᵗ (T.Cell k)) (bspec S))).run rec)).run bc = _
        simp only [simulateQ_bind, StateT.run_bind]
      erw [hstepR, bind_assoc]
      symm
      refine prEvent_nameList_bind (holds k) rec c tc bc hAgree
        (fun r' bc' =>
          ((simulateQ (ofFn (BCell S)).romImpl
            ((simulateQ (watchNames S) (match tc k with
              | some u => pure (u, BState.mk tc rec')
              | none => (fun u => (u, BState.mk (tc.cacheQuery k u) rec')) <$>
                  liftComp ($ᵗ (T.Cell k)) (bspec S))).run r')).run bc') >>= fun x =>
            ((simulateQ (ofFn (BCell S)).romImpl
              ((simulateQ (watchNames S)
                ((simulateQ (advBImpl T S holds) (next x.1.1.1)).run x.1.1.2)).run
                x.1.2)).run x.2) >>= fun y => contR y.1.1.1 y.1.1.2 y.1.2 y.2)
        _ fun bc' hAgree' => ?_
      have htk : tc k = c (.inl k) := (hAgree'.1 k).symm
      cases hck : c (.inl k) with
      | some u =>
        have hstepL : ((ofFn (CCell T S)).randomOracle (.inl k)).run c = pure (u, c) := by
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hck]
        rw [hstepL, pure_bind]
        simp only [htk, hck, simulateQ_pure, StateT.run_pure, pure_bind]
        exact (ih u rec' c tc bc' hAgree').symm
      | none =>
        have hstepL : ((ofFn (CCell T S)).randomOracle (.inl k)).run c =
            (fun u => (u, c.cacheQuery (.inl k) u)) <$> ($ᵗ (T.Cell k)) := by
          rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hck]; rfl
        erw [hstepL, bind_map_left]
        simp only [htk, hck, simulateQ_map, StateT.run_map]
        have hLiftR : (simulateQ (ofFn (BCell S)).romImpl
            ((simulateQ (watchNames S) (liftComp ($ᵗ (T.Cell k)) (bspec S))).run rec')).run bc' =
            (fun u => ((u, rec'), bc')) <$> ($ᵗ (T.Cell k)) := by
          have hgen : ∀ {α : Type} (oa : ProbComp α),
              (simulateQ (ofFn (BCell S)).romImpl
                ((simulateQ (watchNames S) (liftComp oa (bspec S))).run rec')).run bc' =
                (fun u => ((u, rec'), bc')) <$> oa := by
            intro α oa
            induction oa using OracleComp.inductionOn with
            | pure a => simp []
            | query_bind u next ihu =>
              simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
              erw [romImpl_run_state_inl (R := BCell S) u rec' bc']
              rw [bind_map_left, map_bind]
              exact bind_congr fun v => ihu v
          exact hgen ($ᵗ (T.Cell k))
        rw [hLiftR]
        erw [bind_map_left, bind_map_left]
        refine prEvent_bind_congr_of_support ($ᵗ (T.Cell k)) _ _ fun u _ => ?_
        have hAgreeU : BCacheAgree (c.cacheQuery (.inl k) (u : CCell T S (.inl k)))
            (tc.cacheQuery k u) bc' := by
          refine ⟨fun k' => ?_, fun q => ?_⟩
          · by_cases heq : k' = k
            · subst heq
              rw [cacheQuery_apply_eq c (.inl k') (u : CCell T S (.inl k')),
                cacheQuery_apply_eq tc k' u]
              rfl
            · rw [cacheQuery_apply_ne c (.inl k) u (fun e => heq (Sum.inl.inj e)),
                cacheQuery_apply_ne tc k u heq]
              exact hAgree'.1 k'
          · rw [cacheQuery_apply_ne c (.inl k) u Sum.inr_ne_inl]
            exact hAgree'.2 q
        exact (ih u rec' (c.cacheQuery (.inl k) (u : CCell T S (.inl k)))
          (tc.cacheQuery k u) bc' hAgreeU).symm
    · -- Hash query `hq`
      have hL : (simulateQ (ofFn (CCell T S)).romImpl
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
      have hR : (simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S) ((advBImpl T S holds (.inr (.inr hq))).run ⟨tc, rec⟩)).run
            rec)).run bc =
          (fun p : S.Reply × (ofFn (BCell S)).QueryCache =>
            (((p.1, BState.mk tc { rec with log := rec.log ++ [(hq, p.1)] }),
              { rec with log := rec.log ++ [(hq, p.1)] }), p.2)) <$>
            ((ofFn (BCell S)).randomOracle (.inl hq)).run bc := by
        have hrun : (simulateQ (watchNames S) ((advBImpl T S holds (.inr (.inr hq))).run ⟨tc, rec⟩)).run rec =
            (liftM ((bspec S).query (.inr (.inl hq))) : OracleComp (bspec S) S.Reply) >>= fun r =>
              pure ((r, BState.mk tc { rec with log := rec.log ++ [(hq, r)] }),
                { rec with log := rec.log ++ [(hq, r)] }) := by
          change (simulateQ (watchNames S) ((fun r : S.Reply =>
            (r, BState.mk tc { rec with log := rec.log ++ [(hq, r)] })) <$>
            liftM ((bspec S).query (.inr (.inl hq))))).run rec = _
          erw [simulateQ_map, StateT.run_map, simulateQ_query]
          change (fun p : S.Reply × Record S =>
            ((p.1, BState.mk tc { rec with log := rec.log ++ [(hq, p.1)] }), p.2)) <$>
            (id <$> (watchNames S) (.inr (.inl hq))).run rec = _
          rw [id_map]
          change (fun p : S.Reply × Record S =>
            ((p.1, BState.mk tc { rec with log := rec.log ++ [(hq, p.1)] }), p.2)) <$>
            ((liftM ((bspec S).query (.inr (.inl hq))) : OracleComp (bspec S) S.Reply) >>= fun r =>
              pure (r, { rec with log := rec.log ++ [(hq, r)] })) = _
          simp [map_eq_bind_pure_comp, bind_assoc]
        rw [hrun]
        erw [simulateQ_bind, StateT.run_bind, romImpl_query_inr (.inl hq) bc]
        simp [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp]
      erw [hL, hR]
      erw [bind_map_left, bind_map_left]
      have hqEq : bc (.inl hq) = c (.inr hq) := (hAgree.2 hq).symm
      cases hcq : c (.inr hq) with
      | some r =>
        rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
          QueryImpl.withCaching_run_some _ hcq,
          QueryImpl.withCaching_run_some _ (hqEq.trans hcq)]
        erw [pure_bind, pure_bind]
        let r' : S.Reply := r
        exact ih r' { rec with log := rec.log ++ [(hq, r')] } c tc bc hAgree
      | none =>
        rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
          QueryImpl.withCaching_run_none _ hcq,
          QueryImpl.withCaching_run_none _ (hqEq.trans hcq)]
        erw [bind_map_left, bind_map_left]
        refine prEvent_bind_congr_of_support ($ᵗ S.Reply) _ _ fun r _ => ?_
        have hAgreeR : BCacheAgree (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq)))
            tc (bc.cacheQuery (.inl hq) (r : BCell S (.inl hq))) := by
          refine ⟨fun k => ?_, fun q' => ?_⟩
          · rw [cacheQuery_apply_ne c (.inr hq) r Sum.inl_ne_inr]
            exact hAgree.1 k
          · by_cases heq : q' = hq
            · subst heq
              rw [cacheQuery_apply_eq c (.inr q') (r : CCell T S (.inr q')),
                cacheQuery_apply_eq bc (.inl q') (r : BCell S (.inl q'))]
              rfl
            · rw [cacheQuery_apply_ne c (.inr hq) r (fun e => heq (Sum.inr.inj e)),
                cacheQuery_apply_ne bc (.inl hq) r (fun e => heq (Sum.inl.inj e))]
              exact hAgree.2 q'
        exact ih r { rec with log := rec.log ++ [(hq, r)] }
          (c.cacheQuery (.inr hq) (r : CCell T S (.inr hq)))
          tc (bc.cacheQuery (.inl hq) (r : BCell S (.inl hq))) hAgreeR

/-- Helper: running `hashed T S oa` on LHS vs `watchNames ∘ hashedB S oa` on RHS preserves
`BCacheAgree` and extends `rec` (only appending to `log`, never changing marks). -/
theorem prEvent_hashed_eq {α : Type} (oa : OracleComp (S.Query →ₒ S.Reply) α)
    (contL : α → (ofFn (CCell T S)).QueryCache → ProbComp Prop)
    (contR : α → Record S → (ofFn (BCell S)).QueryCache → ProbComp Prop)
    (rec₀ : Record S) (tc : (ofFn T.Cell).QueryCache)
    (hCont : ∀ a rec' c' bc', BCacheAgree c' tc bc' → rec₀.Extends rec' →
      prEvent (contL a c') = prEvent (contR a rec' bc')) :
    ∀ (rec : Record S) (c : (ofFn (CCell T S)).QueryCache)
      (bc : (ofFn (BCell S)).QueryCache),
      BCacheAgree c tc bc → rec₀.Extends rec →
      prEvent (((simulateQ (ofFn (CCell T S)).romImpl (hashed T S oa)).run c) >>=
        fun x => contL x.1 x.2) =
      prEvent (((simulateQ (ofFn (BCell S)).romImpl
        ((simulateQ (watchNames S) (hashedB S oa)).run rec)).run bc) >>=
        fun x => contR x.1.1 x.1.2 x.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rec c bc hAgree hext
    simp only [hashed, hashedB, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hCont a rec c bc hAgree hext
  | query_bind q next ih =>
    intro rec c bc hAgree hext
    simp only [hashed, hashedB, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    erw [romImpl_query_inr (.inr q) c]
    have hR : (simulateQ (ofFn (BCell S)).romImpl
        ((watchNames S (.inr (.inl q))).run rec)).run bc =
        (fun p : S.Reply × (ofFn (BCell S)).QueryCache =>
          ((p.1, { rec with log := rec.log ++ [(q, p.1)] }), p.2)) <$>
          ((ofFn (BCell S)).randomOracle (.inl q)).run bc := by
      have hrun : (watchNames S (.inr (.inl q))).run rec =
          (liftM ((bspec S).query (.inr (.inl q))) : OracleComp (bspec S) S.Reply) >>= fun r =>
            pure (r, { rec with log := rec.log ++ [(q, r)] }) := rfl
      rw [hrun]
      erw [simulateQ_bind, StateT.run_bind, romImpl_query_inr (.inl q) bc]
      simp [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp]
    erw [hR]
    erw [bind_map_left]
    have hqEq : bc (.inl q) = c (.inr q) := (hAgree.2 q).symm
    cases hcq : c (.inr q) with
    | some r =>
      rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
        QueryImpl.withCaching_run_some _ hcq,
        QueryImpl.withCaching_run_some _ (hqEq.trans hcq)]
      erw [pure_bind, pure_bind]
      let r' : S.Reply := r
      let q' : S.Query := q
      exact ih r' { rec with log := rec.log ++ [(q', r')] } c bc hAgree
        (Record.extends_trans hext (Record.extends_appendLog rec (q', r')))
    | none =>
      rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
        QueryImpl.withCaching_run_none _ hcq,
        QueryImpl.withCaching_run_none _ (hqEq.trans hcq)]
      erw [bind_map_left, bind_map_left]
      refine prEvent_bind_congr_of_support ($ᵗ S.Reply) _ _ fun r _ => ?_
      have hAgreeR : BCacheAgree (c.cacheQuery (.inr q) (r : CCell T S (.inr q)))
          tc (bc.cacheQuery (.inl q) (r : BCell S (.inl q))) := by
        refine ⟨fun k => ?_, fun q' => ?_⟩
        · rw [cacheQuery_apply_ne c (.inr q) r Sum.inl_ne_inr]
          exact hAgree.1 k
        · by_cases heq : q' = q
          · subst heq
            rw [cacheQuery_apply_eq c (.inr q') (r : CCell T S (.inr q')),
              cacheQuery_apply_eq bc (.inl q') (r : BCell S (.inl q'))]
            rfl
          · rw [cacheQuery_apply_ne c (.inr q) r (fun e => heq (Sum.inr.inj e)),
              cacheQuery_apply_ne bc (.inl q) r (fun e => heq (Sum.inl.inj e))]
            exact hAgree.2 q'
      exact ih r { rec with log := rec.log ++ [(q, r)] }
        (c.cacheQuery (.inr q) (r : CCell T S (.inr q)))
        (bc.cacheQuery (.inl q) (r : BCell S (.inl q))) hAgreeR
        (Record.extends_trans hext (Record.extends_appendLog rec (q, r)))

/-- Exact probability equality for `hashed T S (S.check opening)` on LHS vs `hashedB S (S.check opening)`
on RHS (used at the first disagreeing opening where `simReader` hands `[opening]` to `filterM`). -/
theorem prEvent_check_bool_eq (opening : S.Opening) (c : (ofFn (CCell T S)).QueryCache)
    (tc : (ofFn T.Cell).QueryCache) (bc : (ofFn (BCell S)).QueryCache)
    (hAgree : BCacheAgree c tc bc) (p : Bool → Prop) :
    Pr{let x ← (simulateQ (ofFn (CCell T S)).romImpl (hashed T S (S.check opening))).run c}[p x.1] =
    Pr{let x ← (simulateQ (ofFn (BCell S)).romImpl (hashedB S (S.check opening))).run bc}[p x.1] := by
  have hgen : ∀ (oa : OracleComp (S.Query →ₒ S.Reply) Bool)
      (c : (ofFn (CCell T S)).QueryCache) (bc : (ofFn (BCell S)).QueryCache),
      (∀ q, c (.inr q) = bc (.inl q)) →
      Pr{let x ← (simulateQ (ofFn (CCell T S)).romImpl (hashed T S oa)).run c}[p x.1] =
      Pr{let x ← (simulateQ (ofFn (BCell S)).romImpl (hashedB S oa)).run bc}[p x.1] := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b => intro c bc _; simp [hashed, hashedB]
    | query_bind q next ih =>
      intro c bc hEq
      simp only [hashed, hashedB, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      erw [romImpl_query_inr (.inr q) c, romImpl_query_inr (.inl q) bc]
      cases hcq : c (.inr q) with
      | some r =>
        have hbcq : bc (.inl q) = some r := (hEq q).symm.trans hcq
        rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
          QueryImpl.withCaching_run_some _ hcq,
          QueryImpl.withCaching_run_some _ hbcq]
        erw [pure_bind, pure_bind]
        exact ih r c bc hEq
      | none =>
        have hbcq : bc (.inl q) = none := (hEq q).symm.trans hcq
        rw [OracleSpec.randomOracle, OracleSpec.randomOracle,
          QueryImpl.withCaching_run_none _ hcq,
          QueryImpl.withCaching_run_none _ hbcq]
        erw [bind_map_left, bind_map_left]
        rw [map_bind, map_bind]
        refine prEvent_bind_congr_of_support ($ᵗ S.Reply) _ _ fun r _ => ?_
        refine ih r (c.cacheQuery (.inr q) (r : CCell T S (.inr q)))
          (bc.cacheQuery (.inl q) (r : BCell S (.inl q))) fun q' => ?_
        by_cases heq : q' = q
        · subst heq
          simp [QueryCache.cacheQuery, Function.update]
        · rw [cacheQuery_apply_ne c (.inr q) r (fun e => heq (Sum.inr.inj e)),
            cacheQuery_apply_ne bc (.inl q) r (fun e => heq (Sum.inl.inj e))]
          exact hEq q'
  exact hgen (S.check opening) c bc hAgree.2

omit [Fintype Code] [Nonempty Code] in
private theorem prEvent_pure_false_eq
    (x : Option (Out ⊕ Stop)) (c : (ofFn (CCell T S)).QueryCache)
    (bc : (ofFn (BCell S)).QueryCache) :
    Pr{let r ← (pure ((x, false), c) :
        ProbComp ((Option (Out ⊕ Stop) × Bool) × (ofFn (CCell T S)).QueryCache))}[r.1.2 = true] =
    Pr{let r ← (pure (false, bc) :
        ProbComp (Bool × (ofFn (BCell S)).QueryCache))}[r.1 = true] := by
  have h1 : Pr{let r ← (pure ((x, false), c) :
      ProbComp ((Option (Out ⊕ Stop) × Bool) × (ofFn (CCell T S)).QueryCache))}[r.1.2 = true] = 0 := by
    rw [prEvent_eq_zero_iff]; simp
  have h2 : Pr{let r ← (pure (false, bc) :
      ProbComp (Bool × (ofFn (BCell S)).QueryCache))}[r.1 = true] = 0 := by
    rw [prEvent_eq_zero_iff]; simp
  rw [h1, h2]

/-- Core reader equality for the second term: `Pr[runChecked ... disagreed = true]` equals
`Pr[extractionGame-tail on simReader = true]`. -/
theorem prEvent_runChecked_bad_eq_extract (rec₀ : Record S) (ins : Ins) (p : Program M Out) :
    ∀ (s : Feed M Code) (sentRem : ℕ) (known : List (S.Cfg × S.Digest))
      (rec : Record S) (c : (ofFn (CCell T S)).QueryCache)
      (tc : (ofFn T.Cell).QueryCache) (bc : (ofFn (BCell S)).QueryCache),
      CountedAtMost (isToken I) sentRem p →
      ChecksKnown I known p →
      (∀ tok ∈ known, rec₀.marks.any (fun m => decide (m.1 = tok)) = true) →
      (∀ tok ∈ firstTokenMsgs I sentRem s.messages,
        rec₀.marks.any (fun m => decide (m.1 = tok)) = true) →
      rec₀.Extends rec →
      BCacheAgree c tc bc →
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (runChecked T S draws rec₀.extraction ins p s false)).run c}[r.1.2 = true] =
      Pr{let r ← (simulateQ (ofFn (BCell S)).romImpl
            (((simulateQ (watchNames S) (simReader T S draws rec₀.extraction ins p s tc)).run rec) >>=
              fun given => do
                let accepted ← given.1.filterM fun opening => hashedB S (S.check opening)
                pure (accepted.any fun opening =>
                  given.2.marks.any (fun m => decide (m.1 = S.names opening)) &&
                    !S.agrees opening (given.2.extraction (S.names opening))))).run bc}[r.1 = true] := by
  induction p with
  | done a =>
    intro s sentRem known rec c tc bc _ _ _ _ _ _
    simp only [runChecked, simReader, simulateQ_pure, StateT.run_pure, pure_bind,
      filterM_nil_eq, List.any_nil]
    exact prEvent_pure_false_eq (some (Sum.inl a)) c bc
  | halt why =>
    intro s sentRem known rec c tc bc _ _ _ _ _ _
    simp only [runChecked, simReader, simulateQ_pure, StateT.run_pure, pure_bind,
      filterM_nil_eq, List.any_nil]
    exact prEvent_pure_false_eq (some (Sum.inr why)) c bc
  | call op k ih =>
    intro s sentRem known rec c tc bc hTok hKnown hKMark hMMark hExt hAgree
    obtain ⟨hTokPos, hTokNext⟩ := countedAtMost_call_inv hTok
    cases hKnown with
    | call _ _ _ hHere hRest =>
    rcases op with ⟨kind, getters, at_, τ, value⟩ | ⟨kind, giver, at_, τ⟩ |
      ⟨kind, hearers, at_, operands, payload, τ⟩ | ⟨kind, owner, at_, τ⟩ | ⟨at_⟩ | ⟨at_⟩
    · -- `.give`
      simp only [runChecked, step, pure_bind, simReader]
      exact ih () s sentRem known rec c tc bc
        (by simpa [isToken] using hTokNext ()) (by simpa [gotToken] using hRest ())
        hKMark hMMark hExt hAgree
    · -- `.get`
      cases s with | mk msgs view priv =>
      dsimp only at hMMark ⊢
      cases msgs with
      | nil =>
        simp only [runChecked, step_get_nil, pure_bind, simReader, simulateQ_pure, StateT.run_pure,
          filterM_nil_eq, List.any_nil]
        exact prEvent_pure_false_eq none c bc
      | cons hd rest =>
        obtain ⟨τ', x⟩ := hd
        by_cases hsame : τ' = τ
        · subst hsame
          by_cases hval : M.Valid τ' x
          · simp only [runChecked, step_get_cons_eq _ _ _ _ _ _ _ _ _ _ hval, pure_bind,
              simReader, dite_true, ite_eq_left hval]
            cases hcfg : I.config τ' with
            | none =>
              have hMMark' : ∀ tok ∈ firstTokenMsgs I sentRem rest,
                  rec₀.marks.any (fun m => decide (m.1 = tok)) = true := by
                intro tok htok
                exact hMMark tok (by rw [firstTokenMsgs_cons_none I sentRem τ' x rest hcfg]; exact htok)
              exact ih x ⟨rest, view ++ [.message at_.site τ' x], priv⟩ sentRem known rec c tc bc
                (by simpa [isToken, hcfg] using hTokNext x)
                (by simpa [gotToken, hcfg] using hRest x)
                hKMark hMMark' hExt hAgree
            | some cfg =>
              have htok_t : isToken I (.get kind giver at_ τ') = true := by simp [isToken, hcfg]
              have hpos : 1 ≤ sentRem := hTokPos htok_t
              have hft := firstTokenMsgs_cons_some I hpos τ' x rest cfg hcfg
              have hHeadMark : rec₀.marks.any (fun m => decide (m.1 = (cfg, I.digest τ' x))) = true :=
                hMMark _ (by rw [hft]; exact List.mem_cons_self ..)
              have hKMark' : ∀ tok ∈ known ++ [(cfg, I.digest τ' x)],
                  rec₀.marks.any (fun m => decide (m.1 = tok)) = true := by
                intro tok htok
                rcases List.mem_append.mp htok with h1 | h2
                · exact hKMark tok h1
                · simp at h2; subst h2; exact hHeadMark
              have hMMark' : ∀ tok ∈ firstTokenMsgs I (sentRem - 1) rest,
                  rec₀.marks.any (fun m => decide (m.1 = tok)) = true := by
                intro tok htok
                exact hMMark tok (by rw [hft]; exact List.mem_cons_of_mem _ htok)
              exact ih x ⟨rest, view ++ [.message at_.site τ' x], priv⟩
                (sentRem - 1) (known ++ [(cfg, I.digest τ' x)]) rec c tc bc
                (by simpa [htok_t] using hTokNext x)
                (by simpa [gotToken, hcfg] using hRest x)
                hKMark' hMMark' hExt hAgree
          · simp only [runChecked, step_get_cons_invalid _ _ _ _ _ _ _ _ _ _ hval, pure_bind,
              simReader, dite_true, ite_eq_right hval, simulateQ_pure, StateT.run_pure,
              filterM_nil_eq, List.any_nil]
            exact prEvent_pure_false_eq none c bc
        · simp only [runChecked, step_get_cons_ne _ _ _ _ _ _ _ _ _ _ _ hsame, pure_bind,
            simReader, dite_eq_right hsame, simulateQ_pure, StateT.run_pure,
            filterM_nil_eq, List.any_nil]
          exact prEvent_pure_false_eq none c bc
    · -- `.own` (request or coin)
      cases kind with
      | request service =>
        cases hopen : S.opened service operands payload with
        | none =>
          simp only [runChecked, simReader, hopen, simulateQ_pure, StateT.run_pure, pure_bind,
            filterM_nil_eq, List.any_nil]
          exact prEvent_pure_false_eq none c bc
        | some opening =>
          cases hack : S.ack τ with
          | none =>
            simp only [runChecked, simReader, hopen, hack, simulateQ_pure, StateT.run_pure,
              pure_bind, filterM_nil_eq, List.any_nil]
            exact prEvent_pure_false_eq none c bc
          | some unit =>
            cases hag : S.agrees opening (rec₀.extraction (S.names opening)) with
            | true =>
              simp only [runChecked, simReader, hopen, hack, hag, Bool.not_true, Bool.or_false,
                ↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
              rw [map_bind, map_bind]
              have hEqH := prEvent_hashed_eq (S.check opening)
                (fun ok c' =>
                  (fun r => r.1.2 = true) <$>
                    (simulateQ (ofFn (CCell T S)).romImpl
                      (if ok = true then runChecked T S draws rec₀.extraction ins (k unit) s false
                        else pure (none, false))).run c')
                (fun ok rec' bc' =>
                  (fun r => r.1 = true) <$>
                    (simulateQ (ofFn (BCell S)).romImpl
                      (((simulateQ (watchNames S)
                        (if ok = true then simReader T S draws rec₀.extraction ins (k unit) s tc
                          else pure [])).run rec') >>= fun given => do
                        let accepted ← given.1.filterM fun o => hashedB S (S.check o)
                        pure (accepted.any fun o =>
                          given.2.marks.any (fun m => decide (m.1 = S.names o)) &&
                            !S.agrees o (given.2.extraction (S.names o))))).run bc')
                rec₀ tc (fun ok rec' c' bc' hAg' hEx' => by
                  cases ok with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure,
                      pure_bind, filterM_nil_eq, List.any_nil]
                    exact prEvent_pure_false_eq none c' bc'
                  | true =>
                    simp only [↓reduceIte]
                    exact ih unit s sentRem known rec' c' tc bc'
                      (by simpa [isToken] using hTokNext unit)
                      (by simpa [gotToken] using hRest unit)
                      hKMark hMMark hEx' hAg') rec c bc hAgree hExt
              simpa only [simulateQ_bind, StateT.run_bind, bind_assoc] using hEqH
            | false =>
              have hMarked0 : rec₀.marks.any (fun m => decide (m.1 = S.names opening)) = true :=
                hKMark _ (hHere opening (by simpa [checkOf] using hopen))
              have hMarkedR : rec.marks.any (fun m => decide (m.1 = S.names opening)) = true := by
                have hfind := hExt (S.names opening) hMarked0
                cases hf : rec₀.marks.find? (fun m => decide (m.1 = S.names opening)) with
                | none =>
                  rw [List.any_eq_true] at hMarked0
                  obtain ⟨m, hm, hp⟩ := hMarked0
                  exact absurd (List.find?_eq_none.mp hf m hm) (by simp [hp])
                | some m =>
                  rw [hf] at hfind
                  rw [List.any_eq_true]
                  exact ⟨m, List.mem_of_find?_eq_some hfind,
                    List.find?_some (p := fun x : (S.Cfg × S.Digest) × List (S.Query × S.Reply) =>
                      decide (x.1 = S.names opening)) hfind⟩
              have hExtEq : rec.extraction (S.names opening) = rec₀.extraction (S.names opening) :=
                Record.extraction_eq_of_extends hExt hMarked0
              simp only [runChecked, simReader, hopen, hack, hag, Bool.not_false, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure,
                StateT.run_pure, pure_bind, filterM_singleton_eq, bind_assoc]
              have hLHS : Pr{let r ← ((simulateQ (ofFn (CCell T S)).romImpl
                    (hashed T S (S.check opening))).run c >>= fun x =>
                    (simulateQ (ofFn (CCell T S)).romImpl
                      (if x.1 = true then runChecked T S draws rec₀.extraction ins (k unit) s true
                        else pure (none, false))).run x.2)}[r.1.2 = true] =
                  Pr{let x ← (simulateQ (ofFn (CCell T S)).romImpl
                    (hashed T S (S.check opening))).run c}[x.1 = true] := by
                rw [map_bind]
                refine (prEvent_bind_congr_of_support _ _ (fun x => pure (x.1 = true)) fun x _ => ?_).trans ?_
                · rcases x with ⟨ok, c'⟩
                  cases ok with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure]
                    have h1 : Pr{let r ← (pure ((none, false), c') :
                        ProbComp ((Option (Out ⊕ Stop) × Bool) × (ofFn (CCell T S)).QueryCache))}[
                        r.1.2 = true] = 0 := by
                      rw [prEvent_eq_zero_iff]; simp
                    have h2 : prEvent (pure False : ProbComp Prop) = 0 := by simp
                    rw [h1, h2]
                  | true =>
                    simp only [↓reduceIte]
                    have h1 : Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
                        (runChecked T S draws rec₀.extraction ins (k unit) s true)).run c'}[r.1.2 = true] = 1 := by
                      rw [prEvent_eq_one_iff]
                      exact runChecked_bad_true rec₀.extraction ins (k unit) s c'
                    have h2 : prEvent (pure True : ProbComp Prop) = 1 := by simp
                    rw [h1, h2]
                · simp [map_eq_bind_pure_comp]
              have hRHS : Pr{let r ← ((simulateQ (ofFn (BCell S)).romImpl
                    (hashedB S (S.check opening))).run bc >>= fun x =>
                    pure ((if x.1 = true then [opening] else []).any (fun o =>
                      rec.marks.any (fun m => decide (m.1 = S.names o)) &&
                        !S.agrees o (rec.extraction (S.names o))), x.2))}[r.1 = true] =
                  Pr{let x ← (simulateQ (ofFn (BCell S)).romImpl
                    (hashedB S (S.check opening))).run bc}[x.1 = true] := by
                simp only [bind_pure_comp, Functor.map_map]
                refine prEvent_congr _ _ _ fun ⟨ok, bc'⟩ => ?_
                cases ok <;> simp [hMarkedR, hExtEq, hag]
              rw [hLHS, hRHS]
              exact prEvent_check_bool_eq opening c tc bc hAgree (· = true)
      | coin law =>
        cases hearers with
        | nil =>
          simp only [runChecked, simReader, step, committedArms]
          cases hdraw : draws law operands payload τ with
          | none =>
            simp only [map_pure, Option.map_none, pure_bind, simulateQ_pure, StateT.run_pure,
              filterM_nil_eq, List.any_nil]
          | some draw =>
            simp only [Functor.map_map, Option.map_some, bind_map_left, simulateQ_bind,
              StateT.run_bind, bind_assoc]
            rw [romImpl_liftComp]
            have hLiftR : (simulateQ (ofFn (BCell S)).romImpl
                ((simulateQ (watchNames S) (liftComp draw (bspec S))).run rec)).run bc =
                (fun v => ((v, rec), bc)) <$> draw := by
              have hgen : ∀ {α : Type} (oa : ProbComp α),
                  (simulateQ (ofFn (BCell S)).romImpl
                    ((simulateQ (watchNames S) (liftComp oa (bspec S))).run rec)).run bc =
                    (fun u => ((u, rec), bc)) <$> oa := by
                intro α oa
                induction oa using OracleComp.inductionOn with
                | pure a => simp
                | query_bind u next ihu =>
                  simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
                  erw [romImpl_run_state_inl (R := BCell S) u rec bc]
                  rw [bind_map_left, map_bind]
                  exact bind_congr fun v => ihu v
              exact hgen draw
            rw [hLiftR, bind_map_left, bind_map_left, map_bind, map_bind]
            refine prEvent_bind_congr_of_support draw _ _ fun v _ => ?_
            have hih := ih v { s with privates := s.privates + 1 } sentRem known rec c tc bc
              (by simpa [isToken] using hTokNext v)
              (by simpa [gotToken] using hRest v)
              hKMark hMMark hExt hAgree
            simpa only [simulateQ_bind, StateT.run_bind, bind_assoc] using hih
        | cons h₀ hs =>
          simp only [runChecked, simReader, step, committedArms, codesAt]
          by_cases hreach : dec.reach at_.site = 0
          · simp only [hreach, ↓reduceIte, pure_bind]
            cases hrun : (dec.reader at_ law τ).runOn [] with
            | none =>
              simp only [simulateQ_pure, StateT.run_pure, pure_bind, filterM_nil_eq, List.any_nil]
              exact prEvent_pure_false_eq none c bc
            | some v =>
              simp only [pure_bind]
              exact ih v { s with view := s.view ++ [.coin at_.site τ v ((dec.reader at_ law τ).reads [])] }
                sentRem known rec c tc bc
                (by simpa [isToken] using hTokNext v)
                (by simpa [gotToken] using hRest v)
                hKMark hMMark hExt hAgree
          · simp only [hreach, ↓reduceIte, bind_map_left, bind_assoc, simulateQ_bind,
              StateT.run_bind]
            set key := T.key ins s.view at_.site
            erw [romImpl_query_inr (.inl key) c]
            have htk : tc key = c (.inl key) := (hAgree.1 key).symm
            have hStepCell : ∀ (cell : T.Cell key) (c' : (ofFn (CCell T S)).QueryCache)
                (tc' : (ofFn T.Cell).QueryCache),
                BCacheAgree c' tc' bc →
                Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
                    (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
                      | some v => runChecked T S draws rec₀.extraction ins (k v)
                          { s with view := s.view ++
                            [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))] } false
                      | none => pure (none, false))).run c'}[r.1.2 = true] =
                Pr{let r ← (simulateQ (ofFn (BCell S)).romImpl
                    (((simulateQ (watchNames S)
                      (match (dec.reader at_ law τ).runOn (List.ofFn cell) with
                        | some v => simReader T S draws rec₀.extraction ins (k v)
                            { s with view := s.view ++
                              [.coin at_.site τ v ((dec.reader at_ law τ).reads (List.ofFn cell))] } tc'
                        | none => pure [])).run rec) >>= fun given => do
                      let accepted ← given.1.filterM fun opening => hashedB S (S.check opening)
                      pure (accepted.any fun opening =>
                        given.2.marks.any (fun m => decide (m.1 = S.names opening)) &&
                          !S.agrees opening (given.2.extraction (S.names opening))))).run bc}[r.1 = true] := by
              intro cell c' tc' hAg'
              cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | none =>
                simp only [simulateQ_pure, StateT.run_pure, pure_bind, filterM_nil_eq, List.any_nil]
                exact prEvent_pure_false_eq none c' bc
              | some v =>
                exact ih v _ sentRem known rec c' tc' bc
                  (by simpa [isToken] using hTokNext v)
                  (by simpa [gotToken] using hRest v)
                  hKMark hMMark hExt hAg'
            cases hck : c (.inl key) with
            | some cell =>
              rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hck]
              erw [pure_bind]
              simp only [htk, hck]
              have hEq := hStepCell cell c tc hAgree
              cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | none =>
                rw [hrun] at hEq
                simp only [simulateQ_pure, StateT.run_pure, pure_bind] at hEq ⊢
                exact hEq
              | some v =>
                rw [hrun] at hEq
                simp only [simulateQ_bind, StateT.run_bind, 
                  simulateQ_pure, StateT.run_pure, pure_bind] at hEq ⊢
                exact hEq
            | none =>
              have hstepL : ((ofFn (CCell T S)).randomOracle (.inl key)).run c =
                  (fun cell : T.Cell key => (cell, c.cacheQuery (.inl key) cell)) <$> ($ᵗ (T.Cell key)) := by
                rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hck]; rfl
              rw [hstepL]
              simp only [htk, hck, simulateQ_bind, StateT.run_bind, bind_assoc]
              have hLiftR : (simulateQ (ofFn (BCell S)).romImpl
                  ((simulateQ (watchNames S) (liftComp ($ᵗ (T.Cell key)) (bspec S))).run rec)).run bc =
                  (fun cell => ((cell, rec), bc)) <$> ($ᵗ (T.Cell key)) := by
                have hgen : ∀ {α : Type} (oa : ProbComp α),
                    (simulateQ (ofFn (BCell S)).romImpl
                      ((simulateQ (watchNames S) (liftComp oa (bspec S))).run rec)).run bc =
                      (fun u => ((u, rec), bc)) <$> oa := by
                  intro α oa
                  induction oa using OracleComp.inductionOn with
                  | pure a => simp
                  | query_bind u next ihu =>
                    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
                    erw [romImpl_run_state_inl (R := BCell S) u rec bc]
                    rw [bind_map_left, map_bind]
                    exact bind_congr fun v => ihu v
                exact hgen ($ᵗ (T.Cell key))
              rw [hLiftR]
              have hbm : ∀ {α β γ : Type} (mx : ProbComp α) (f : α → β) (g : β → ProbComp γ),
                  ((f <$> mx) >>= g) = mx >>= fun a => g (f a) := fun mx f g => by rw [bind_map_left]
              erw [hbm ($ᵗ (T.Cell key)), hbm ($ᵗ (T.Cell key))]
              rw [map_bind, map_bind]
              refine prEvent_bind_congr_of_support ($ᵗ (T.Cell key)) _ _ fun cell _ => ?_
              dsimp only
              have hAgC : BCacheAgree (c.cacheQuery (.inl key) (cell : CCell T S (.inl key)))
                  (tc.cacheQuery key cell) bc := by
                refine ⟨fun k' => ?_, fun q => ?_⟩
                · by_cases heq : k' = key
                  · subst heq
                    simp [QueryCache.cacheQuery, Function.update]
                  · rw [cacheQuery_apply_ne c (.inl key) cell
                        (fun e => heq (Sum.inl.inj e)),
                      cacheQuery_apply_ne tc key cell heq]
                    exact hAgree.1 k'
                · rw [cacheQuery_apply_ne c (.inl key) cell Sum.inr_ne_inl]
                  exact hAgree.2 q
              have hEq := hStepCell cell (c.cacheQuery (.inl key) (cell : CCell T S (.inl key)))
                (tc.cacheQuery key cell) hAgC
              cases hrun : (dec.reader at_ law τ).runOn (List.ofFn cell) with
              | none =>
                rw [hrun] at hEq
                simp only [simulateQ_pure, StateT.run_pure, pure_bind] at hEq ⊢
                exact hEq
              | some v =>
                rw [hrun] at hEq
                simp only [simulateQ_bind, StateT.run_bind, 
                  simulateQ_pure, StateT.run_pure, pure_bind] at hEq ⊢
                exact hEq
    · -- `.hear`
      simp only [runChecked, step, pure_bind, simReader, simulateQ_pure, StateT.run_pure,
        filterM_nil_eq, List.any_nil]
      exact prEvent_pure_false_eq none c bc
    · -- `.begin`
      simp only [runChecked, step, pure_bind, simReader]
      exact ih 0 s sentRem known rec c tc bc
        (by simpa [isToken] using hTokNext 0) (by simpa [gotToken] using hRest 0)
        hKMark hMMark hExt hAgree
    · -- `.settle`
      simp only [runChecked, step, pure_bind, simReader]
      exact ih () s sentRem known rec c tc bc
        (by simpa [isToken] using hTokNext ()) (by simpa [gotToken] using hRest ())
        hKMark hMMark hExt hAgree

/-! ### 5. The second term's bound -/

theorem term2_le_extract
    {holds : T.Key → List (S.Cfg × S.Digest)}
    {reader : Ins → Program M Out}
    {εS : ℕ → ℕ → ℝ≥0∞} {inputs sent own : ℕ}
    (hInputs : ∀ ins, (I.inputs ins).length ≤ inputs)
    (hSent : ∀ ins, CountedAtMost (isToken I) sent (reader ins))
    (hKnown : ∀ ins, ChecksKnown I (I.inputs ins) (reader ins))
    (hHoldsLen : ∀ key, (holds key).length ≤ inputs + sent)
    (hOwn : ∀ ins messages,
      IsQueryBoundP (committedRun T S draws reader ins messages) (isHashQuery ·) own)
    (hExtracts : S.Extracts εS)
    (Q Qh : ℕ) (adversary : OracleComp (cspec T S) (Claim M Ins))
    (hQ : IsQueryBoundP adversary (isTableQuery ·) Q)
    (hQh : IsQueryBoundP adversary (isHashQuery ·) Qh) :
    Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
          (committedGameChecked T S draws holds reader adversary)).run ∅}[r.1.2 = true] ≤
      εS ((Q + 1) * (inputs + sent)) (Qh + own) := by
  have hBound := hExtracts ((Q + 1) * (inputs + sent)) (Qh + own)
    (extractComp T S I draws holds reader sent adversary)
    (isQueryBoundP_extractComp_naming hInputs hHoldsLen Q adversary hQ)
    (isQueryBoundP_extractionGame_extractComp hOwn Qh adversary hQh)
  rw [prEvent_randomOracleLoggedRun_fst (p := (· = true))] at hBound
  refine le_trans ?_ hBound
  apply le_of_eq
  unfold committedGameChecked extractionGame extractComp
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure]
  rw [map_bind, map_bind]
  refine prEvent_advB_eq adversary
    (fun cl rec c =>
      (fun r => r.1.2 = true) <$>
        ((simulateQ (ofFn (CCell T S)).romImpl
          (runChecked T S draws rec.extraction cl.1 (reader cl.1) ⟨cl.2, [], 0⟩ false)).run c >>=
          fun p => pure (((cl.1, rec.extraction, p.1.1), p.1.2), p.2)))
    (fun cl bst rec bc =>
      (fun r => r.1 = true) <$>
        (((simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S)
            (nameList S (I.inputs cl.1 ++ firstTokenMsgs I sent cl.2))).run rec)).run bc) >>= fun p =>
          ((simulateQ (ofFn (BCell S)).romImpl
            ((simulateQ (watchNames S)
              (simReader T S draws
                (bst.record.mark (I.inputs cl.1 ++ firstTokenMsgs I sent cl.2)).extraction
                cl.1 (reader cl.1) ⟨cl.2, [], 0⟩ bst.tCache)).run p.1.2)).run p.2) >>= fun q =>
            ((simulateQ (ofFn (BCell S)).romImpl
              (q.1.1.filterM fun opening => hashedB S (S.check opening))).run q.2) >>= fun w =>
              pure (w.1.any fun opening =>
                (q.1.2.marks.any fun m => decide (m.1 = S.names opening)) &&
                  !S.agrees opening (q.1.2.extraction (S.names opening)), w.2)))
    (fun ⟨ins, messages⟩ rec c tc bc hAgree => ?_)
    ⟨[], []⟩ ∅ ∅ ∅ bCacheAgree_empty
  set endToks := I.inputs ins ++ firstTokenMsgs I sent messages
  set recEnd := rec.mark endToks
  -- On RHS, `nameList S endToks` updates `rec ↦ recEnd` while preserving `BCacheAgree`
  symm
  rw [map_bind]
  refine prEvent_nameList_bind endToks rec c tc bc hAgree
    (fun r' bc' =>
      (fun r => r.1 = true) <$>
        (((simulateQ (ofFn (BCell S)).romImpl
          ((simulateQ (watchNames S)
            (simReader T S draws recEnd.extraction ins (reader ins) ⟨messages, [], 0⟩ tc)).run
            r')).run bc') >>= fun q =>
          ((simulateQ (ofFn (BCell S)).romImpl
            (q.1.1.filterM fun opening => hashedB S (S.check opening))).run q.2) >>= fun w =>
            pure (w.1.any fun opening =>
              (q.1.2.marks.any fun m => decide (m.1 = S.names opening)) &&
                !S.agrees opening (q.1.2.extraction (S.names opening)), w.2)))
    _ fun bc' hAgree' => ?_
  -- Notice `rec.extraction` and `recEnd.extraction` are IDENTICAL everywhere!
  -- Because `rec.mark endToks` ONLY marks previously unmarked tokens with `rec.log`, which is
  -- already the fallback `getD rec.log` in `Record.extraction`!
  have hExtEq : recEnd.extraction = rec.extraction := by
    funext tok
    by_cases hmark : rec.marks.any (fun m => decide (m.1 = tok)) = true
    · exact Record.extraction_eq_of_extends (Record.extends_mark rec endToks) hmark
    · have hfind0 : (rec.marks.find? fun m => decide (m.1 = tok)) = none := by
        rw [List.find?_eq_none]
        intro m hmem heq
        exact hmark (List.any_eq_true.mpr ⟨m, hmem, heq⟩)
      have hfind_end : ∀ toks' : List (S.Cfg × S.Digest), ∀ r' : Record S,
          r'.log = rec.log →
          (∀ m ∈ r'.marks, m.1 = tok → m.2 = rec.log) →
          ∀ m ∈ (r'.mark toks').marks, m.1 = tok → m.2 = rec.log := by
        intro toks'
        induction toks' with
        | nil => intro r' _ h m hm heq; exact h m hm heq
        | cons t rest iht =>
          intro r' hlog h m hm heq
          rw [Record.mark_cons] at hm
          split at hm
          · exact iht r' hlog h m hm heq
          · refine iht { r' with marks := (t, r'.log) :: r'.marks } hlog ?_ m hm heq
            intro m' hm' heq'
            rcases List.mem_cons.mp hm' with rfl | htl
            · exact hlog
            · exact h m' htl heq'
      have hall := hfind_end endToks rec rfl (fun m hmem heq =>
        absurd (List.any_eq_true.mpr ⟨m, hmem, by simp [heq]⟩) hmark)
      cases hf : recEnd.marks.find? (fun m => decide (m.1 = tok)) with
      | none =>
        have hlogEnd : recEnd.log = rec.log := by
          have hl : ∀ toks' : List (S.Cfg × S.Digest), ∀ r' : Record S, (r'.mark toks').log = r'.log := by
            intro toks'; induction toks' with
            | nil => intro _; rfl
            | cons t rest ih =>
              intro r'; rw [Record.mark_cons]; split <;> exact ih _
          exact hl endToks rec
        simp [Record.extraction, hf, hfind0, hlogEnd]
      | some m =>
        have hm1 : m.1 = tok := by
          have := List.find?_some (p := fun x : (S.Cfg × S.Digest) × List (S.Query × S.Reply) =>
            decide (x.1 = tok)) hf
          simpa using this
        have hm2 : m.2 = rec.log := hall m (List.mem_of_find?_eq_some hf) hm1
        simp [Record.extraction, hf, hfind0, hm2]
  have hRHS := prEvent_runChecked_bad_eq_extract (draws := draws) (I := I) recEnd ins (reader ins)
    ⟨messages, [], 0⟩ sent (I.inputs ins) recEnd c tc bc'
    (hSent ins) (hKnown ins)
    (fun tok htok => Record.marked_after_mark rec endToks (List.mem_append_left _ htok))
    (fun tok htok => Record.marked_after_mark rec endToks (List.mem_append_right _ htok))
    (Record.extends_refl recEnd) hAgree'
  have hLMap : Pr{let r ← ((simulateQ (ofFn (CCell T S)).romImpl
        (runChecked T S draws rec.extraction ins (reader ins) ⟨messages, [], 0⟩ false)).run c >>=
        fun x => pure (((ins, rec.extraction, x.1.1), x.1.2), x.2))}[r.1.2 = true] =
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
        (runChecked T S draws recEnd.extraction ins (reader ins) ⟨messages, [], 0⟩ false)).run c}[
        r.1.2 = true] := by
    rw [hExtEq]
    simp only [bind_pure_comp, Functor.map_map]
  rw [hLMap]
  simpa only [simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure] using
    hRHS.symm

end ExtractReduction

end ZkcFormal.Committed
