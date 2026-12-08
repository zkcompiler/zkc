module

public import ZkcFormal.Tree.Phases

@[expose] public section

/-!
The extraction bound of the tree module, from the library's bound for sequential commitments.

Our game over the hash alone, for a computation with the hash and the naming of tokens, is the
library's program at the computation's adversary with the result read off (`hashGame_eq`). The
proof follows the computation: a record of our game and the library's state of checkpoints keep
step (`Tracks`), each token marked having its first checkpoint at the mark's log. What is read
off (`won`) holds only where the library's event does (`anyDisagreement_of_won`), so the
library's bound is the module's (`treeCommitment_extracts`).
-/

namespace ZkcFormal.Tree
open Zkc.Core OracleComp OracleSpec BinaryTree InductiveMerkleTree MerkleTreeMultiExtractability
open ZkcFormal.Committed
open scoped ENNReal

section Bounds
variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {A B C : Type}

/-- A bound on a computation and what follows holds with what follows replaced by what asks no
more. -/
theorem isTotalQueryBound_bind_mono_right {oa : OracleComp spec A} {f : A → OracleComp spec B}
    {g : A → OracleComp spec C} {n : ℕ} (bound : IsTotalQueryBound (oa >>= f) n)
    (less : ∀ a m, IsTotalQueryBound (f a) m → IsTotalQueryBound (g a) m) :
    IsTotalQueryBound (oa >>= g) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    rw [pure_bind] at bound ⊢
    exact less a n bound
  | query_bind t mx ih =>
    rw [bind_assoc, isTotalQueryBound_query_bind_iff] at bound ⊢
    exact ⟨bound.1, fun u => ih u (bound.2 u)⟩

end Bounds

section First
variable {Cfg Query Address Y : Type} {config : Configuration Cfg Address}

/-- No checkpoint is recorded but for a token named. -/
def Fresh (named : List (Cfg × Y)) (ext : ExtractorState Cfg Query Address Y config) : Prop :=
  ∀ cp ∈ ext.checkpoints, (cp.1, cp.2.root) ∈ named

theorem Fresh.name {named : List (Cfg × Y)} {ext : ExtractorState Cfg Query Address Y config}
    (fresh : Fresh named ext) (token : Cfg × Y) (log : MerkleTreeExtractor.QueryLog Query Y) :
    Fresh (token :: named) (ext.record token.1 log token.2) := by
  intro cp mem
  rcases List.mem_append.mp mem with old | here
  · exact List.mem_cons_of_mem _ (fresh cp old)
  · rw [List.mem_singleton] at here
    subst here
    exact List.mem_cons_self

variable [DecidableEq Cfg] [DecidableEq Y]

/-- A token's first checkpoint stays the first when one more is recorded. -/
theorem firstAt_record_of_some {ext : ExtractorState Cfg Query Address Y config} {tag : Cfg}
    {root : Y} {cp : AnyCheckpoint Cfg Query Address Y config}
    (found : firstAt ext tag root = some cp) (tag' : Cfg)
    (log : MerkleTreeExtractor.QueryLog Query Y) (root' : Y) :
    firstAt (ext.record tag' log root') tag root = some cp := by
  unfold firstAt at found ⊢
  change (ext.checkpoints ++ [_]).find? _ = _
  rw [List.find?_append, found]
  rfl

/-- The checkpoint recorded for a token not named is its first. -/
theorem firstAt_record_of_fresh {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config} (fresh : Fresh named ext) {tag : Cfg}
    {root : Y} (new : (tag, root) ∉ named) (log : MerkleTreeExtractor.QueryLog Query Y) :
    firstAt (ext.record tag log root) tag root =
      some ⟨tag, { root, cumulativeLog := ext.cumulativeLog ++ log }⟩ := by
  have none : ext.checkpoints.find? (fun cp => decide (cp.1 = tag ∧ cp.2.root = root)) = none := by
    rw [List.find?_eq_none]
    intro cp mem
    simp only [decide_eq_true_eq]
    rintro ⟨rfl, rfl⟩
    exact new (fresh cp mem)
  unfold firstAt
  change (ext.checkpoints ++ [_]).find? _ = _
  rw [List.find?_append, none]
  simp

end First

section Won
variable {V : Vocabulary} {M : Model V} {Cfg Query Address Y : Type}
  [DecidableEq Cfg] [DecidableEq Query] [DecidableEq Address] [DecidableEq Y] [SampleableType Y]
  (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
  (config : Configuration Cfg Address) (fill : Y)
  (opened : (service : Key) → (ins : List V.Ty) → HList M.Val ins →
    Option (TreeOpening Y config))
  (ack : (τ : V.Ty) → Option (M.Val τ))

local notation "𝒮" => treeCommitment M model config fill opened ack

/-- A log of the library, as the committed game holds one. -/
def unLog (log : MerkleTreeExtractor.QueryLog Query Y) : List (Query × Y) :=
  log.map fun e => (e.1, e.2)

omit [DecidableEq Query] [DecidableEq Y] [SampleableType Y] in
theorem unLog_asLog (log : List (Query × Y)) : unLog (asLog log) = log := by
  simp only [unLog, asLog, List.map_map]
  exact (List.map_congr_left (g := id) fun _ _ => rfl).trans (List.map_id log)

omit [DecidableEq Query] [DecidableEq Y] [SampleableType Y] in
theorem asLog_unLog (log : MerkleTreeExtractor.QueryLog Query Y) : asLog (unLog log) = log := by
  simp only [unLog, asLog, List.map_map]
  exact (List.map_congr_left (g := id) fun _ _ => rfl).trans (List.map_id log)

open Classical in
/-- **An attempt that counts**: accepted, for a token named, at a checkpoint recorded, and not
agreeing with the table extracted at the checkpoint's log. -/
noncomputable def wonAt (named : List (Cfg × Y))
    (ext : ExtractorState Cfg Query Address Y config)
    (a : AnyEvaluatedOpeningClaim Cfg Query Address Y config) : Bool :=
  a.2.accepted && decide ((a.1, a.2.checkpoint.root) ∈ named) &&
    decide ((⟨a.1, a.2.checkpoint⟩ : AnyCheckpoint Cfg Query Address Y config) ∈
      ext.checkpoints) &&
    !(𝒮).agrees (⟨a.1, a.2.checkpoint.root, a.2.opening⟩ : TreeOpening Y config)
      ((𝒮).extract (unLog a.2.checkpoint.cumulativeLog) a.1 a.2.checkpoint.root)

/-- **What is read off the library's game**: some attempt counts. -/
noncomputable def won (x : List (Cfg × Y) × Transcript Cfg Query Address Y config) : Bool :=
  x.2.attempts.any (wonAt model config fill opened ack x.1 x.2.extractorState)

/-- **What is read off holds only where the library's event does.** -/
theorem anyDisagreement_of_won (x : List (Cfg × Y) × Transcript Cfg Query Address Y config)
    (holds : won model config fill opened ack x = true) :
    Transcript.HasAnyCheckpointExtractionDisagreement model x.2 := by
  obtain ⟨a, mem, counts⟩ := List.any_eq_true.mp holds
  simp only [wonAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at counts
  obtain ⟨⟨⟨accepted, -⟩, recorded⟩, differs⟩ := counts
  have ne := extractedOpening_ne_of_not_agrees model config fill opened ack
    ⟨a.1, a.2.checkpoint.root, a.2.opening⟩ (unLog a.2.checkpoint.cumulativeLog) differs
  rw [asLog_unLog] at ne
  exact Or.inl ⟨a.1, a.2, mem, recorded, accepted, ne⟩

/-- **A record of our game and the library's state keep step**: the record's log is the
library's with the part of the running phase that is behind; the tokens marked are the tokens
named; and the first checkpoint recorded for a token marked has the mark's log. -/
structure Tracks (r : Record 𝒮) (named : List (Cfg × Y))
    (ext : ExtractorState Cfg Query Address Y config)
    (pre : MerkleTreeExtractor.QueryLog Query Y) : Prop where
  log : asLog r.log = ext.cumulativeLog ++ pre
  marks : r.marks.map (·.1) = named
  first : ∀ (tag : Cfg) (root : Y) (log : List (Query × Y)), ((tag, root), log) ∈ r.marks →
    firstAt ext tag root = some ⟨tag, { root, cumulativeLog := asLog log }⟩

local notation "𝒯" => Tracks model config fill opened ack

variable {model config fill opened ack}

theorem Tracks.record {r : Record 𝒮} {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config}
    {pre : MerkleTreeExtractor.QueryLog Query Y} (tracks : 𝒯 r named ext pre) (tag : Cfg)
    (root : Y) : 𝒯 r named (ext.record tag pre root) [] where
  log := by
    rw [tracks.log]
    simp [ExtractorState.record]
  marks := tracks.marks
  first tag' root' log mem := firstAt_record_of_some (tracks.first tag' root' log mem) tag pre root

theorem Tracks.hash {r : Record 𝒮} {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config}
    {pre : MerkleTreeExtractor.QueryLog Query Y} (tracks : 𝒯 r named ext pre) (q : Query)
    (reply : Y) :
    𝒯 (Record.next 𝒮 (.inl q) reply r) named ext (pre ++ [⟨q, reply⟩]) where
  log := by
    change asLog (r.log ++ [(q, reply)]) = _
    rw [← List.append_assoc, ← tracks.log]
    simp [asLog]
  marks := tracks.marks
  first := tracks.first

theorem mark_of_named {r : Record 𝒮} {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config}
    {pre : MerkleTreeExtractor.QueryLog Query Y} (tracks : 𝒯 r named ext pre) (token : Cfg × Y)
    (old : token ∈ named) : r.mark [token] = r := by
  have marked : r.marks.any (fun m => decide (m.1 = token)) = true := by
    rw [← tracks.marks] at old
    obtain ⟨m, mem, same⟩ := List.mem_map.mp old
    exact List.any_eq_true.mpr ⟨m, mem, decide_eq_true same⟩
  simp [Record.mark, marked]

theorem mark_of_new {r : Record 𝒮} {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config}
    {pre : MerkleTreeExtractor.QueryLog Query Y} (tracks : 𝒯 r named ext pre) (token : Cfg × Y)
    (new : token ∉ named) : r.mark [token] = { r with marks := (token, r.log) :: r.marks } := by
  have unmarked : r.marks.any (fun m => decide (m.1 = token)) = false := by
    rw [List.any_eq_false]
    intro m mem same
    exact new (tracks.marks ▸ List.mem_map.mpr ⟨m, mem, of_decide_eq_true same⟩)
  simp [Record.mark, unmarked]

theorem Tracks.name {r : Record 𝒮} {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config}
    {pre : MerkleTreeExtractor.QueryLog Query Y} (tracks : 𝒯 r named ext pre)
    (fresh : Fresh named ext) (token : Cfg × Y) (new : token ∉ named) :
    𝒯 (r.mark [token]) (token :: named) (ext.record token.1 pre token.2) [] := by
  rw [mark_of_new tracks token new]
  refine ⟨?_, ?_, ?_⟩
  · change asLog r.log = _
    rw [tracks.log]
    simp [ExtractorState.record]
  · change token :: r.marks.map (·.1) = _
    rw [tracks.marks]
  · intro tag root log mem
    rcases List.mem_cons.mp mem with here | there
    · injection here with token_eq log_eq
      subst token_eq log_eq
      rw [tracks.log]
      exact firstAt_record_of_fresh fresh new pre
    · exact firstAt_record_of_some (tracks.first tag root log there) _ _ _

/-- **An opening counts in our game exactly when its claim counts in the library's**, at any
acceptance. -/
theorem wonAt_toClaim {r : Record 𝒮} {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config}
    {pre : MerkleTreeExtractor.QueryLog Query Y} (tracks : 𝒯 r named ext pre)
    (o : TreeOpening Y config) (b : Bool) :
    wonAt model config fill opened ack named ext
        ⟨(toClaim ext o).tag,
          { checkpoint := (toClaim ext o).checkpoint
            opening := (toClaim ext o).opening
            accepted := b }⟩ =
      (b && (r.marks.any (fun m => decide (m.1 = (o.tag, o.root))) &&
        !(𝒮).agrees o (r.extraction (o.tag, o.root)))) := by
  cases found : r.marks.find? (fun m => decide (m.1 = (o.tag, o.root))) with
  | none =>
    have unmarked : r.marks.any (fun m => decide (m.1 = (o.tag, o.root))) = false := by
      rw [List.any_eq_false]
      exact List.find?_eq_none.mp found
    have new : (o.tag, o.root) ∉ named := by
      rw [← tracks.marks]
      intro mem
      obtain ⟨m, mem, same⟩ := List.mem_map.mp mem
      exact List.find?_eq_none.mp found m mem (decide_eq_true same)
    simp [wonAt, toClaim, unmarked, new]
  | some m =>
    have mem := List.mem_of_find?_eq_some found
    have same : m.1 = (o.tag, o.root) := of_decide_eq_true
      (List.find?_eq_some_iff_append.mp found).1
    have marked : r.marks.any (fun m => decide (m.1 = (o.tag, o.root))) = true :=
      List.any_eq_true.mpr ⟨m, mem, decide_eq_true same⟩
    have old : (o.tag, o.root) ∈ named := tracks.marks ▸ List.mem_map.mpr ⟨m, mem, same⟩
    have first := tracks.first o.tag o.root m.2 (by rw [← same]; exact mem)
    have log : logOf ext o.tag o.root = asLog m.2 := by simp [logOf, first]
    have recorded : (⟨o.tag, { root := o.root, cumulativeLog := asLog m.2 }⟩ :
        AnyCheckpoint Cfg Query Address Y config) ∈ ext.checkpoints :=
      List.mem_of_find?_eq_some first
    have extraction : r.extraction (o.tag, o.root) = (𝒮).extract m.2 o.tag o.root := by
      simp [Record.extraction, found]
    simp [wonAt, toClaim, log, recorded, old, marked, extraction, unLog_asLog]

/-- **The end of our game is the library's checks with the result read off.** -/
theorem hashEnd_eq_verify {r : Record 𝒮} {named : List (Cfg × Y)}
    {ext : ExtractorState Cfg Query Address Y config}
    {pre : MerkleTreeExtractor.QueryLog Query Y} (tracks : 𝒯 r named ext pre)
    (openings : List (TreeOpening Y config)) :
    hashEnd 𝒮 (openings, r) =
      (fun attempts => attempts.any (wonAt model config fill opened ack named ext)) <$>
        verifyOpeningClaims model (openings.map (toClaim ext)) := by
  simp only [hashEnd]
  induction openings with
  | nil => simp [filterM_nil_eq, verifyOpeningClaims]
  | cons o openings ih =>
    simp only [List.map_cons, verifyOpeningClaims, filterM_cons_eq, bind_assoc, pure_bind,
      map_bind, map_pure, List.any_cons]
    refine bind_congr fun b => ?_
    have rest := congrArg (fun x => (fun v => (b && ((r.marks.any fun m =>
      decide (m.1 = (o.tag, o.root))) && !(𝒮).agrees o (r.extraction (o.tag, o.root)))) || v) <$> x)
      ih
    simp only [map_eq_pure_bind, bind_assoc, pure_bind] at rest
    rw [wonAt_toClaim tracks o b]
    refine Eq.trans ?_ rest
    refine bind_congr fun kept => ?_
    cases b <;> simp

theorem asks_filterM (openings : List (TreeOpening Y config)) :
    Asks (openings.filterM fun o => (𝒮).check o)
      (openings.map fun o => o.batch.proof.queryCount).sum := by
  induction openings with
  | nil =>
    rw [filterM_nil_eq]
    exact Asks.pure []
  | cons o openings ih =>
    rw [filterM_cons_eq]
    have step := (asks_check model config fill opened ack o).bind fun b =>
      ih.bind fun rest => Asks.pure (if b then o :: rest else rest)
    rw [List.map_cons, List.sum_cons]
    convert step using 1
    omega

/-- A bound on the end of our game bounds the count of the openings' claims. -/
theorem claims_le_of_bound (openings : List (TreeOpening Y config)) (r : Record 𝒮)
    (ext : ExtractorState Cfg Query Address Y config) (b : ℕ)
    (total : IsTotalQueryBound (hashEnd 𝒮 (openings, r)) b) :
    claimsQueryCount (openings.map (toClaim ext)) ≤ b := by
  have asks : Asks (hashEnd 𝒮 (openings, r))
      (0 + (openings.map fun o => o.batch.proof.queryCount).sum) :=
    (asks_filterM openings).bind fun _ => Asks.pure _
  have : ∀ t : (Query →ₒ Y).Domain, Nonempty ((Query →ₒ Y).Range t) := fun _ => ⟨fill⟩
  have le := asks.le_of_isTotalQueryBound b total
  have count : claimsQueryCount (openings.map (toClaim ext)) =
      (openings.map fun o => o.batch.proof.queryCount).sum := by
    simp [claimsQueryCount, OpeningClaim.queryCount, toClaim, Function.comp_def]
  omega

variable [Inhabited Cfg]

local notation "𝒞" => OracleComp (ofFn (BCell 𝒮)) (List (TreeOpening Y config))

/-- **Our game for a computation that has ended is the library's**, each phase left giving the
fixed token. -/
theorem hashGame_pure_eq (Qh : ℕ) (openings : List (TreeOpening Y config))
    (named : List (Cfg × Y)) :
    ∀ (rounds : ℕ) (ext : ExtractorState Cfg Query Address Y config)
      (pre : MerkleTreeExtractor.QueryLog Query Y) (r : Record 𝒮) (b : ℕ),
      𝒯 r named ext pre → b ≤ Qh → IsTotalQueryBound (hashGame 𝒮 (pure openings) r) b →
        hashGame 𝒮 (pure openings) r =
          won model config fill opened ack <$>
            game model config fill opened ack Qh rounds (pure openings) named ext pre := by
  intro rounds
  induction rounds with
  | zero =>
    intro ext pre r b tracks le total
    have ends : hashGame 𝒮 (pure openings) r = hashEnd 𝒮 (openings, r) := by simp [hashGame]
    rw [ends] at total ⊢
    have within := (claims_le_of_bound openings r ext b total).trans le
    rw [game_pure_zero, cut_eq_self _ _ within, hashEnd_eq_verify tracks, map_bind]
    simp only [map_eq_pure_bind, pure_bind, won]
  | succ rounds ih =>
    intro ext pre r b tracks le total
    rw [game_pure_succ]
    exact ih _ _ r b (tracks.record default fill) le total

/-- **Our game over the hash alone is the library's program at the computation's adversary**,
with the result read off: for a computation that names at most as many tokens as there are
phases left, from a record and a state of the library that keep step. -/
theorem hashGame_eq (Qh : ℕ) (d : 𝒞) :
    ∀ (rounds b : ℕ) (named : List (Cfg × Y))
      (ext : ExtractorState Cfg Query Address Y config)
      (pre : MerkleTreeExtractor.QueryLog Query Y) (r : Record 𝒮),
      𝒯 r named ext pre → Fresh named ext → b ≤ Qh →
      IsQueryBoundP (liftComp d (bspec 𝒮)) (isNaming ·) rounds →
      IsTotalQueryBound (hashGame 𝒮 d r) b →
        hashGame 𝒮 d r =
          won model config fill opened ack <$>
            game model config fill opened ack Qh rounds d named ext pre := by
  induction d using OracleComp.inductionOn with
  | pure openings =>
    intro rounds b named ext pre r tracks _ le _ total
    exact hashGame_pure_eq Qh openings named rounds ext pre r b tracks le total
  | query_bind t k ih =>
    intro rounds b named ext pre r tracks fresh le names total
    rcases t with q | token
    · have run : hashGame 𝒮 (liftM ((ofFn (BCell 𝒮)).query (.inl q)) >>= k) r =
          liftM ((Query →ₒ Y).query q) >>= fun reply =>
            hashGame 𝒮 (k reply) (Record.next 𝒮 (.inl q) reply r) := by
        simp only [hashGame]
        rw [watchHash_hash_bind, bind_assoc]
      rw [run] at total ⊢
      rw [game_hash model config fill opened ack Qh rounds q k named ext pre, map_bind]
      rw [isTotalQueryBound_query_bind_iff] at total
      rw [liftComp_ask_bind, isQueryBoundP_query_bind_iff] at names
      refine bind_congr fun reply => ?_
      exact ih reply rounds (b - 1) named ext _ _ (tracks.hash q reply) fresh (by omega)
        (names.2 reply) (total.2 reply)
    · have run : hashGame 𝒮 (liftM ((ofFn (BCell 𝒮)).query (.inr token)) >>= k) r =
          hashGame 𝒮 (k ()) (r.mark [token]) := by
        simp only [hashGame]
        rw [watchHash_name_bind]
      rw [run] at total ⊢
      rw [liftComp_ask_bind, isQueryBoundP_query_bind_iff] at names
      obtain ⟨positive, rest⟩ := names
      have positive : 0 < rounds := positive.resolve_left fun no => no rfl
      obtain ⟨rounds, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
      by_cases old : token ∈ named
      · rw [game_name_old model config fill opened ack Qh rounds token k named ext pre old]
        rw [mark_of_named tracks token old] at total ⊢
        exact ih () (rounds + 1) b named ext pre r tracks fresh le
          ((rest ()).mono (Nat.le_succ _)) total
      · rw [game_name_new model config fill opened ack Qh rounds token k named ext pre old]
        exact ih () rounds b (token :: named) _ [] _ (tracks.name fresh token old)
          (fresh.name token pre) le (rest ()) total

/-- The library's phases at the adversary and what follows them are the game, the tokens named
dropped. -/
theorem runCommitments_bind_eq_game (Qh : ℕ) (oa : 𝒞) :
    ∀ (rounds first : ℕ) (state : 𝒞 × List (Cfg × Y))
      (ext : ExtractorState Cfg Query Address Y config),
      ((committer model config fill opened ack oa).runCommitments rounds first state ext >>=
        fun x => (openingPhase model config fill opened ack Qh x.1 x.2).withQueryLog >>=
          fun out => verifyOpeningClaims model out.1 >>= fun attempts =>
            pure ({ extractorState := x.2, attempts, terminalSuffix := out.2 } :
              Transcript Cfg Query Address Y config)) =
        Prod.snd <$> game model config fill opened ack Qh rounds state.1 state.2 ext [] := by
  intro rounds
  induction rounds with
  | zero =>
    intro first state ext
    simp [SequentialCommitter.runCommitments, game]
  | succ rounds ih =>
    intro first state ext
    simp only [SequentialCommitter.runCommitments, game, bind_assoc, map_bind, List.nil_append]
    refine bind_congr fun out => ?_
    exact ih (first + 1) out.1.2.2 _

/-- **The library's program at the adversary is the game**, the tokens named dropped. -/
theorem inner_eq_game (Qh rounds : ℕ) (oa : 𝒞) :
    extractabilityInner model config rounds (adversary model config fill opened ack Qh oa) =
      Prod.snd <$>
        game model config fill opened ack Qh rounds oa [] ExtractorState.empty [] :=
  runCommitments_bind_eq_game Qh oa rounds 0 (oa, []) ExtractorState.empty

/-- The adversary's claims stay within the verifier's bound: the list is cut there. -/
theorem adversary_verifierBound (Qh : ℕ) (oa : 𝒞) :
    (adversary model config fill opened ack Qh oa).HasVerifierQueryBound Qh := by
  intro state ext claims mem
  simp only [adversary, openingPhase, support_map, Set.mem_image] at mem
  obtain ⟨openings, -, rfl⟩ := mem
  exact claimsQueryCount_cut_le Qh _

/-- A bound on the game bounds the adversary's own queries: the phases and the opening
phase. -/
theorem adversary_prefixBound (Qh rounds : ℕ) (oa : 𝒞)
    (bound : IsTotalQueryBound
      (game model config fill opened ack Qh rounds oa [] ExtractorState.empty []) Qh) :
    (adversary model config fill opened ack Qh oa).IsAdversaryPrefixQueryBound rounds Qh := by
  have inner : IsTotalQueryBound
      ((committer model config fill opened ack oa).runCommitments rounds 0 (oa, [])
          ExtractorState.empty >>=
        fun x => (openingPhase model config fill opened ack Qh x.1 x.2).withQueryLog >>=
          fun out => verifyOpeningClaims model out.1 >>= fun attempts =>
            pure ({ extractorState := x.2, attempts, terminalSuffix := out.2 } :
              Transcript Cfg Query Address Y config)) Qh := by
    rw [runCommitments_bind_eq_game Qh oa rounds 0 (oa, []) ExtractorState.empty]
    exact (isQueryBound_map_iff _ _ _ _ _).mpr bound
  change IsTotalQueryBound
    ((committer model config fill opened ack oa).runCommitments rounds 0 (oa, [])
        ExtractorState.empty >>=
      fun x => openingPhase model config fill opened ack Qh x.1 x.2 >>= fun _ => pure ()) Qh
  refine isTotalQueryBound_bind_mono_right inner fun x m more => ?_
  have opening := (isTotalQueryBound_withQueryLog_iff _ _).mp more.of_bind_left
  have padded : IsTotalQueryBound
      (openingPhase model config fill opened ack Qh x.1 x.2 >>= pure) m := by
    rw [bind_pure]
    exact opening
  exact isTotalQueryBound_bind_mono_right padded fun _ _ _ => trivial

variable (model config fill opened ack)

/-- **The tree module extracts.** For a computation that names at most `C` tokens and whose game
asks the hash at most `Qh` times, the bound is the library's for `C` checkpoints of at most
`perCheckpoint` nodes each, `Qh` queries of the adversary and `Qh` of the verifier, over a
hash with uniform answers. -/
theorem treeCommitment_extracts [Finite Y] [UniformAnswerMeasure (Query →ₒ Y)]
    (perCheckpoint : ℕ) (nodes : ∀ tag, config.nodeBudget tag ≤ perCheckpoint) :
    (𝒮).Extracts fun C Qh =>
      (multiCheckpointROMErrorNumerator (C * perCheckpoint) C Qh Qh : ℝ≥0∞) *
        (Nat.card Y : ℝ≥0∞)⁻¹ := by
  refine Commitment.extracts_of_hashGame 𝒮 _ fun C Qh oa names total => ?_
  have start : 𝒯 (⟨[], []⟩ : Record 𝒮) [] ExtractorState.empty [] :=
    ⟨rfl, rfl, fun _ _ _ mem => absurd mem List.not_mem_nil⟩
  have eq := hashGame_eq Qh oa C Qh [] ExtractorState.empty [] ⟨[], []⟩ start
    (fun _ mem => absurd mem List.not_mem_nil) le_rfl names total
  have gameBound : IsTotalQueryBound
      (game model config fill opened ack Qh C oa [] ExtractorState.empty []) Qh := by
    rw [eq] at total
    exact (isQueryBound_map_iff _ _ _ _ _).mp total
  have bound := anyCheckpointDisagreement_rom_bound_of_prefixQueryBound model config C
    (adversary model config fill opened ack Qh oa) Qh (C * perCheckpoint) C Qh perCheckpoint
    (adversary_prefixBound Qh C oa gameBound) (adversary_verifierBound Qh oa) nodes le_rfl le_rfl
  refine le_trans ?_ bound
  rw [eq, extractabilityExperiment, inner_eq_game, withCacheOverlay_map, withCacheOverlay_map,
    prEvent_map, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun x _ holds =>
    anyDisagreement_of_won model config fill opened ack x holds

end Won

end ZkcFormal.Tree
