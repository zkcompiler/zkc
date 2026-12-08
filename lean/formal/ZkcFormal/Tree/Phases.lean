module

public import ZkcFormal.Tree.Module

@[expose] public section

/-!
The game of the tree module's bound, as the library's game of sequential commitments.

The library bounds an adversary that commits in phases, each ending with a configuration and a
root at which the hash log is recorded, and then gives opening claims at recorded checkpoints.
A computation of our game names tokens as it goes. Its adversary (`adversary`): a phase runs
the computation to its next naming of a token not yet named (`advance`); the state between
phases is the rest of the computation with the tokens named; when the computation has ended a
phase gives a fixed token; the opening phase runs the rest and gives each opening as a claim at
the first checkpoint recorded for its token (`toClaim`), the list being cut where the checks
would pass the verifier's bound (`cut`).

The library's program at this adversary, with the tokens named kept beside its transcript, is
`game`; its equations at a computation's first step are the lemmas `game_hash`,
`game_name_old`, `game_name_new`, `game_pure_succ` and `game_pure_zero`. That our game over the
hash alone is this program with the result read off is in `ZkcFormal/Tree/Extracts.lean`.
-/

namespace ZkcFormal.Tree
open Zkc.Core OracleComp OracleSpec BinaryTree InductiveMerkleTree MerkleTreeMultiExtractability
open ZkcFormal.Committed

section Asks
variable {ι : Type} {spec : OracleSpec ι} {A B : Type}

/-- A computation that asks exactly `n` queries on every path. -/
inductive Asks : OracleComp spec A → ℕ → Prop
  | pure (a : A) : Asks (pure a) 0
  | ask (t : spec.Domain) {k : spec.Range t → OracleComp spec A} {n : ℕ} :
      (∀ u, Asks (k u) n) → Asks (liftM (spec.query t) >>= k) (n + 1)

theorem Asks.bind {oa : OracleComp spec A} {f : A → OracleComp spec B} {m n : ℕ}
    (first : Asks oa m) (rest : ∀ a, Asks (f a) n) : Asks (oa >>= f) (n + m) := by
  induction first with
  | pure a => simpa using rest a
  | ask t _ ih => rw [bind_assoc]; exact .ask t ih

/-- A computation that asks exactly `m` queries, followed by anything, is bounded by no fewer
than `m`. -/
theorem Asks.le_of_isTotalQueryBound [∀ t : spec.Domain, Nonempty (spec.Range t)]
    {oa : OracleComp spec A} {m : ℕ} (asks : Asks oa m) :
    ∀ (n : ℕ), IsTotalQueryBound oa n → m ≤ n := by
  induction asks with
  | pure a => intro n _; exact Nat.zero_le n
  | @ask t k m _ ih =>
    intro n bound
    rw [isTotalQueryBound_query_bind_iff] at bound
    obtain ⟨u⟩ := (inferInstance : Nonempty (spec.Range t))
    have := ih u (n - 1) (bound.2 u)
    omega

theorem asks_query (t : spec.Domain) :
    Asks (liftM (spec.query t) : OracleComp spec (spec.Range t)) 1 := by
  simpa using Asks.ask t fun u => Asks.pure u

/-- The fold of a batch opening asks once at each node that it visits. -/
theorem asks_getPutativeBatchRoot {Y : Type} {s : Skeleton}
    (nodeHash : SkeletonInternalIndex s → Y → Y → OracleComp spec Y)
    {sel : LeafData Bool s} (values : SelectedValues Y sel) (proof : BatchProof Y sel)
    (one : ∀ a l r, Asks (nodeHash a l r) 1) :
    Asks (AddressedMerkleTree.getPutativeBatchRootAddressedM nodeHash values proof)
      proof.queryCount := by
  induction proof with
  | leaf => exact .pure _
  | internalBoth pl pr ihl ihr =>
    have both := (ihl (fun a => nodeHash (.ofLeft a)) values.1 fun a => one (.ofLeft a)).bind
      fun left => (ihr (fun a => nodeHash (.ofRight a)) values.2 fun a => one (.ofRight a)).bind
        fun right => one .ofInternal left right
    simp only [AddressedMerkleTree.getPutativeBatchRootAddressedM, BatchProof.queryCount]
    exact (by omega : 1 + pr.queryCount + pl.queryCount = pl.queryCount + pr.queryCount + 1) ▸ both
  | pruneRight hr rightRoot pl ih =>
    have both := (ih (fun a => nodeHash (.ofLeft a)) values.1 fun a => one (.ofLeft a)).bind
      fun left => one .ofInternal left rightRoot
    simp only [AddressedMerkleTree.getPutativeBatchRootAddressedM, BatchProof.queryCount]
    exact (by omega : 1 + pl.queryCount = pl.queryCount + 1) ▸ both
  | pruneLeft hl leftRoot pr ih =>
    have both := (ih (fun a => nodeHash (.ofRight a)) values.2 fun a => one (.ofRight a)).bind
      fun right => one .ofInternal leftRoot right
    simp only [AddressedMerkleTree.getPutativeBatchRootAddressedM, BatchProof.queryCount]
    exact (by omega : 1 + pr.queryCount = pr.queryCount + 1) ▸ both

end Asks

section Claims
variable {Cfg Query Address Y : Type} {config : Configuration Cfg Address}

/-- A query and the rest, run with the log. -/
theorem withQueryLog_query_bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {A : Type}
    (t : spec.Domain) (k : spec.Range t → OracleComp spec A) :
    (liftM (spec.query t) >>= k).withQueryLog =
      liftM (spec.query t) >>= fun u =>
        (fun z => (z.1, (⟨t, u⟩ : (t : spec.Domain) × spec.Range t) :: z.2)) <$>
          (k u).withQueryLog := by
  rw [withQueryLog_bind, withQueryLog_query, bind_assoc]
  refine bind_congr fun u => ?_
  rw [pure_bind]
  rfl

/-- The first checkpoint recorded for a token. -/
def firstAt [DecidableEq Cfg] [DecidableEq Y] (ext : ExtractorState Cfg Query Address Y config)
    (tag : Cfg) (root : Y) : Option (AnyCheckpoint Cfg Query Address Y config) :=
  ext.checkpoints.find? fun cp => decide (cp.1 = tag ∧ cp.2.root = root)

/-- The log of the first checkpoint recorded for a token. -/
def logOf [DecidableEq Cfg] [DecidableEq Y] (ext : ExtractorState Cfg Query Address Y config)
    (tag : Cfg) (root : Y) : MerkleTreeExtractor.QueryLog Query Y :=
  ((firstAt ext tag root).map (·.2.cumulativeLog)).getD []

/-- **An opening as a claim**: at the first checkpoint recorded for its token. -/
def toClaim [DecidableEq Cfg] [DecidableEq Y] (ext : ExtractorState Cfg Query Address Y config)
    (o : TreeOpening Y config) : OpeningClaim Query Y config :=
  ⟨o.tag, { root := o.root, cumulativeLog := logOf ext o.tag o.root }, o.batch⟩

/-- The claims whose checks stay within a budget of hash queries: the longest such prefix. -/
def cut : ℕ → List (OpeningClaim Query Y config) → List (OpeningClaim Query Y config)
  | _, [] => []
  | budget, claim :: claims =>
      if claim.queryCount ≤ budget then claim :: cut (budget - claim.queryCount) claims else []

theorem claimsQueryCount_cut_le (budget : ℕ) (claims : List (OpeningClaim Query Y config)) :
    claimsQueryCount (cut budget claims) ≤ budget := by
  induction claims generalizing budget with
  | nil => simp [cut, claimsQueryCount]
  | cons claim claims ih =>
    unfold cut
    split
    · have := ih (budget - claim.queryCount)
      simp only [claimsQueryCount, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simp [claimsQueryCount]

theorem cut_eq_self (budget : ℕ) (claims : List (OpeningClaim Query Y config))
    (within : claimsQueryCount claims ≤ budget) : cut budget claims = claims := by
  induction claims generalizing budget with
  | nil => rfl
  | cons claim claims ih =>
    simp only [claimsQueryCount, List.map_cons, List.sum_cons] at within
    have here : claim.queryCount ≤ budget := by omega
    simp only [cut, here, ↓reduceIte, List.cons.injEq, true_and]
    apply ih
    simp only [claimsQueryCount]
    omega

end Claims

section Adversary
variable {V : Vocabulary} {M : Model V} {Cfg Query Address Y : Type}
  [DecidableEq Cfg] [DecidableEq Query] [DecidableEq Address] [DecidableEq Y] [SampleableType Y]
  (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
  (config : Configuration Cfg Address) (fill : Y)
  (opened : (service : Key) → (ins : List V.Ty) → HList M.Val ins →
    Option (TreeOpening Y config))
  (ack : (τ : V.Ty) → Option (M.Val τ))

local notation "𝒮" => treeCommitment M model config fill opened ack

/-- **The module's check asks exactly the opening's count**, on every path. -/
theorem asks_check (o : TreeOpening Y config) : Asks ((𝒮).check o) o.batch.proof.queryCount := by
  have root := (asks_getPutativeBatchRoot
    (fun position left right => liftM ((Query →ₒ Y).query
      (model.mkQuery (config.addressKey o.tag position) (left, right))))
    o.batch.values o.batch.proof fun _ _ _ => asks_query _).bind
      fun putative => Asks.pure (putative == o.root)
  change Asks (MerkleTreeBatchExtractability.verifyOpening model (config.addressKey o.tag) o.root
    o.batch) _
  simpa [MerkleTreeBatchExtractability.verifyOpening,
    AddressedMerkleTree.verifyBatchProofAddressedM] using root

local notation "𝒞" => OracleComp (ofFn (BCell 𝒮)) (List (TreeOpening Y config))

/-- The rest of a computation, over the hash alone: a naming asks nothing. -/
def finish (oa : 𝒞) : OracleComp (Query →ₒ Y) (List (TreeOpening Y config)) :=
  simulateQ (⟨fun
    | .inl q => (liftM ((Query →ₒ Y).query q) : OracleComp (Query →ₒ Y) Y)
    | .inr _ => pure ()⟩ : QueryImpl (ofFn (BCell 𝒮)) (OracleComp (Query →ₒ Y))) oa

theorem finish_pure (openings : List (TreeOpening Y config)) :
    finish model config fill opened ack (pure openings) = pure openings := rfl

theorem finish_hash (q : Query) (k : Y → 𝒞) :
    finish model config fill opened ack (liftM ((ofFn (BCell 𝒮)).query (.inl q)) >>= k) =
      liftM ((Query →ₒ Y).query q) >>= fun reply =>
        finish model config fill opened ack (k reply) := rfl

variable [Inhabited Cfg]

/-- **A phase of the adversary**: the computation up to its next naming of a token not yet
named, which the phase gives with the rest of the computation; a computation that has ended
gives a fixed token and stays. -/
def advance : 𝒞 → List (Cfg × Y) →
    OracleComp (Query →ₒ Y) (Cfg × Y × (𝒞 × List (Cfg × Y))) :=
  OracleComp.construct
    (C := fun _ => List (Cfg × Y) →
      OracleComp (Query →ₒ Y) (Cfg × Y × (𝒞 × List (Cfg × Y))))
    (fun openings named => pure (default, fill, (pure openings, named)))
    (fun t k next named =>
      match t, k, next with
      | .inl q, _, next =>
          (liftM ((Query →ₒ Y).query q) : OracleComp (Query →ₒ Y) Y) >>= fun reply =>
            next reply named
      | .inr token, k, next =>
          let token' : Cfg × Y := token
          if token' ∈ named then next () named
          else pure (token'.1, token'.2, (k (), token' :: named)))

/-- The committer of a computation: its phases, from the computation with no token named. -/
def committer (oa : 𝒞) : SequentialCommitter Cfg Query Y where
  State := 𝒞 × List (Cfg × Y)
  initialState := (oa, [])
  commit _ state := advance model config fill opened ack state.1 state.2

/-- **The opening phase**: the rest of the computation, and its openings as claims, cut to the
verifier's bound. -/
def openingPhase (Qh : ℕ) (state : 𝒞 × List (Cfg × Y))
    (ext : ExtractorState Cfg Query Address Y config) :
    OracleComp (Query →ₒ Y) (List (OpeningClaim Query Y config)) :=
  (fun openings => cut Qh (openings.map (toClaim ext))) <$>
    finish model config fill opened ack state.1

/-- **The library's adversary of a computation.** -/
def adversary (Qh : ℕ) (oa : 𝒞) : Adversary Cfg Query Address Y config where
  committer := committer model config fill opened ack oa
  opening := openingPhase model config fill opened ack Qh

theorem advance_pure (openings : List (TreeOpening Y config)) (named : List (Cfg × Y)) :
    advance model config fill opened ack (pure openings) named =
      pure (default, fill, (pure openings, named)) := rfl

theorem advance_hash (q : Query) (k : Y → 𝒞) (named : List (Cfg × Y)) :
    advance model config fill opened ack (liftM ((ofFn (BCell 𝒮)).query (.inl q)) >>= k) named =
      liftM ((Query →ₒ Y).query q) >>= fun reply =>
        advance model config fill opened ack (k reply) named := rfl

theorem advance_name (token : Cfg × Y) (k : Unit → 𝒞) (named : List (Cfg × Y)) :
    advance model config fill opened ack
        (liftM ((ofFn (BCell 𝒮)).query (.inr token)) >>= k) named =
      if token ∈ named then advance model config fill opened ack (k ()) named
      else pure (token.1, token.2, (k (), token :: named)) := rfl

/-- **The game of the library's adversary, with the tokens named kept**: its phases, each
recorded with its log, then the opening phase and the checks. `pre` is the part of the running
phase's log that is behind. -/
def game (Qh : ℕ) : ℕ → 𝒞 → List (Cfg × Y) → ExtractorState Cfg Query Address Y config →
    MerkleTreeExtractor.QueryLog Query Y →
    OracleComp (Query →ₒ Y) (List (Cfg × Y) × Transcript Cfg Query Address Y config)
  | 0, rest, named, ext, pre =>
      (openingPhase model config fill opened ack Qh (rest, named) ext).withQueryLog >>= fun out =>
        verifyOpeningClaims model out.1 >>= fun attempts =>
          pure (named, { extractorState := ext, attempts, terminalSuffix := pre ++ out.2 })
  | rounds + 1, rest, named, ext, pre =>
      (advance model config fill opened ack rest named).withQueryLog >>= fun out =>
        game Qh rounds out.1.2.2.1 out.1.2.2.2 (ext.record out.1.1 (pre ++ out.2) out.1.2.1) []

theorem game_hash (Qh rounds : ℕ) (q : Query) (k : Y → 𝒞) (named : List (Cfg × Y))
    (ext : ExtractorState Cfg Query Address Y config)
    (pre : MerkleTreeExtractor.QueryLog Query Y) :
    game model config fill opened ack Qh rounds
        (liftM ((ofFn (BCell 𝒮)).query (.inl q)) >>= k) named ext pre =
      liftM ((Query →ₒ Y).query q) >>= fun reply =>
        game model config fill opened ack Qh rounds (k reply) named ext (pre ++ [⟨q, reply⟩]) := by
  cases rounds with
  | zero =>
    simp only [game, openingPhase]
    rw [finish_hash, map_bind, withQueryLog_query_bind]
    simp only [bind_assoc, bind_map_left, List.append_assoc, List.singleton_append]
  | succ rounds =>
    simp only [game]
    rw [advance_hash, withQueryLog_query_bind]
    simp only [bind_assoc, bind_map_left, List.append_assoc, List.singleton_append]

theorem game_name_old (Qh rounds : ℕ) (token : Cfg × Y) (k : Unit → 𝒞) (named : List (Cfg × Y))
    (ext : ExtractorState Cfg Query Address Y config)
    (pre : MerkleTreeExtractor.QueryLog Query Y) (old : token ∈ named) :
    game model config fill opened ack Qh (rounds + 1)
        (liftM ((ofFn (BCell 𝒮)).query (.inr token)) >>= k) named ext pre =
      game model config fill opened ack Qh (rounds + 1) (k ()) named ext pre := by
  simp only [game]
  rw [advance_name]
  simp only [old, ↓reduceIte]

theorem game_name_new (Qh rounds : ℕ) (token : Cfg × Y) (k : Unit → 𝒞) (named : List (Cfg × Y))
    (ext : ExtractorState Cfg Query Address Y config)
    (pre : MerkleTreeExtractor.QueryLog Query Y) (new : token ∉ named) :
    game model config fill opened ack Qh (rounds + 1)
        (liftM ((ofFn (BCell 𝒮)).query (.inr token)) >>= k) named ext pre =
      game model config fill opened ack Qh rounds (k ()) (token :: named)
        (ext.record token.1 pre token.2) [] := by
  simp only [game]
  rw [advance_name]
  simp only [new, ↓reduceIte, withQueryLog_pure, pure_bind, List.append_nil]

theorem game_pure_succ (Qh rounds : ℕ) (openings : List (TreeOpening Y config))
    (named : List (Cfg × Y)) (ext : ExtractorState Cfg Query Address Y config)
    (pre : MerkleTreeExtractor.QueryLog Query Y) :
    game model config fill opened ack Qh (rounds + 1) (pure openings) named ext pre =
      game model config fill opened ack Qh rounds (pure openings) named
        (ext.record default pre fill) [] := by
  simp only [game, advance_pure, withQueryLog_pure, pure_bind, List.append_nil]

theorem game_pure_zero (Qh : ℕ) (openings : List (TreeOpening Y config))
    (named : List (Cfg × Y)) (ext : ExtractorState Cfg Query Address Y config)
    (pre : MerkleTreeExtractor.QueryLog Query Y) :
    game model config fill opened ack Qh 0 (pure openings) named ext pre =
      verifyOpeningClaims model (cut Qh (openings.map (toClaim ext))) >>= fun attempts =>
        pure (named, { extractorState := ext, attempts, terminalSuffix := pre }) := by
  simp only [game, openingPhase, finish_pure, map_pure, withQueryLog_pure, pure_bind,
    List.append_nil]

end Adversary

end ZkcFormal.Tree
