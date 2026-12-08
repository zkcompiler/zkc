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
variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {A B : Type}

/-- A bound on a computation and what follows holds with what follows replaced by what asks no
more. -/
theorem isTotalQueryBound_bind_mono_right {oa : OracleComp spec A} {f g : A → OracleComp spec B}
    {n : ℕ} (bound : IsTotalQueryBound (oa >>= f) n)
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

end Won

end ZkcFormal.Tree
