import ZkcFormal.Committed
import ZkcFormal.Tree

/-!
The theorem of `committed` at a reader whose commitment is a hash tree, meeting all of its
hypotheses together.

The hash takes two values below `2 ^ 128` to one. A token is the root of a tree of four leaves.
The reader has one input token, hears one coin (a position below four), gets one message from
the prover (the leaf at the position and the two labels of its path), checks the opening of
the input token at the position, and returns when the leaf is `1`. The relation rejects a table
that has the leaf `1` at one position at most, a leaf that the table does not give being read
as `0`.

The written verifier's soundness comes from its round-by-round judgment through the transfer,
and the module's extraction bound from the library's bound for sequential commitments
(`ZkcFormal.Tree.treeCommitment_extracts`), so the bound of `sound` is `(Q + 1) / 4` and the
library's numerator at `Q + 1` checkpoints of seven nodes and `Qh + 2` hash queries, over
`2 ^ 128`. The leaf and the labels of a path are no tokens: they have a type of their own, so
the reader gets no token and the checkpoints are the input's.

The conclusion is not empty: the committed reader returns on a statement (`committed_returns`),
the event holds there at the record of an adversary who hashed a tree with the leaf `1` at one
position (`wins_on_return`), and the bound is below one for an adversary of two table queries
and `2 ^ 60` hash queries (`bound_below_one`).
-/

namespace ZkcFormalTests.Tree
open Zkc.Core OracleComp OracleSpec BinaryTree InductiveMerkleTree MerkleTreeMultiExtractability
open ZkcFormal.Written ZkcFormal.ProbabilisticProcess ZkcFormal.Transfer
open ZkcFormal.Committed ZkcFormal.Tree
open scoped ENNReal

/-! ## The hash and the trees -/

abbrev Digest : Type := Fin (2 ^ 128)

abbrev Query : Type := Digest × Digest

noncomputable local instance : UniformAnswerMeasure (Query →ₒ Digest) :=
  UniformAnswerMeasure.ofFiniteNonempty (Query →ₒ Digest)

/-- A hash of two values to one, without addresses. -/
def model : MerkleTreeExtractability.NodeQueryModel Query Unit Digest where
  view := { address := fun _ => (), input := id }
  mkQuery _ input := input
  address_mkQuery := by intros; rfl
  input_mkQuery := by intros; rfl

/-- A tree of four leaves. -/
abbrev four : Skeleton := .internal (.internal .leaf .leaf) (.internal .leaf .leaf)

/-- One configuration: a tree of four leaves. -/
@[reducible] def config : Configuration Unit Unit where
  skeleton _ := four
  addressKey _ _ := ()

theorem nodes : ∀ tag, config.nodeBudget tag ≤ 7 := by
  intro tag
  cases tag
  decide

/-! ## Vocabulary and model: a root, a plain hash value and a table; one law -/

/-- The nominal types: a root (the token), a hash value that is no token, and a table. -/
inductive Nominal
  | root
  | value
  | table
  deriving DecidableEq

def V : Vocabulary where
  TypeKey := Nominal
  RowKey := Empty
  LawKey := Unit
  row _ := none
  law _ := some ⟨[], .fin 4⟩
  literal _ _ := false
  decided key := nomatch key

def carriers : Carriers V where
  Carrier
    | .root => Digest
    | .value => Digest
    | .table => List Digest
  valid _ _ := True
  literal _ _ := none

def M : Model V where
  toCarriers := carriers
  apply row := nomatch row
  inDomain row := nomatch row
  defined row := nomatch row
  total row := nomatch row
  decides row := nomatch row
  keeps row := nomatch row
  literals _ _ h := nomatch h
  support _ sig _ _ out := Ty.Valid carriers sig.out out
  supported _ _ _ _ _ _ h := h

abbrev rootTy : V.Ty := .nominal .root
abbrev valueTy : V.Ty := .nominal .value
abbrev tableTy : V.Ty := .nominal .table
abbrev coinTy : V.Ty := .fin 4
abbrev unitTy : V.Ty := .tuple .nil
/-- The prover's message: the leaf and the two labels of its path, the lower first. -/
abbrev pathTy : V.Ty := .tuple (.cons valueTy (.cons valueTy (.cons valueTy .nil)))

/-- The written stage's pair: a record under a key of its own, a table and the token. -/
abbrev pairKey : Key := ⟨7⟩
def pairTy (τ : V.Ty) : V.Ty := .record pairKey false (.cons tableTy (.cons τ .nil))

/-! ## The openings of a reader's check -/

/-- The position that a coin's value names: a value past the last position names the last. -/
def pos (c : ℕ) : Fin 4 := if h : c < 4 then ⟨c, h⟩ else 3

/-- **The opening of one leaf**: the leaf at a position, the label beside it and the label of
the other half. -/
def openingAt (root : Digest) (p : Fin 4) (leaf lower upper : Digest) :
    TreeOpening Digest config :=
  match p with
  | 0 => ⟨(), root, ⟨.internal (.internal (.leaf true) (.leaf false))
      (.internal (.leaf false) (.leaf false)), ((leaf, ⟨⟩), (⟨⟩, ⟨⟩)),
      .pruneRight rfl upper (.pruneRight rfl lower .leaf)⟩⟩
  | 1 => ⟨(), root, ⟨.internal (.internal (.leaf false) (.leaf true))
      (.internal (.leaf false) (.leaf false)), ((⟨⟩, leaf), (⟨⟩, ⟨⟩)),
      .pruneRight rfl upper (.pruneLeft rfl lower .leaf)⟩⟩
  | 2 => ⟨(), root, ⟨.internal (.internal (.leaf false) (.leaf false))
      (.internal (.leaf true) (.leaf false)), ((⟨⟩, ⟨⟩), (leaf, ⟨⟩)),
      .pruneLeft rfl upper (.pruneRight rfl lower .leaf)⟩⟩
  | 3 => ⟨(), root, ⟨.internal (.internal (.leaf false) (.leaf false))
      (.internal (.leaf false) (.leaf true)), ((⟨⟩, ⟨⟩), (⟨⟩, leaf)),
      .pruneLeft rfl upper (.pruneLeft rfl lower .leaf)⟩⟩

/-- The leaf of the prover's message. -/
def leafOf (m : M.Val pathTy) : Digest := m.1
/-- The label beside the leaf. -/
def lowerOf (m : M.Val pathTy) : Digest := m.2.1
/-- The label of the other half. -/
def upperOf (m : M.Val pathTy) : Digest := m.2.2.1

/-- The operand types of a check: the token, the coin and the prover's message. -/
abbrev checkIns : List V.Ty := [rootTy, coinTy, pathTy]

/-- Which requests are checks: every request with a check's operand types, whatever its
values. -/
def openedOf (ins : List V.Ty) (payload : HList M.Val ins) : Option (TreeOpening Digest config) :=
  if h : ins = checkIns then
    match (h ▸ payload : HList M.Val checkIns) with
    | .cons d (.cons c (.cons m .nil)) =>
        some (openingAt d (pos c) (leafOf m) (lowerOf m) (upperOf m))
  else none

def ackOf : (τ : V.Ty) → Option (M.Val τ)
  | .tuple .nil => some ()
  | _ => none

/-- **The commitment**: the module of a hash tree over this hash, a leaf that a table or a hash
log does not give being `0`. -/
noncomputable abbrev S : Commitment M :=
  treeCommitment M model config 0 (fun _ => openedOf) ackOf

/-- The leaf of a table at a position, a leaf that the table does not give being `0`. -/
def leafAt (table : List Digest) : Fin 4 → Digest
  | 0 => table.headD 0
  | 1 => table.tail.headD 0
  | 2 => table.tail.tail.headD 0
  | 3 => table.tail.tail.tail.headD 0

/-- **An opening of one leaf agrees with a table** exactly when the table's leaf at the position
is the opening's. -/
theorem selected_openingAt (root : Digest) (p : Fin 4) (leaf lower upper : Digest)
    (table : List Digest) :
    selectedValues (leavesOfList 0 four table).1
        (openingAt root p leaf lower upper).batch.selector =
      (openingAt root p leaf lower upper).batch.values ↔ leafAt table p = leaf := by
  fin_cases p <;>
    simp [openingAt, leafAt, leavesOfList, selectedValues]

theorem agrees_openingAt (root : Digest) (p : Fin 4) (leaf lower upper : Digest)
    (table : List Digest) :
    S.agrees (openingAt root p leaf lower upper) table = decide (leafAt table p = leaf) :=
  decide_eq_decide.2 (selected_openingAt root p leaf lower upper table)

theorem root_openingAt (root : Digest) (p : Fin 4) (leaf lower upper : Digest) :
    (openingAt root p leaf lower upper).root = root := by
  fin_cases p <;> rfl

/-- An opening of one leaf asks the hash twice. -/
theorem queryCount_openingAt (root : Digest) (p : Fin 4) (leaf lower upper : Digest) :
    (openingAt root p leaf lower upper).batch.proof.queryCount = 2 := by
  fin_cases p <;> rfl

theorem names_openingAt (root : Digest) (p : Fin 4) (leaf lower upper : Digest) :
    S.names (openingAt root p leaf lower upper) = ((), root) := by
  fin_cases p <;> rfl

theorem pos_val (i : Fin 4) : pos i.val = i := by
  simp [pos]

/-! ## How tokens stand -/

abbrev Ins : Type := Digest
/-- The written statement: the root and the table beside it. Every written statement is in the
image of `beside`. -/
abbrev InsW : Type := Digest × List Digest

def unpairTy : V.Ty → Option V.Ty
  | .record ⟨7⟩ false (.cons (.nominal .table) (.cons τ .nil)) => some τ
  | _ => none

theorem unpairTy_iff (σ τ : V.Ty) : unpairTy σ = some τ ↔ σ = pairTy τ := by
  constructor
  · intro h
    unfold unpairTy at h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl; rfl

/-- A token is a value of the root's type and of no other: the leaf and the labels of a path
have the type of a plain hash value. -/
def configOf (τ : V.Ty) : Option Unit := if τ = rootTy then some () else none

def digestOf : (τ : V.Ty) → M.Val τ → Digest
  | .nominal .root, d => d
  | _, _ => 0

noncomputable def I : S.Tokens Ins InsW where
  config := configOf
  digest := digestOf
  pair := pairTy
  split _ y := (y.1, y.2.1)
  mkPair _ t x := (t, x, ())
  split_mkPair _ _ _ := rfl
  valid_mkPair _ _ _ h := ⟨trivial, h, trivial⟩
  valid_split _ _ h := h.2.1
  unpair := unpairTy
  unpair_iff := unpairTy_iff
  inputs ins := [((), ins)]
  forget := Prod.fst
  first w := [(((), w.1), w.2)]
  beside ins tables := (ins, tables ((), ins))
  forget_beside _ _ := rfl
  first_beside _ _ := rfl
  beside_inputs ins _ _ h := congrArg (Prod.mk ins) (h _ (List.mem_singleton_self _))

/-! ## The reader -/

def at1 : Occurrence := ⟨[], ⟨1⟩⟩
def at2 : Occurrence := ⟨[], ⟨2⟩⟩
def at3 : Occurrence := ⟨[], ⟨3⟩⟩
def at4 : Occurrence := ⟨[], ⟨4⟩⟩
def service : Key := ⟨0⟩

abbrev coinOp : ROp M := .own (.coin ()) [1] at1 [] .nil coinTy
abbrev pathOp : ROp M := .get .message 1 at2 pathTy
abbrev checkOp (d : Digest) (c : ℕ) (m : M.Val pathTy) : ROp M :=
  .own (.request service) [] at3 checkIns (.cons (d : M.Val rootTy) (.cons c (.cons m .nil))) unitTy

abbrev guard (leaf : Digest) : Program M Unit :=
  if leaf = 1 then .done () else .halt (.declared .reject at4)

/-- **The reader**: hear a position, get a leaf with its path, check the input token there,
return when the leaf is `1`. -/
abbrev reader (d : Ins) : Program M Unit :=
  .call coinOp fun c => .call pathOp fun m => .call (checkOp d c m) fun _ => guard (leafOf m)

/-! ## The written verifier, unfolded -/

abbrev wGuard (w : InsW) (c : ℕ) (m : M.Val pathTy) : Program M Unit :=
  if leafAt w.2 (pos c) = leafOf m then guard (leafOf m) else .halt (.declared .reject at3)

abbrev wStage2 (w : InsW) (c : ℕ) : Program M Unit := .call pathOp fun m => wGuard w c m

abbrev writtenU (w : InsW) : Program M Unit := .call coinOp fun c => wStage2 w c

theorem config_path : I.config pathTy = none := rfl
theorem config_value : I.config valueTy = none := rfl
theorem opened_check (d : Digest) (c : ℕ) (m : M.Val pathTy) :
    openedOf checkIns (.cons (d : M.Val rootTy) (.cons c (.cons m .nil))) =
      some (openingAt d (pos c) (leafOf m) (lowerOf m) (upperOf m)) :=
  rfl
theorem ack_unit : ackOf unitTy = some () := rfl
theorem first_eq (w : InsW) : I.first w = [(((), w.1), w.2)] := rfl
theorem forget_eq (w : InsW) : I.forget w = w.1 := rfl

theorem written_eq (w : InsW) : S.written I reader w = writtenU w := by
  obtain ⟨d, t⟩ := w
  unfold CommitmentTables.written writtenU
  simp only [Channel.run, Process.bind, Process.map, CommitmentTables.idealService, config_path,
    first_eq, forget_eq, opened_check, ack_unit]
  congr 1; funext c; congr 1; funext m
  simp only [CommitmentTables.Kept.table, root_openingAt, List.find?_cons, decide_true,
    Option.map_some, selected_openingAt]
  by_cases ha : leafAt t (pos c) = leafOf m <;> simp only [ha, wGuard, ↓reduceIte] <;>
    by_cases one : leafOf m = 1 <;>
    simp [Process.bind, Channel.run, Process.map, one, guard]

theorem written_funext : S.written I reader = writtenU := funext written_eq

/-! ## The relation, the laws, the decoding -/

/-- Rejected: at most one leaf of the table beside the root is `1`. -/
def bad (w : InsW) : Prop := ∃ p : Fin 4, ∀ i, leafAt w.2 i = 1 → i = p
def valid : InsW → Prop := fun _ => True
def lost : InsW → Unit → Prop := fun _ _ => False

/-- The sampler of the law: a uniform position below `n + 1` at `fin (n + 1)`. -/
noncomputable def draws : LawDraws M
  | _, [], _, .fin (n + 1) => some ((fun i : Fin (n + 1) => (i.val : ℕ)) <$> ($ᵗ (Fin (n + 1))))
  | _, _, _, _ => none

/-- The decoding: one code of `Fin 4`, read as its number, at every type `fin n`. -/
def dec : Decoding M (Fin 4) where
  reader _ _ τ := match τ with
    | .fin _ => .read fun c => .done c.val
    | _ => .stop
  reach _ := 1
  within _ _ τ := by
    cases τ <;> first | exact .stop 1 | exact .read 0 _ fun c => .done 0 _

/-- An event that holds at one position at most has probability a quarter at most. -/
theorem position_le (p : Fin 4) (E : ℕ → Prop) (only : ∀ i : Fin 4, E i.val → i = p) :
    Pr{let v ← (fun i : Fin 4 => (i.val : ℕ)) <$> ($ᵗ (Fin 4))}[E v] ≤ 1 / 4 := by
  rw [prEvent_map]
  refine (prEvent_mono _ _ _ fun i hit => congrArg Fin.val (only i hit)).trans ?_
  refine (SampleableType.prEvent_uniformSample_apply_eq_le Fin.val_injective p.val).trans
    (le_of_eq ?_)
  simp

/-! ## The judgment of the written verifier (round by round) -/

inductive Doomed : InsW → Program M Unit → Prop
  | start (w : InsW) (rej : bad w) : Doomed w (writtenU w)
  | heard (w : InsW) (c : ℕ) (miss : leafAt w.2 (pos c) ≠ 1) : Doomed w (wStage2 w c)
  | halted (w : InsW) (why : Stop) : Doomed w (.halt why)

theorem wGuard_doomed (w : InsW) (c : ℕ) (m : M.Val pathTy) (miss : leafAt w.2 (pos c) ≠ 1) :
    Doomed w (wGuard w c m) := by
  by_cases ha : leafAt w.2 (pos c) = leafOf m
  · have other : ¬ leafOf m = 1 := fun one => miss (ha.trans one)
    simp only [wGuard, ha, ite_true, guard, other, ite_false]
    exact .halted _ _
  · simp only [wGuard, ha, ite_false]
    exact .halted _ _

noncomputable def judgmentU :
    RoundByRound M writtenU draws bad lost (fun _ => 1 / 4) (fun _ => 0) where
  doomed := Doomed
  start w rej := .start w rej
  kept w op k d coin reply _ := by
    cases d with
    | start => simp [isCoin] at coin
    | heard c miss => exact wGuard_doomed w c reply miss
  coin w law hearers at_ operands payload τ k d := by
    cases d with
    | start rej =>
        refine ⟨_, rfl, ?_⟩
        simp only [List.cons_ne_nil, ite_false]
        obtain ⟨p, only⟩ := rej
        refine position_le p _ fun i escaped => ?_
        by_contra differ
        apply escaped
        refine .heard w i.val fun hit => differ ?_
        rw [pos_val] at hit
        exact only i hit
  ended w out d := by cases d

noncomputable def judgment :
    RoundByRound M (S.written I reader) draws bad lost (fun _ => 1 / 4) (fun _ => 0) :=
  written_funext ▸ judgmentU

theorem ratio :
    (letI := SampleableType.ofFintype (Fin 4);
      HeardRatio dec draws (fun _ => 0) (S.written I reader)) := by
  rw [written_funext]
  intro w law hearers at_ operands payload τ someone asks
  cases asks with
  | here _ =>
      refine ⟨_, rfl, fun value => ?_⟩
      simp [dec, Reader.sample]
  | later _ _ c rest =>
      cases rest with
      | later _ _ m rest =>
          by_cases ha : leafAt w.2 (pos c) = leafOf m <;>
            simp only [wGuard, ha, ↓reduceIte] at rest <;>
            by_cases one : leafOf m = 1 <;>
            (try simp only [guard, one, ↓reduceIte] at rest) <;> cases rest

theorem heardAtMost (w : InsW) : HeardAtMost 1 (S.written I reader w) := by
  rw [written_eq]
  refine .counted 0 _ rfl _ fun c => .other 0 _ rfl _ fun m => ?_
  by_cases ha : leafAt w.2 (pos c) = leafOf m <;> simp only [wGuard, ha, ↓reduceIte] <;>
    by_cases one : leafOf m = 1 <;> (try simp only [guard, one, ↓reduceIte]) <;>
    first | exact .done .. | exact .halt ..

theorem unheard (w : InsW) : UnheardWithin (fun _ => (0 : ℝ≥0∞)) 0 (S.written I reader w) := by
  rw [written_eq]
  refine .other _ rfl _ fun c => .other _ rfl _ fun m => ?_
  by_cases ha : leafAt w.2 (pos c) = leafOf m <;> simp only [wGuard, ha, ↓reduceIte] <;>
    by_cases one : leafOf m = 1 <;> (try simp only [guard, one, ↓reduceIte]) <;>
    first | exact .done .. | exact .halt ..

theorem uniform : UniformLaws draws := by
  intro law operands payload τ draw drawn
  unfold draws at drawn
  split at drawn
  next n => exact ⟨Fin (n + 1), inferInstance, _, (Option.some.inj drawn).symm⟩
  · cases drawn

/-! ## The committed side -/

noncomputable def T : KeyedTable M Ins dec where
  Key := Ins × List (Shape M) × Site
  key ins view s := (ins, view.map Seen.shape, s)
  site key := key.2.2
  site_key _ _ _ := rfl

theorem T_determines : T.Determines := by
  intro ins ins' view view' s s' h
  simp only [T, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

def messagesOfShapes : List (Shape M) → List (Site × (τ : V.Ty) × M.Val τ)
  | [] => []
  | .message site τ x :: rest => (site, ⟨τ, x⟩) :: messagesOfShapes rest
  | .coin _ :: rest => messagesOfShapes rest

theorem messagesOf_eq (view : List (Seen M (Fin 4))) :
    messagesOf M view = messagesOfShapes (view.map Seen.shape) := by
  induction view with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [messagesOf, messagesOfShapes, Seen.shape, ih]

noncomputable def tokensOfKey (key : T.Key) : List (S.Cfg × S.Digest) :=
  I.inputs key.1 ++ (messagesOfShapes key.2.1).filterMap fun e =>
    (I.config e.2.1).map fun cfg => (cfg, I.digest e.2.1 e.2.2)

/-- The checkpoints: at a key, its tokens, or none past the bound `1 + 0`. -/
noncomputable def holds (key : T.Key) : List (S.Cfg × S.Digest) :=
  if (tokensOfKey key).length ≤ 1 + 0 then tokensOfKey key else []

theorem holds_key (ins : Ins) (view : List (Seen M (Fin 4))) (s : Site) :
    holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ 1 + 0 then tokensOf I ins view else [] := by
  simp only [holds, tokensOfKey, tokensOf, messagesOf_eq]
  rfl

theorem holds_length (key : T.Key) : (holds key).length ≤ 1 + 0 := by
  unfold holds
  split
  · assumption
  · simp

theorem inputs_length (ins : Ins) : (I.inputs ins).length ≤ 1 := by simp [I]

/-- The reader gets no token: its one message is a leaf with its path. -/
theorem sent_zero (ins : Ins) : CountedAtMost (I.isToken) 0 (reader ins) :=
  .other 0 _ rfl _ fun c => .other 0 _ rfl _ fun m => .other 0 _ rfl _ fun _ => by
    by_cases one : leafOf m = 1 <;> simp only [guard, one, ↓reduceIte] <;>
      first | exact .done .. | exact .halt ..

theorem no_pair (ins : Ins) : CountedAtMost (I.isPair) 0 (reader ins) :=
  .other 0 _ rfl _ fun c => .other 0 _ rfl _ fun m => .other 0 _ rfl _ fun _ => by
    by_cases one : leafOf m = 1 <;> simp only [guard, one, ↓reduceIte] <;>
      first | exact .done .. | exact .halt ..

theorem checks_known (ins : Ins) : I.ChecksKnown (I.inputs ins) (reader ins) := by
  refine .call _ _ _ (fun _ h => by simp [CommitmentTables.checkOf] at h) fun c => ?_
  refine .call _ _ _ (fun _ h => by simp [CommitmentTables.checkOf] at h) fun m => ?_
  refine .call _ _ _ (fun opening h => ?_) fun _ => ?_
  · have e : S.checkOf (checkOp ins c m) =
        (some (openingAt ins (pos c) (leafOf m) (lowerOf m) (upperOf m)) : Option S.Opening) :=
      rfl
    rw [e] at h
    cases h
    rw [names_openingAt]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
  · by_cases one : leafOf m = 1 <;> simp only [guard, one, ↓reduceIte] <;> constructor

theorem requests_one (ins : Ins) : CountedAtMost isRequest 1 (reader ins) :=
  .other 1 _ rfl _ fun c => .other 1 _ rfl _ fun m => .counted 0 _ rfl _ fun _ => by
    by_cases one : leafOf m = 1 <;> simp only [guard, one, ↓reduceIte] <;>
      first | exact .done .. | exact .halt ..

/-- A check that a request of a reader can be asks the hash at most twice: it opens one leaf. -/
theorem check_twice (service : Key) (operands : List V.Ty) (payload : HList M.Val operands)
    (opening : S.Opening) (isOpening : S.opened service operands payload = some opening) :
    IsTotalQueryBound (S.check opening) 2 := by
  have two : opening.batch.proof.queryCount = 2 := by
    change openedOf operands payload = some opening at isOpening
    unfold openedOf at isOpening
    split at isOpening
    · split at isOpening
      cases isOpening
      exact queryCount_openingAt ..
    · cases isOpening
  exact two ▸ MerkleTreeBatchExtractability.verifyOpening_isTotalQueryBound model _ _ _

theorem hash_bound (ins : Ins) (messages : List ((τ : V.Ty) × M.Val τ)) :
    IsQueryBoundP (committedRun T S draws reader ins messages) (isHashQuery ·) 2 :=
  committedRun_hashBound T S draws reader 1 2 check_twice ins (requests_one ins) messages

/-- **The module's extraction bound**, the library's: `C` checkpoints of at most seven nodes,
`Qh` queries of the adversary and `Qh` of the verifier, over `2 ^ 128` answers. -/
theorem extracts : S.Extracts fun C Qh =>
    (multiCheckpointROMErrorNumerator (C * 7) C Qh Qh : ℝ≥0∞) * (Nat.card Digest : ℝ≥0∞)⁻¹ :=
  treeCommitment_extracts model config 0 (fun _ => openedOf) ackOf 7 nodes

/-- **The instance meets every hypothesis of `committed_of_roundByRound`**: the committed
reader's soundness with `(Q + 1) / 4` and the tree's extraction bound at `Q + 1` checkpoints
and `Qh + 2` hash queries, the written part from the round-by-round judgment. -/
theorem sound :
    CommittedSound T S draws holds I.beside reader valid bad lost
      fun Q Qh => ((Q + 1 : ℕ) * (1 / 4 : ℝ≥0∞) + 0) +
        (fun C Qh => (multiCheckpointROMErrorNumerator (C * 7) C Qh Qh : ℝ≥0∞) *
          (Nat.card Digest : ℝ≥0∞)⁻¹) ((Q + 1) * (1 + 0)) (Qh + 2) :=
  committed_of_roundByRound S dec T draws I holds reader valid bad lost _ 1 0 2
    (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0) (1 / 4) 0 1 T_determines inputs_length sent_zero
    no_pair checks_known holds_key holds_length hash_bound judgment ratio (fun _ => by simp)
    heardAtMost unheard uniform extracts

/-! ## The conclusion is not empty -/

/-- The root of the statement. -/
def one : Digest := 3

/-- The hash queries of an adversary that hashes the leaves `1` and `0` to `2`, then `2` and
`0` to the root. The label `0` of the other half is hashed from nothing. -/
def hashedTree : List (Query × Digest) := [((1, 0), 2), ((2, 0), one)]

/-- The record of that adversary: the root is marked after its two queries. -/
def record : Record S := ⟨hashedTree, [(((), one), hashedTree)]⟩

/-- The check of the first leaf's opening: two hash queries along the path. -/
theorem check_first (root leaf lower upper : Digest) :
    S.check (openingAt root 0 leaf lower upper) =
      (liftM ((Query →ₒ Digest).query (leaf, lower)) >>= fun inner =>
        liftM ((Query →ₒ Digest).query (inner, upper)) >>= fun top => pure (top == root)) := by
  rfl

/-- **The extraction at that record**: the leaf `1` at the first position, and `0` elsewhere,
the two leaves of the other half being filled. -/
theorem extraction_record : record.extraction ((), one) = [1, 0, 0, 0] := by
  decide

/-- The prover's message: the first leaf `1`, with the labels `0` and `0` of its path. -/
def firstPath : M.Val pathTy := ((1 : Digest), (0 : Digest), (0 : Digest), ())

theorem support_call {ι : Type} {spec : OracleSpec ι}
    (h : QueryImpl (specOf (RSig M)) (GameM spec M (Fin 4))) {α : Type} (op : ROp M)
    (k : (RSig M).Reply op → Program M α) (s : Feed M (Fin 4)) (reply : (RSig M).Reply op)
    (s' : Feed M (Fin 4)) (hmem : some (reply, s') ∈ support (((h op).run s).run))
    (y : Option ((α ⊕ Stop) × Feed M (Fin 4)))
    (hy : y ∈ support (((simulateQ h (embed (k reply))).run s').run)) :
    y ∈ support (((simulateQ h (embed (.call op k))).run s).run) := by
  have step : simulateQ h (OracleComp.queryBind (spec := specOf (RSig M)) op
      fun reply => embed (k reply)) = h op >>= fun reply => simulateQ h (embed (k reply)) := rfl
  rw [embed, step, StateT.run_bind, OptionT.run_bind]
  simp only [Option.elimM, mem_support_bind_iff]
  exact ⟨some (reply, s'), hmem, by simpa using hy⟩

/-- The committed game's handler for the statement `one`. -/
noncomputable def H : QueryImpl (specOf (RSig M)) (GameM (cspec T S) M (Fin 4)) :=
  ⟨fun op s => OptionT.mk (committedStep T S draws one op s)⟩

/-- The step of the check at the first position: the module's check over the hash. -/
theorem step_check (s : Feed M (Fin 4)) :
    committedStep T S draws one (checkOp one 0 firstPath) s =
      hashed T S (S.check (openingAt one 0 1 0 0)) >>= fun ok =>
        pure (if ok then some ((), s) else none) :=
  rfl

theorem hashed_check_first :
    hashed T S (S.check (openingAt one 0 1 0 0)) =
      (liftM ((cspec T S).query (.inr (.inr ((1 : Digest), (0 : Digest))))) >>=
        fun (inner : Digest) =>
          liftM ((cspec T S).query (.inr (.inr (inner, (0 : Digest))))) >>=
            fun (top : Digest) => pure (top == one) : OracleComp (cspec T S) Bool) := by
  rw [check_first]
  simp [hashed]

/-- **The committed reader returns** on the statement `one`, at the coin `0` and the first
leaf `1`, where the hash answers the two queries of the path with `2` and the root. -/
theorem committed_returns :
    some (Sum.inl ()) ∈ support (committedRun T S draws reader one [⟨pathTy, firstPath⟩]) := by
  show some (Sum.inl ()) ∈ support ((fun r => r.map (·.1)) <$>
    ((simulateQ H (embed (reader one))).run ⟨[⟨pathTy, firstPath⟩], [], 0⟩).run)
  rw [support_map]
  refine ⟨some (Sum.inl (), ⟨[], [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)],
    .message at2.site pathTy firstPath], 0⟩), ?_, rfl⟩
  refine support_call H coinOp _ _ (0 : ℕ) ⟨[⟨pathTy, firstPath⟩],
    [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)]], 0⟩ ?_ _ ?_
  · show _ ∈ support (committedStep T S draws one coinOp _)
    simp only [committedStep, step, codesAt, committedArms]
    rw [mem_support_bind_iff]
    refine ⟨[(0 : Fin 4)], ?_, ?_⟩
    · split_ifs with h0
      · exact absurd h0 Nat.one_ne_zero
      · rw [support_map]
        exact ⟨fun _ => (0 : Fin 4), mem_support_query (spec := cspec T S) _ _, rfl⟩
    · exact (mem_support_pure_iff _ _).2 rfl
  refine support_call H pathOp _ _ firstPath ⟨[], [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)],
    .message at2.site pathTy firstPath], 0⟩ ?_ _ ?_
  · have e : (StateT.run (H pathOp) ⟨[⟨pathTy, firstPath⟩],
        [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)]], 0⟩).run =
          committedStep T S draws one pathOp ⟨[⟨pathTy, firstPath⟩],
            [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)]], 0⟩ := rfl
    rw [e]
    simp only [committedStep, step]
    rw [dite_eq_left trivial, ite_eq_left (show M.Valid pathTy firstPath from
      ⟨trivial, trivial, trivial, trivial⟩)]
    exact (mem_support_pure_iff _ _).2 rfl
  refine support_call H (checkOp one 0 firstPath) _ _ () ⟨[],
    [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)], .message at2.site pathTy firstPath], 0⟩ ?_ _ ?_
  · show _ ∈ support (committedStep T S draws one (checkOp one 0 firstPath) _)
    rw [step_check, mem_support_bind_iff]
    refine ⟨true, ?_, (mem_support_pure_iff _ _).2 rfl⟩
    rw [hashed_check_first]
    refine (mem_support_bind_iff ..).2
      ⟨(2 : Digest), mem_support_query (spec := cspec T S) _ _, ?_⟩
    exact (mem_support_bind_iff ..).2 ⟨one, mem_support_query (spec := cspec T S) _ _,
      (mem_support_pure_iff _ _).2 (by simp)⟩
  · exact (mem_support_pure_iff _ _).2 rfl

/-- **The event of the committed game holds** on the statement `one` where the reader returns
(above) and the record is that of an adversary who hashed a tree with the leaf `1` at the first
position only: the extraction is that tree's leaves, and the relation rejects them. -/
theorem wins_on_return :
    CommittedWins I.beside valid bad lost (one, record.extraction, some (Sum.inl ())) := by
  refine ⟨trivial, ⟨0, fun i hit => ?_⟩, (), rfl, id⟩
  have table : (I.beside one record.extraction).2 = [1, 0, 0, 0] := extraction_record
  rw [table] at hit
  revert hit
  fin_cases i <;> decide

/-- **The bound is below one** for an adversary that asks the table at most twice and the hash
at most `2 ^ 60` times. -/
theorem bound_below_one (Qh : ℕ) (few : Qh ≤ 2 ^ 60) :
    ((2 + 1 : ℕ) * (1 / 4 : ℝ≥0∞) + 0) +
      (multiCheckpointROMErrorNumerator ((2 + 1) * (1 + 0) * 7) ((2 + 1) * (1 + 0)) (Qh + 2)
        (Qh + 2) : ℝ≥0∞) * (Nat.card Digest : ℝ≥0∞)⁻¹ < 1 := by
  have numerator : multiCheckpointROMErrorNumerator ((2 + 1) * (1 + 0) * 7) ((2 + 1) * (1 + 0))
      (Qh + 2) (Qh + 2) ≤ 2 ^ 123 := by
    refine (multiCheckpointROMErrorNumerator_le_quadratic _ _ _ _).trans ?_
    have small : Qh + 2 ≤ 2 ^ 61 := by omega
    have square := Nat.mul_le_mul small small
    omega
  have card : (Nat.card Digest : ℝ≥0∞) = 2 ^ 128 := by simp; norm_num
  have cast : (multiCheckpointROMErrorNumerator ((2 + 1) * (1 + 0) * 7) ((2 + 1) * (1 + 0))
      (Qh + 2) (Qh + 2) : ℝ≥0∞) ≤ 2 ^ 123 := by exact_mod_cast numerator
  rw [card]
  refine lt_of_le_of_lt (add_le_add_right (mul_le_mul_left cast _) _) ?_
  have finite : (((2 + 1 : ℕ) : ℝ≥0∞) * (1 / 4) + 0 + 2 ^ 123 * (2 ^ 128)⁻¹) ≠ ⊤ := by
    simp [ENNReal.mul_eq_top]
  rw [← ENNReal.toReal_lt_toReal finite ENNReal.one_ne_top]
  simp [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top]
  norm_num

end ZkcFormalTests.Tree
