import ZkcFormal.Committed

/-!
The theorem of `committed` at an instance with a coin and a hash that meets all of its
hypotheses together.

The reader has one input token (a table of four bits, as its digest), hears one coin (a
position below four), gets one row (a bit) from the prover, checks an opening of the input token
at the coin's position with that row, and returns when the row is `true`. The relation rejects a
table with at most one `true` row. The written verifier's soundness comes from its
round-by-round judgment through the transfer (`committed_of_roundByRound`), not by hand. The
token is its own table, so the module's extraction error is zero: what the instance tests is
that the hypotheses hold together with a coin, and that the committed game's event is reachable
(`committed_returns`, `wins_on_return`).
-/


namespace ZkcFormalTests.Committed
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess ZkcFormal.Transfer
  ZkcFormal.Committed
open scoped ENNReal

/-! ## Vocabulary and model: one nominal type (a table of four bits), one law -/

abbrev Tab : Type := Fin 4 → Bool

def V : Vocabulary where
  TypeKey := Unit
  RowKey := Empty
  LawKey := Unit
  row _ := none
  law _ := some ⟨[], .fin 4⟩
  literal _ _ := false
  decided key := nomatch key

def carriers : Carriers V := ⟨fun _ => Tab, fun _ _ => True, fun _ _ => none⟩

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

abbrev tokTy : V.Ty := .nominal ()
abbrev coinTy : V.Ty := .fin 4
abbrev rowTy : V.Ty := .bool
abbrev unitTy : V.Ty := .tuple .nil

/-- The written stage's pair: a record under a key of its own. -/
abbrev pairKey : Key := ⟨7⟩
def pairTy (τ : V.Ty) : V.Ty := .record pairKey false (.cons tokTy (.cons τ .nil))

/-! ## The commitment -/

/-- An opening: the digest, the position and the claimed row. -/
abbrev Opening : Type := Tab × ℕ × Bool

def rowAt (t : Tab) (pos : ℕ) : Option Bool := if h : pos < 4 then some (t ⟨pos, h⟩) else none

def agreesB (o : Opening) (t : Tab) : Bool := rowAt t o.2.1 == some o.2.2

abbrev checkIns : List V.Ty := [tokTy, coinTy, rowTy]

def openedOf (ins : List V.Ty) (payload : HList M.Val ins) : Option Opening :=
  if h : ins = checkIns then
    match (h ▸ payload : HList M.Val checkIns) with
    | .cons d (.cons c (.cons r .nil)) => some (d, c, r)
  else none

def ackOf : (τ : V.Ty) → Option (M.Val τ)
  | .tuple .nil => some ()
  | _ => none

noncomputable instance : SampleableType Bool := SampleableType.ofFintype Bool

/-- The hash query of a check. -/
def ask : OracleComp (Unit →ₒ Bool) Bool := (Unit →ₒ Bool).query ()

/-- The commitment: the token is the table, and a check asks the hash once. -/
noncomputable def S : Commitment M where
  Query := Unit
  Reply := Bool
  decQuery := inferInstance
  sampleReply := inferInstance
  Cfg := Unit
  Digest := Tab
  decCfg := inferInstance
  decDigest := inferInstance
  Table := Tab
  decTable := inferInstance
  Opening := Opening
  names o := ((), o.1)
  agrees o t := agreesB o t
  check o := do
    let _ ← ask
    pure (agreesB o o.1)
  extract _ _ d := d
  opened _ ins payload := openedOf ins payload
  ack := ackOf

/-! ## How tokens stand -/

abbrev Ins : Type := Tab
/-- The written statement: the digest and the table beside it. Every written statement is in
the image of `beside`. -/
abbrev InsW : Type := Tab × Tab

def unpairTy : V.Ty → Option V.Ty
  | .record ⟨7⟩ false (.cons (.nominal ()) (.cons τ .nil)) => some τ
  | _ => none

theorem unpairTy_iff (σ τ : V.Ty) : unpairTy σ = some τ ↔ σ = pairTy τ := by
  constructor
  · intro h
    unfold unpairTy at h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl; rfl

def configOf (τ : V.Ty) : Option Unit := if τ = tokTy then some () else none

def digestOf : (τ : V.Ty) → M.Val τ → Tab
  | .nominal (), d => d
  | _, _ => fun _ => false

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
abbrev rowOp : ROp M := .get .message 1 at2 rowTy
abbrev checkOp (d : Tab) (c : ℕ) (r : Bool) : ROp M :=
  .own (.request service) [] at3 checkIns (.cons (d : M.Val tokTy) (.cons c (.cons r .nil))) unitTy

abbrev guard (r : Bool) : Program M Unit := if r then .done () else .halt (.declared .reject at4)

/-- **The reader**: hear a position, get a row, check the input token there, return on `true`. -/
abbrev reader (d : Ins) : Program M Unit :=
  .call coinOp fun c => .call rowOp fun r => .call (checkOp d c r) fun _ => guard r

/-! ## The written verifier, unfolded -/

abbrev wGuard (w : InsW) (c : ℕ) (r : Bool) : Program M Unit :=
  if agreesB (w.1, c, r) w.2 then guard r else .halt (.declared .reject at3)

abbrev wStage2 (w : InsW) (c : ℕ) : Program M Unit := .call rowOp fun r => wGuard w c r

abbrev writtenU (w : InsW) : Program M Unit := .call coinOp fun c => wStage2 w c

theorem config_row : I.config rowTy = none := rfl
theorem opened_check (d : Tab) (c : ℕ) (r : Bool) :
    S.opened service checkIns (.cons (d : M.Val tokTy) (.cons c (.cons r .nil))) = some (d, c, r) :=
  rfl
theorem ack_unit : S.ack unitTy = some () := rfl
theorem first_eq (w : InsW) : I.first w = [(((), w.1), w.2)] := rfl
theorem forget_eq (w : InsW) : I.forget w = w.1 := rfl
theorem table_first (d t : Tab) (c : ℕ) (r : Bool) :
    CommitmentTables.Kept.table (S := S.toCommitmentTables) [(((), d), t)] (S.names (d, c, r)) = some t := by
  simp [CommitmentTables.Kept.table, S]
theorem agrees_eq (o : Opening) (t : Tab) : S.agrees o t = agreesB o t := rfl

theorem written_eq (w : InsW) : S.written I reader w = writtenU w := by
  obtain ⟨d, t⟩ := w
  unfold CommitmentTables.written writtenU
  simp only [Channel.run, Process.bind, Process.map, CommitmentTables.idealService, config_row,
    first_eq, forget_eq, opened_check, ack_unit]
  congr 1; funext c; congr 1; funext r
  simp only [CommitmentTables.Kept.table, S, List.find?_cons, decide_true, Option.map_some]
  by_cases ha : agreesB (d, c, r) t = true <;> simp only [ha, ite_true, ite_false,
    Bool.false_eq_true] <;> cases r <;>
    simp [Process.bind, Channel.run, Process.map, ha, guard, wGuard]

theorem written_funext : S.written I reader = writtenU := funext written_eq

/-! ## The relation, the laws, the decoding -/

/-- Rejected: at most one row of the table beside the digest is `true`. -/
def bad (w : InsW) : Prop := ∃ p : Fin 4, ∀ i, w.2 i = true → i = p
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

theorem position_eq_le (x : ℕ) :
    Pr{let v ← (fun i : Fin 4 => (i.val : ℕ)) <$> ($ᵗ (Fin 4))}[v = x] ≤ 1 / 4 := by
  rw [prEvent_map]
  refine (SampleableType.prEvent_uniformSample_apply_eq_le Fin.val_injective x).trans (le_of_eq ?_)
  simp

/-! ## The judgment of the written verifier (round by round) -/

inductive Doomed : InsW → Program M Unit → Prop
  | start (w : InsW) (rej : bad w) : Doomed w (writtenU w)
  | heard (w : InsW) (c : ℕ) (miss : rowAt w.2 c ≠ some true) : Doomed w (wStage2 w c)
  | halted (w : InsW) (why : Stop) : Doomed w (.halt why)

theorem wGuard_doomed (w : InsW) (c : ℕ) (r : Bool) (miss : rowAt w.2 c ≠ some true) :
    Doomed w (wGuard w c r) := by
  by_cases ha : agreesB (w.1, c, r) w.2 = true
  · have e : rowAt w.2 c = some r := by simpa [agreesB] using ha
    cases r
    · simp only [wGuard, ha, ite_true, guard]; exact .halted _ _
    · exact absurd e miss
  · simp only [wGuard, ha]; exact .halted _ _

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
        refine le_trans (prEvent_mono _ _ _ fun c escaped => ?_) (position_eq_le p.val)
        by_contra differ
        apply escaped
        refine .heard w c fun hit => differ ?_
        unfold rowAt at hit
        split at hit
        · rename_i lt
          have := only ⟨c, lt⟩ (Option.some.inj hit)
          exact congrArg Fin.val this
        · cases hit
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
      | later _ _ r rest =>
          by_cases ha : agreesB (w.1, c, r) w.2 = true <;>
            simp only [wGuard, guard, ha, ite_true, ite_false, Bool.false_eq_true] at rest <;>
            (try split at rest) <;> cases rest

theorem heardAtMost (w : InsW) : HeardAtMost 1 (S.written I reader w) := by
  rw [written_eq]
  refine .counted 0 _ rfl _ fun c => .other 0 _ rfl _ fun r => ?_
  by_cases ha : agreesB (w.1, c, r) w.2 = true <;>
    simp only [wGuard, guard, ha, ite_true, ite_false, Bool.false_eq_true] <;>
    (try split) <;> first | exact .done .. | exact .halt ..

theorem unheard (w : InsW) : UnheardWithin (fun _ => (0 : ℝ≥0∞)) 0 (S.written I reader w) := by
  rw [written_eq]
  refine .other _ rfl _ fun c => .other _ rfl _ fun r => ?_
  by_cases ha : agreesB (w.1, c, r) w.2 = true <;>
    simp only [wGuard, guard, ha, ite_true, ite_false, Bool.false_eq_true] <;>
    (try split) <;> first | exact .done .. | exact .halt ..

theorem uniform : UniformLaws draws := by
  intro law operands payload τ draw drawn
  unfold draws at drawn
  split at drawn
  next n => exact ⟨Fin (n + 1), inferInstance, _, (Option.some.inj drawn).symm⟩
  · cases drawn

/-- **The written hypothesis of `CommitStep`, from the round-by-round judgment**, for every
table whose key determines its view: `εw Q = (Q + 1) / 4`. -/
theorem written_sound : ∀ Tw : KeyedTable M InsW dec, Tw.Determines →
    Sound Tw draws (S.written I reader) valid bad lost
      (fun Q => (Q + 1 : ℕ) * (1 / 4) + 0) :=
  written_of_roundByRound S dec draws I reader valid bad lost (fun _ => 1 / 4) (fun _ => 0)
    (fun _ => 0) (1 / 4) 0 1 judgment ratio (fun _ => by simp) heardAtMost unheard uniform

end ZkcFormalTests.Committed

/-! ## The committed side -/

namespace ZkcFormalTests.Committed
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess ZkcFormal.Transfer
  ZkcFormal.Committed
open scoped ENNReal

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

theorem sent_zero (ins : Ins) : CountedAtMost (isToken I) 0 (reader ins) :=
  .other 0 _ rfl _ fun c => .other 0 _ rfl _ fun r => .other 0 _ rfl _ fun _ => by
    cases r <;> first | exact .done .. | exact .halt ..

theorem no_pair (ins : Ins) : CountedAtMost (isPair I) 0 (reader ins) :=
  .other 0 _ rfl _ fun c => .other 0 _ rfl _ fun r => .other 0 _ rfl _ fun _ => by
    cases r <;> first | exact .done .. | exact .halt ..

theorem checks_known (ins : Ins) : ChecksKnown I (I.inputs ins) (reader ins) := by
  refine .call _ _ _ (fun _ h => by simp [CommitmentTables.checkOf] at h) fun c => ?_
  refine .call _ _ _ (fun _ h => by simp [CommitmentTables.checkOf] at h) fun r => ?_
  refine .call _ _ _ (fun opening h => ?_) fun _ => ?_
  · have e : S.checkOf (checkOp ins c r) = (some (ins, c, r) : Option S.Opening) := rfl
    rw [e] at h
    cases h
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
  · cases r <;> constructor

/-- A request. -/
def isRequest : ROp M → Bool
  | .own (.request _) .. => true
  | _ => false

theorem requests_one (ins : Ins) : CountedAtMost isRequest 1 (reader ins) :=
  .other 1 _ rfl _ fun c => .other 1 _ rfl _ fun r => .counted 0 _ rfl _ fun _ => by
    cases r <;> first | exact .done .. | exact .halt ..

/-- A run of a handler whose step asks at most one query of `P` at a counted effect and none at
another asks at most as many as the counted effects along every path. -/
theorem run_bounded {ι : Type} {spec : OracleSpec ι} (P : ι → Prop) [DecidablePred P]
    (h : QueryImpl (specOf (RSig M)) (GameM spec M (Fin 4))) (counts : ROp M → Bool)
    (hstep : ∀ op s, IsQueryBoundP (((h op).run s).run) P (if counts op then 1 else 0))
    {α : Type} {n : ℕ} {p : Program M α} (hp : CountedAtMost counts n p) (s : Feed M (Fin 4)) :
    IsQueryBoundP (((simulateQ h (embed p)).run s).run) P n := by
  induction hp generalizing s with
  | done n a => simp [embed]
  | halt n w => simp [embed]
  | counted n op is k rest ih =>
      have step : simulateQ h (OracleComp.queryBind (spec := specOf (RSig M)) op
          fun reply => embed (k reply)) = h op >>= fun reply => simulateQ h (embed (k reply)) :=
        rfl
      rw [embed, step, StateT.run_bind, OptionT.run_bind]
      refine isQueryBoundP_bind_le (n := 1) (m := n) ?_ (fun out _ => ?_) (by omega)
      · simpa [is] using hstep op s
      · rcases out with _ | ⟨reply, state⟩
        · simp []
        · simpa [Option.elimM] using ih reply state
  | other n op not k rest ih =>
      have step : simulateQ h (OracleComp.queryBind (spec := specOf (RSig M)) op
          fun reply => embed (k reply)) = h op >>= fun reply => simulateQ h (embed (k reply)) :=
        rfl
      rw [embed, step, StateT.run_bind, OptionT.run_bind]
      refine isQueryBoundP_bind_le (n := 0) (m := n) ?_ (fun out _ => ?_) (by omega)
      · simpa [not] using hstep op s
      · rcases out with _ | ⟨reply, state⟩
        · simp []
        · simpa [Option.elimM] using ih reply state
  | more le _ ih => exact (ih s).mono le

theorem liftComp_noHash {α : Type} (draw : ProbComp α) :
    IsQueryBoundP (liftComp draw (cspec T S)) (isHashQuery ·) 0 := by
  refine IsQueryBoundP.of_imp (p' := fun t => t.isRight) ?_ (isQueryBoundP_liftM_isRight draw)
  intro t ht
  rcases t with _ | _ | _ <;> simp_all [isHashQuery]

theorem hashed_check (o : S.Opening) :
    hashed T S (S.check o) =
      (liftM ((cspec T S).query (.inr (.inr ()))) : OracleComp (cspec T S) Bool) >>=
        fun _ => pure (agreesB o o.1) := rfl

theorem committedStep_hash (ins : Ins) (op : ROp M) (s : Feed M (Fin 4)) :
    IsQueryBoundP (committedStep T S draws ins op s) (isHashQuery ·)
      (if isRequest op then 1 else 0) := by
  cases op with
  | give => simp [committedStep, step]
  | get kind giver at_ τ =>
      simp only [committedStep, step, isRequest]
      split
      · simp
      · split
        · split <;> simp
        · simp
  | own kind hearers at_ operands payload τ =>
      cases kind with
      | coin law =>
          cases hearers with
          | nil =>
              simp only [committedStep, step, isRequest, committedArms]
              simp only [Bool.false_eq_true, ite_false, isQueryBoundP_map_iff]
              split
              · rw [isQueryBoundP_map_iff]; exact liftComp_noHash _
              · simp
          | cons h rest =>
              simp only [committedStep, step, isRequest, committedArms, codesAt]
              simp only [Bool.false_eq_true, ite_false]
              refine isQueryBoundP_bind_zero _ _ ?_ fun codes => ?_
              · split
                · simp
                · rw [isQueryBoundP_map_iff]
                  exact (isQueryBoundP_query_iff (spec := cspec T S) (p := fun x => isHashQuery x = true)
                    (Sum.inr (Sum.inl (T.key ins s.view at_.site))) 0).2 fun h => by cases h
              · split <;> simp
      | request service =>
          simp only [committedStep, isRequest]
          split
          · refine isQueryBoundP_bind_le (n := 1) (m := 0) ?_ (fun _ _ => by simp) (by simp)
            rw [hashed_check]
            refine isQueryBoundP_bind_le (n := 1) (m := 0) ?_ (fun _ _ => by simp) (by simp)
            exact (isQueryBoundP_query_iff (spec := cspec T S) (p := fun x => isHashQuery x = true)
              (Sum.inr (Sum.inr ())) 1).2 fun _ => Nat.one_pos
          · simp
  | hear => simp [committedStep, step]
  | begin => simp [committedStep, step]
  | settle => simp [committedStep, step]

theorem hash_bound (ins : Ins) (messages : List ((τ : V.Ty) × M.Val τ)) :
    IsQueryBoundP (committedRun T S draws reader ins messages) (isHashQuery ·) 1 := by
  rw [committedRun, isQueryBoundP_map_iff]
  exact run_bounded _ ⟨fun op s => OptionT.mk (committedStep T S draws ins op s)⟩ isRequest
    (fun op s => by exact committedStep_hash ins op s) (requests_one ins) _

theorem filterAuxM_effect {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (e : m β) (q : α → Bool) (l acc : List α) :
    ∃ eff : m PUnit, List.filterAuxM (fun a => e >>= fun _ => pure (q a)) l acc =
      eff >>= fun _ => pure ((l.filter q).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => exact ⟨pure PUnit.unit, by simp [List.filterAuxM]⟩
  | cons a rest ih =>
      obtain ⟨eff, h⟩ := ih (cond (q a) (a :: acc) acc)
      refine ⟨e >>= fun _ => eff, ?_⟩
      simp only [List.filterAuxM, bind_assoc, pure_bind, h, List.filter_cons]
      cases q a <;> simp

theorem filterM_effect {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (e : m β) (q : α → Bool) (l : List α) :
    ∃ eff : m PUnit, l.filterM (fun a => e >>= fun _ => pure (q a)) =
      eff >>= fun _ => pure (l.filter q) := by
  obtain ⟨eff, h⟩ := filterAuxM_effect e q l []
  refine ⟨eff, ?_⟩
  unfold List.filterM
  rw [h, bind_assoc]
  simp

/-- Under the logged random oracle, the output of a computation that ends in a constant is
that constant. -/
theorem pr_const {D : Type} [DecidableEq D] {R : D → Type} [∀ d, SampleableType (R d)]
    {α β : Type} (oa : OracleComp (unifSpec + ofFn R) α) (b : β) (E : β → Prop) (hb : ¬ E b) :
    Pr{let z ← randomOracleLoggedRun (oa >>= fun _ => pure b)}[E z.1.1] = 0 := by
  rw [randomOracleLoggedRun_bind]
  simp [randomOracleLoggedRun, hb]

/-- An opening that agrees with its own token. -/
def okO : S.Opening → Bool := fun o => agreesB o o.1

theorem hashedB_check (o : S.Opening) :
    hashedB S (S.check o) =
      (liftM ((bspec S).query (.inr (.inl ()))) : OracleComp (bspec S) Bool) >>=
        fun _ => pure (okO o) := rfl

noncomputable def eff (l : List S.Opening) : OracleComp (bspec S) PUnit :=
  Classical.choose (filterM_effect
    (liftM ((bspec S).query (.inr (.inl ()))) : OracleComp (bspec S) Bool)
    okO l)

theorem eff_spec (l : List S.Opening) :
    l.filterM (fun o => hashedB S (S.check o)) =
      eff l >>= fun _ => pure (l.filter okO) := by
  rw [funext hashedB_check]
  exact Classical.choose_spec (filterM_effect _ _ l)

/-- **The module's extraction bound, at zero**: the token is its table, so an accepted opening
agrees with its extraction. The check's hash query is decorative. -/
theorem extracts : S.Extracts fun _ _ => 0 := by
  intro C Qh computation _ _
  have game : extractionGame S computation =
      ((simulateQ (watchNames S) computation).run ⟨[], []⟩ >>= fun given => eff given.1) >>=
        fun _ => pure false := by
    unfold extractionGame
    rw [bind_assoc]
    refine bind_congr fun given => ?_
    rw [eff_spec]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun _ => ?_
    congr 1
    rw [List.any_eq_false]
    intro o mem
    rw [List.mem_filter] at mem
    have agree : S.agrees o (given.2.extraction (S.names o)) = true := mem.2
    rw [agree]
    simp
  rw [game]
  exact le_of_eq (pr_const _ false (· = true) (by simp))

/-- **The instance meets every hypothesis of `committed_of_roundByRound`**: the committed
reader's soundness with `(Q + 1) / 4`, the written part from the round-by-round judgment. -/
theorem sound :
    CommittedSound T S draws holds I.beside reader valid bad lost
      fun Q Qh => ((Q + 1 : ℕ) * (1 / 4 : ℝ≥0∞) + 0) +
        (fun _ _ => 0 : ℕ → ℕ → ℝ≥0∞) ((Q + 1) * (1 + 0)) (Qh + 1) :=
  committed_of_roundByRound S dec T draws I holds reader valid bad lost (fun _ _ => 0) 1 0 1
    (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0) (1 / 4) 0 1 T_determines inputs_length sent_zero
    no_pair checks_known holds_key holds_length hash_bound judgment ratio (fun _ => by simp)
    heardAtMost unheard uniform extracts

/-! ## The conclusion is not empty -/

/-- A table with one `true` row, at position `0`: rejected. -/
def one : Tab := fun i => decide (i = 0)

theorem one_bad (t : Tab) (ht : t = one) : bad (one, t) :=
  ⟨0, fun i h => by subst ht; simpa [one] using h⟩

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

theorem committed_returns :
    some (Sum.inl ()) ∈ support (committedRun T S draws reader one [⟨rowTy, true⟩]) := by
  show some (Sum.inl ()) ∈ support ((fun r => r.map (·.1)) <$>
    ((simulateQ H (embed (reader one))).run ⟨[⟨rowTy, true⟩], [], 0⟩).run)
  rw [support_map]
  refine ⟨some (Sum.inl (), ⟨[], [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)],
    .message at2.site rowTy true], 0⟩), ?_, rfl⟩
  refine support_call H coinOp _ _ (0 : ℕ) ⟨[⟨rowTy, true⟩],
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
  refine support_call H rowOp _ _ true ⟨[], [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)],
    .message at2.site rowTy true], 0⟩ ?_ _ ?_
  · have e : (StateT.run (H rowOp) ⟨[⟨rowTy, true⟩], [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)]],
        0⟩).run = committedStep T S draws one rowOp ⟨[⟨rowTy, true⟩],
          [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)]], 0⟩ := rfl
    rw [e]
    simp only [committedStep, step]
    rw [dite_eq_left trivial, ite_eq_left (show M.Valid rowTy true from trivial)]
    exact (mem_support_pure_iff _ _).2 rfl
  refine support_call H (checkOp one 0 true) _ _ () ⟨[], [.coin at1.site coinTy (0 : ℕ) [(0 : Fin 4)],
    .message at2.site rowTy true], 0⟩ ?_ _ ?_
  · show _ ∈ support (committedStep T S draws one (checkOp one 0 true) _)
    simp only [committedStep, opened_check, ack_unit]
    rw [mem_support_bind_iff]
    refine ⟨true, ?_, (mem_support_pure_iff _ _).2 rfl⟩
    show true ∈ support ((liftM ((cspec T S).query (.inr (.inr ()))) : OracleComp (cspec T S) Bool) >>=
        fun _ => pure (agreesB (one, 0, true) one))
    rw [mem_support_bind_iff]
    exact ⟨true, mem_support_query (spec := cspec T S) _ _, (mem_support_pure_iff _ _).2 rfl⟩
  · exact (mem_support_pure_iff _ _).2 rfl

/-- **The event of the committed game is reachable**: on the statement `one` (rejected: one
`true` row) the committed reader returns (above), and the event holds whatever the record of
checkpoints, since the token's extraction is its own table. -/
theorem wins_on_return (r : Record S) :
    CommittedWins I.beside valid bad lost (one, r.extraction, some (Sum.inl ())) :=
  ⟨trivial, one_bad _ rfl, (), rfl, id⟩

/-- The bound is below one for an adversary that asks the table at most twice. -/
theorem bound_below_one (Qh : ℕ) :
    (fun Q => (Q + 1 : ℕ) * (1 / 4 : ℝ≥0∞) + 0) 2 +
      (fun _ _ => 0 : ℕ → ℕ → ℝ≥0∞) ((2 + 1) * (1 + 0)) (Qh + 1) < 1 := by
  simp only [add_zero]
  rw [show ((2 + 1 : ℕ) : ℝ≥0∞) = 3 by norm_num, mul_one_div]
  exact (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)

end ZkcFormalTests.Committed

