module

public import Demonstrandum.Bridge.Opening.CheckedDecision

/-!
# The committing speaker

The prover's side of a stage's speaker. The code that commits (`committing`) runs a process
of the line's operations: at a `send` of a kind it commits the payload, sends the commitment and
keeps the opening in a table. The speaker at names (`speakingNames`) says the payload at its
label instead, and the prover that commits (`Opening.Prover.committing`) commits it and keeps
the saved entry.

`committing_speaker` relates the two: said in chunks on the wire (`record`), the code that
commits gives what the speaker at names gives under the prover that commits (`announced`),
with the prover's table held (`heldOf`) and the path written (`wireOf`). The proof goes one
operation at a time (`Paired`, `step`): the operations apart from the interaction take their
fixed answers, a `send` says its chunk, a coin is drawn at the wire, and a `send` of a kind
commits (`next`); the count of the speaker at names is the length of the table throughout.
-/

@[expose] public section

/-! ## Saying individual chunks and evaluating a process on a fixed path -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

/-- How the coins are drawn: at a path of chunks and coins, a value of a coin type, or
none. -/
abbrev Draw (I : Interpretation v) := Path (List UInt8) (CoinTypeOf v) (CoinOf I) →
  (t : CoinTypeOf v) → Option (CoinOf I t)
/-- A path on the wire: chunks heard and coins drawn. -/
abbrev Wire (I : Interpretation v) := Path (List UInt8) (CoinTypeOf v) (CoinOf I)
/-- A path of what the prover says at names: plain chunks, commitments at labels, and
coins. -/
abbrev Story (I : Interpretation v) (g : Grounds) :=
  Path (Heard (List UInt8) OracleLabel (ComOf I g)) (CoinTypeOf v) (CoinOf I)

/-- The `send` operation of a value at a type that `send` admits. -/
def sent {t : GroundTy} (yes : admits v Core.send [] [t] = true) (x : El I.carrier t) :
    Operation I := ⟨Core.send, [], [t], yes, (x,())⟩

/-- Where `send` admits the type, the line's `send` performs the `send` operation of the
value. -/
theorem send_known {t : GroundTy} (yes : admits v Core.send [] [t] = true) (x : El I.carrier t) :
    sendAt I t x = (fun _ => ()) <$> perform (sent (I := I) yes x) := by
  have ok : Operation.ofValues I Core.send.key [] [t] [encode I.carrier t x] =
      .ok (sent (I := I) yes x) := by
    have found : v.operationInScope? Core.send.key = some Core.send := rfl
    unfold Operation.ofValues
    simp only [found, yes, ↓reduceDIte]
    have good := decodeAll_encodeAll I.carrier [t] (x,())
    erw [good]
    rfl
  unfold sendAt
  rw [ok]

/-- The chunk of a `send` of a value is the value written at its type. -/
theorem chunk {t : GroundTy} (profile : Nat) (yes : admits v Core.send [] [t] = true)
    (x : El I.carrier t) : sentChunk I profile (sent yes x) =
      some (writeValue I.formats profile t x) := by
  change (decode I.carrier t (encode I.carrier t x)).map (writeValue I.formats profile t) = _
  rw [decode_encode]
  rfl

/-- A process run on a path: its own operations answered by the fixed answers, its `send`s
said as chunks, its coins drawn; the value and the path extended, or none. -/
def record (profile : Nat) (fixed : (op : Operation I) → Option (El I.carrier op.reply))
    (draw : Draw I) (p : Process I α) (start : Wire I) : Option (α × Wire I) :=
  Speaking.said (fixedAll I fixed) draw (simulateQ (speakingChunks I profile) p) start

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- Recording a sequence records the first part, then the rest on the extended path. -/
theorem record_bind (p : Process I α) (k : α → Process I β) (s : Wire I) :
    record profile fixed draw (p >>= k) s =
      (record profile fixed draw p s >>= fun x => record profile fixed draw (k x.1) x.2) := by
  unfold record
  rw [simulateQ_bind, Speaking.said_bind]

/-- Recording a value leaves the path. -/
theorem done (x : α) (s : Wire I) :
    record profile fixed draw (pure x) s = some (x,s) := by
  simp only [record, simulateQ_pure, Speaking.said, StateT.run_pure]
  rfl

/-- A speaker that leaves with an end says nothing and returns none. -/
theorem leave_none {M : Type} (choose : Path M (CoinTypeOf v) (CoinOf I) →
    (t : CoinTypeOf v) → Option (CoinOf I t)) (s : Path M (CoinTypeOf v) (CoinOf I)) (e : Ending) :
    Speaking.said (fixedAll I fixed) choose (leave I e : Speaking _ M _ α) s = none := by
  rw [leave, Speaking.said_own]
  rfl

/-- Recording an end returns none. -/
theorem abort (e : Ending) (s : Wire I) :
    record profile fixed draw (exit e : Process I α) s = none := by
  unfold record exit
  erw [simulateQ_bind, simulateQ_spec_query, Speaking.said_bind]
  change (Speaking.said _ draw (leave I e) s >>= _) = _
  rw [leave_none]
  rfl

/-- Recording the line's `send` of a value at a type that the line says adds its chunk. -/
theorem record_send {t : GroundTy} (said : Sayable I t) (x : El I.carrier t) (s : Wire I) :
    record profile fixed draw (sendAt I t x) s =
      some ((), s ++ [.heard (writeValue I.formats profile t x)]) := by
  have yes := (said ⟨x⟩).1
  rw [send_known yes, map_eq_bind_pure_comp]
  unfold record perform
  erw [simulateQ_bind, simulateQ_spec_query]
  have replies : decode I.carrier (sent (I := I) yes x).reply (.tuple []) = some () := rfl
  simp only [speakingChunks, show (sent (I := I) yes x).declaration.key = Core.send.key from rfl,
    ↓reduceIte, chunk, replies, Function.comp_apply, simulateQ_pure]
  erw [bind_assoc]
  erw [Speaking.say, Speaking.said_say]
  erw [pure_bind]
  simp [Speaking.said]


end Demonstrandum.Opening.Saying

/-! ## A successful computation at quiet fixed operations preserves the path -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- Recording an operation is the speaking of its chunks. -/
theorem record_op (op : Operation I) (s : Wire I) :
    record profile fixed draw (perform op) s =
      Speaking.said (fixedAll I fixed) draw (speakingChunks I profile (.inl op)) s := by
  unfold record perform
  erw [simulateQ_spec_query]
  rfl

/-- Recording an operation other than `send` and the coin is its fixed answer, on the same
path. -/
theorem record_own (op : Operation I) (s : Wire I)
    (ns : op.declaration.key ≠ Core.send.key) (nc : op.declaration.key ≠ Core.getCoin.key) :
    record profile fixed draw (perform op) s = (·,s) <$> fixed op := by
  rw [record_op]
  have eq : speakingChunks I profile (.inl op) = Speaking.asking (perform op) := by
    simp only [speakingChunks, ns, nc, ↓reduceIte]
    rfl
  erw [eq, ← bind_pure (Speaking.asking _), Speaking.said_asking]
  unfold perform
  erw [simulateQ_spec_query]
  simp [fixedAll, Speaking.said, map_eq_bind_pure_comp]
  rfl

/-- **A quiet computation keeps the path**: where the fixed answers give none at every
interaction, a process that reaches a value under them records that value on the same path. -/
theorem fixed_path (quiet : ∀ op, Core.isInteraction op.declaration.key = true → fixed op = none)
    (p : Process I α) (x : α) (ok : simulateQ (fixedAll I fixed) p = some x) (s : Wire I) :
    record profile fixed draw p s = some (x,s) := by
  induction p using OracleComp.inductionOn with
  | pure value =>
    rw [simulateQ_pure] at ok
    cases ok
    exact done _ _
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at ok
    cases q with
    | inr e => cases ok
    | inl op =>
      change (fixed op >>= fun r => simulateQ (fixedAll I fixed) (k r)) = _ at ok
      cases h : fixed op with
      | none => rw [h] at ok; cases ok
      | some value =>
        have separate : Core.isInteraction op.declaration.key ≠ true := fun live => by
          have := quiet op live
          rw [this] at h
          cases h
        have ns : op.declaration.key ≠ Core.send.key :=
          fun eq => separate (by rw [eq]; decide +kernel)
        have nc : op.declaration.key ≠ Core.getCoin.key :=
          fun eq => separate (by rw [eq]; decide +kernel)
        rw [h] at ok
        rw [record_bind]
        erw [record_own op s ns nc, h]
        exact ih value ok


end Demonstrandum.Opening.Saying

/-! ## Composing the speaker at names with the prover that keeps a handle -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
  {A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)}
  {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l}
  {answers : QueryImpl prim Id} {programs : Programs I g keeps}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- A speaker at names: it says plain chunks and payloads at labels, draws coins and
performs the operations of the interpretation. -/
abbrev Named (I : Interpretation v) (g : Grounds) (α : Type) := Speaking (signature I)
  (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf I g))) (CoinOf I) α

/-- The table of what the prover saved at each commitment, in order. -/
abbrev Kept (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)) :=
  Handles OracleLabel A.Saved

/-- The coins at a path at names: drawn at its path on the wire. -/
def logOf (profile : Nat) (draw : Draw I) (s : Story I g) :=
  draw (Path.mapHeard (wireOf I profile g) s)

/-- A speaker at names run with the prover that commits: each payload committed and its
commitment said, the saved entry added to the table; the value, the table and the path, or
none. -/
def announced (profile : Nat) (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I)
    (EvidenceOf I g)) (fixed : (op : Operation I) → Option (El I.carrier op.reply))
    (answers : QueryImpl prim Id) (draw : Draw I) (p : Named I g α) (t : Kept A) (s : Story I g) :
    Option ((α × Kept A) × Story I g) :=
  Speaking.said (fixedAll I fixed + answering answers) (logOf profile draw)
    ((simulateQ (A.committing (own := signature I)) p).run t) s

variable (t : Kept A) (s : Story I g)

/-- Announcing a sequence announces the first part, then the rest from its table and path. -/
theorem announced_bind (p : Named I g α) (k : α → Named I g β) :
    announced profile A fixed answers draw (p >>= k) t s =
      (announced profile A fixed answers draw p t s >>= fun r =>
        announced profile A fixed answers draw (k r.1.1) r.1.2 r.2) := by
  unfold announced
  rw [simulateQ_bind, StateT.run_bind, Speaking.said_bind]

/-- Announcing a value leaves the table and the path. -/
theorem returned (x : α) :
    announced profile A fixed answers draw (pure x) t s = some ((x,t),s) := by
  simp [announced, Speaking.said]

/-- Announcing an end returns none. -/
theorem left (e : Ending) :
    announced profile A fixed answers draw (leave I e : Named I g α) t s = none := by
  unfold announced leave
  erw [run_simulateQ_query_bind]
  change Speaking.said (fixedAll I fixed + answering answers) (logOf (g := g) profile draw)
    ((liftM ((wireSpec (Heard (List UInt8) OracleLabel (ComOf I g))
    (CoinOf I) + (signature I + prim)).query (.inr (.inl (.inr e)))) >>= fun x =>
      pure (x, t)) >>= _) _ = _
  erw [bind_assoc, Speaking.said_own]
  rfl

/-- Announcing a plain chunk adds it to the path. -/
theorem plain (b : List UInt8) :
    announced profile A fixed answers draw (Speaking.say (.plain b)) t s =
      some (((),t),s ++ [.heard (.plain b)]) := by
  unfold announced Speaking.say
  rw [simulateQ_spec_query]
  change Speaking.said (fixedAll I fixed + answering answers) (logOf (g := g) profile draw)
    (Speaking.say (.plain b) >>= fun _ => pure ((),t)) _ = _
  rw [Speaking.say, Speaking.said_say]
  simp [Speaking.said]

/-- Announcing a payload at a label commits it: the commitment is said and the saved entry
is added to the table. -/
theorem oracle (l : OracleLabel) (x : SentOf I g l) :
    announced profile A fixed answers draw (Speaking.say (.oracle l ((),x))) t s =
      let made := (simulateQ answers (A.commit l x)).run
      some (((),t ++ [⟨l,made.1,x,made.2⟩]),s ++ [.heard (.oracle l made.1)]) := by
  unfold announced Speaking.say
  rw [simulateQ_spec_query]
  change Speaking.said (fixedAll I fixed + answering answers) (logOf (g := g) profile draw)
    (Speaking.asking (liftComp (A.commit l x) (signature I + prim)) >>=
    fun made => Speaking.say (.oracle l made.1) >>= fun _ =>
      pure ((), t ++ [⟨l,made.1,x,made.2⟩])) _ = _
  rw [Speaking.said_asking, QueryImpl.simulateQ_add_liftComp_right, simulateQ_answering]
  simp only [Option.bind_eq_bind, Option.bind_some, Speaking.say]
  erw [Speaking.said_say]
  rfl

/-- Announcing a coin draws it at the path on the wire. -/
theorem coin (c : CoinTypeOf v) :
    announced profile A fixed answers draw (Speaking.await c) t s =
      (fun x => ((x,t),s ++ [.coin c x])) <$> logOf profile draw s c := by
  unfold announced Speaking.await
  rw [simulateQ_spec_query]
  change Speaking.said (fixedAll I fixed + answering answers) (logOf (g := g) profile draw)
    (Speaking.await c >>= fun x => pure (x,t)) _ = _
  rw [Speaking.await, Speaking.said_coin]
  simp [Speaking.said, map_eq_bind_pure_comp]

/-- Announcing an operation of the interpretation is its fixed answer. -/
theorem own (op : Operation I) :
    announced profile A fixed answers draw (Speaking.asking (perform op)) t s =
      (fun x => ((x,t),s)) <$> fixed op := by
  unfold announced Speaking.asking perform
  erw [simulateQ_spec_query]
  change Speaking.said (fixedAll I fixed + answering answers) (logOf (g := g) profile draw)
    (liftM ((wireSpec (Heard (List UInt8) OracleLabel (ComOf I g))
    (CoinOf I) + (signature I + prim)).query (.inr (.inl (.inl op)))) >>= fun x =>
      pure (x, t)) _ = _
  erw [Speaking.said_own]
  rw [map_eq_bind_pure_comp]
  rfl


end Demonstrandum.Opening.Saying

/-! ## Relating one operation and keeping the handle count -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
  {A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)}
  {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l}
  {answers : QueryImpl prim Id} {programs : Programs I g keeps}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- The result of the code that commits: the value, the table of held openings, and the
path on the wire. -/
abbrev CodeResult (I : Interpretation v) (g : Grounds) (keeps : OracleLabel → GroundTy)
    (α : Type) :=
  (α × Handles OracleLabel (SavedOf I g keeps)) × Wire I

/-- The result of the speaker at names: the value with a count, the prover's table, and
the path at names. -/
abbrev NamedResult (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I)
    (EvidenceOf I g)) (α : Type) := ((α × Nat) × Kept A) × Story I g

section

variable (profile : Nat) (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I)
    (EvidenceOf I g)) (keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l)

/-- A result at names on the wire: the table held, the path written. -/
def erase (r : NamedResult A α) : CodeResult I g keeps α :=
  ((r.1.1.1, heldOf I A keptAs r.1.2), Path.mapHeard (wireOf I profile g) r.2)

/-- The two results agree: the code's is the speaker's erased, and the count of the
speaker's is the length of its table. -/
def Agrees (l : Option (CodeResult I g keeps α)) (r : Option (NamedResult A α)) : Prop :=
  l = erase profile A keptAs <$> r ∧ ∀ z, r = some z → z.1.1.2 = z.1.2.length

/-- One operation agrees: the code that commits and the speaker at names, each on its
path and table, give results that agree. -/
def Paired (programs : Programs I g keeps)
    (fixed : (op : Operation I) → Option (El I.carrier op.reply)) (answers : QueryImpl prim Id)
    (draw : Draw I) (op : Operation I) (t : Kept A) (s : Story I g) : Prop :=
  Agrees (α := El I.carrier op.reply) profile A keptAs
    (record profile fixed draw ((committing I g programs (.inl op)).run (heldOf I A keptAs t))
      (Path.mapHeard (wireOf I profile g) s))
    (announced profile A fixed answers draw
      ((speakingNames I g profile (.inl op)).run t.length) t s)

end

/-- An operation apart from the interaction agrees. -/
theorem apart (op : Operation I) (off : Apart op.declaration.key = true)
    (t : Kept A) (s : Story I g) :
    Paired profile A keptAs programs fixed answers draw op t s := by
  have ns : op.declaration.key ≠ Core.send.key := fun eq => by
    rw [eq] at off; contradiction
  have nc : op.declaration.key ≠ Core.getCoin.key := fun eq => by
    rw [eq] at off; contradiction
  have remote : ∃ k, op.declaration.key = .declared k := by
    cases h : op.declaration.key with
    | declared k => exact ⟨k,rfl⟩
    | ofKind k a => simp [Apart,h] at off
  obtain ⟨k,key⟩ := remote
  have l : (committing I g programs (.inl op)).run (heldOf I A keptAs t) =
      (·,heldOf I A keptAs t) <$> perform op := by simp only [committing,StateT.run_mk,key]; rfl
  have r : (speakingNames I g profile (.inl op)).run t.length =
      (·,t.length) <$> Speaking.asking (perform op) := by
    simp only [speakingNames, StateT.run_mk, key]
    split
    · exact (ns (key.trans (by assumption))).elim
    split
    · exact (nc (key.trans (by assumption))).elim
    rfl
  unfold Paired
  erw [l, r, map_eq_bind_pure_comp, map_eq_bind_pure_comp, record_bind, announced_bind,
    record_own op _ ns nc, own]
  cases h : fixed op <;> simp [Agrees,erase,done,returned]


end Demonstrandum.Opening.Saying

/-! ## Ordinary messages and draws preserve the table -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
  {A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)}
  {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l}
  {answers : QueryImpl prim Id} {programs : Programs I g keeps}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- Saying a chunk and returning a value adds the chunk to the path. -/
theorem say_chunk (b : List UInt8) (x : α) (s : Wire I) :
    Speaking.said (fixedAll I fixed) draw (Speaking.say b >>= fun _ => pure x) s =
      some (x, s ++ [.heard b]) := by
  rw [Speaking.say, Speaking.said_say]
  simp [Speaking.said]

/-- Awaiting a coin draws it at the path. -/
theorem take_coin (c : CoinTypeOf v) (s : Wire I) :
    Speaking.said (fixedAll I fixed) draw (Speaking.await c) s =
      (fun x => (x,s ++ [.coin c x])) <$> draw s c := by
  rw [← bind_pure (Speaking.await c), Speaking.await, Speaking.said_coin]
  simp [Speaking.said,map_eq_bind_pure_comp]

/-- The `send` operation agrees. -/
theorem send (op : Operation I) (key : op.declaration.key = Core.send.key)
    (t : Kept A) (s : Story I g) :
    Paired profile A keptAs programs fixed answers draw op t s := by
  have l : (committing I g programs (.inl op)).run (heldOf I A keptAs t) =
      (·,heldOf I A keptAs t) <$> perform op := by simp only [committing,StateT.run_mk,key]; rfl
  unfold Paired
  erw [l, map_eq_bind_pure_comp, record_bind, record_op]
  simp only [speakingChunks, speakingNames, StateT.run_mk, key, ↓reduceIte]
  simp only [Core.send]
  cases sentChunk I profile op <;> cases decode I.carrier op.reply (.tuple []) <;>
    simp only [leave_none]
  all_goals try exact ⟨rfl, fun _ e => nomatch e⟩
  erw [say_chunk,announced_bind,plain,Option.bind_eq_bind, Option.bind_eq_bind, Option.bind_some,
    Option.bind_some, returned, done]
  simp [Agrees,erase,Path.mapHeard,Path.Step.map,wireOf]

/-- The coin operation agrees. -/
theorem draw_coin (op : Operation I) (key : op.declaration.key = Core.getCoin.key)
    (t : Kept A) (s : Story I g) :
    Paired profile A keptAs programs fixed answers draw op t s := by
  have l : (committing I g programs (.inl op)).run (heldOf I A keptAs t) =
      (·,heldOf I A keptAs t) <$> perform op := by simp only [committing,StateT.run_mk,key]; rfl
  have diff : Core.getCoin.key ≠ Core.send.key := by decide +kernel
  unfold Paired
  erw [l, map_eq_bind_pure_comp, record_bind, record_op]
  simp only [speakingChunks, speakingNames, StateT.run_mk, key, diff, ↓reduceIte]
  simp only [Core.getCoin]
  by_cases ok : GroundTy.isCoin v.coinType op.reply = true
  · simp only [ok, ↓reduceDIte]
    erw [map_eq_bind_pure_comp, announced_bind, coin, take_coin]
    unfold logOf
    cases draw (Path.mapHeard (wireOf I profile g) s) ⟨op.reply,ok⟩ with
    | none => exact ⟨rfl, fun _ e => nomatch e⟩
    | some x =>
      change Agrees profile A keptAs (record profile fixed draw (pure (x,heldOf I A keptAs t))
        (Path.mapHeard (wireOf I profile g) s ++ [.coin ⟨op.reply,ok⟩ x]))
        (announced profile A fixed answers draw (pure (x,t.length)) t
          (s ++ [.coin ⟨op.reply,ok⟩ x]))
      erw [returned, done]
      simp [Agrees,erase,Path.mapHeard,Path.Step.map]
  · simp [ok,leave_none]
    erw [left]
    exact ⟨rfl, fun _ e => nomatch e⟩

end Demonstrandum.Opening.Saying

/-! ## Committing one payload at a name -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
  {A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)}
  {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l}
  {answers : QueryImpl prim Id} {programs : Programs I g keeps}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- A committed payload agrees: the code commits it, sends the commitment and adds the
opening; the speaker says the payload at its label; the next handle is the table's length. -/
theorem next (said : g.Said I profile) (commits : Commits I g programs A keptAs fixed answers)
    (t : Kept A) (s : Story I g) (l : OracleLabel) (x : SentOf I g l) (h : Option α) :
    Agrees profile A keptAs
      (record profile fixed draw (do
        let made ← programs.commit l x
        sendAt I (g.com l) made.1
        let handle ← orEnd (inScope h)
        pure (handle, heldOf I A keptAs t ++ [⟨l,x,made.2⟩]))
        (Path.mapHeard (wireOf I profile g) s))
      (announced profile A fixed answers draw (match h with
        | some handle => Speaking.say (.oracle l ((),x)) >>= fun _ => pure (handle, t.length+1)
        | none => leave I .fault) t s) := by
  have quiet := fixed_path (profile := profile) (draw := draw) commits.quiet _ _
    (commits.commit l x) (Path.mapHeard (wireOf I profile g) s)
  rw [record_bind, quiet,Option.bind_eq_bind,Option.bind_some,record_bind,
    record_send (said.com l),Option.bind_eq_bind,Option.bind_some]
  cases h with
  | none =>
    simp only [inScope, orEnd, exit_bind, abort, left]
    exact ⟨rfl,fun _ e => nomatch e⟩
  | some value =>
    simp only [inScope, orEnd, pure_bind, done, announced_bind, oracle, Option.bind_eq_bind,
      Option.bind_some, returned]
    simp [Agrees,erase,heldOf,Handles.mapHandle,Path.mapHeard,Path.Step.map,wireOf]

/-- The `send` of a kind agrees. -/
theorem oracle_step (said : g.Said I profile)
    (commits : Commits I g programs A keptAs fixed answers)
    (op : Operation I) {k : Key} (key : op.declaration.key = .ofKind k .send)
    (t : Kept A) (s : Story I g) :
    Paired profile A keptAs programs fixed answers draw op t s := by
  unfold Paired
  have len : (heldOf I A keptAs t).length = t.length := by simp [heldOf, Handles.mapHandle]
  simp only [committing, speakingNames, StateT.run_mk, key, len]
  cases encodeAll I.carrier _ op.arguments with
  | nil =>
    erw [exit_bind,abort,left]
    exact ⟨rfl,fun _ e => nomatch e⟩
  | cons x xs =>
    cases xs with
    | cons y ys =>
      erw [exit_bind,abort,left]
      exact ⟨rfl,fun _ e => nomatch e⟩
    | nil =>
      cases eq : sent? I g (op.label k) x with
      | none =>
        simp only [eq,inScope, orEnd, exit_bind]
        erw [abort,left]
        exact ⟨rfl,fun _ e => nomatch e⟩
      | some payload =>
        simp only [eq,inScope, orEnd, pure_bind]
        have paired := next (draw := draw) said commits t s (op.label k) payload
          (decode I.carrier op.reply (.handle k op.naturals op.types t.length))
        cases decoded : decode I.carrier op.reply (.handle k op.naturals op.types t.length) <;>
          rw [decoded] at paired <;> exact paired


end Demonstrandum.Opening.Saying

/-! ## Sequencing with a count equal to the retained table length -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
  {A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)}
  {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l}
  {answers : QueryImpl prim Id} {programs : Programs I g keeps}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- Every operation of the speaker's list agrees. -/
theorem step (said : g.Said I profile) (commits : Commits I g programs A keptAs fixed answers)
    {keys : List Key} {localKeys : List OperationKey} (local_ : localKeys.all Apart = true)
    (op : Operation I) (mem : op.declaration.key ∈
      [Core.send.key, Core.getCoin.key] ++ keys.map (.ofKind · .send) ++ localKeys)
    (t : Kept A) (s : Story I g) :
    Paired profile A keptAs programs fixed answers draw op t s := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_map] at mem
  rcases mem with (((h|h|h)|⟨k,_,eq⟩)|h)
  · exact send op h t s
  · exact draw_coin op h t s
  · contradiction
  · exact oracle_step said commits op eq.symm t s
  · exact apart op (List.all_eq_true.mp local_ _ h) t s

/-- The code that commits ends where the process ends. -/
theorem ends (e : Ending) (table : Handles OracleLabel (SavedOf I g keeps)) :
    (simulateQ (committing I g programs) (exit e : Process I α)).run table = exit e := by
  unfold exit
  erw [simulateQ_query_bind, StateT.run_bind]
  change ((liftM (liftM ((signature I).query (.inr e)) :
    Process I (control.Range e)) : StateT _ (Process I) _).run table >>= _) = _
  erw [StateT.run_monadLift, bind_assoc]
  exact bind_congr fun r => nomatch r

/-- A process of the speaker's operations, recorded through the code that commits, is the
speaker at names, announced and erased. -/
theorem say (said : g.Said I profile) (commits : Commits I g programs A keptAs fixed answers)
    {keys : List Key} {localKeys : List OperationKey} (local_ : localKeys.all Apart = true)
    (p : Process I α) (only : Effects.Only
      ([Core.send.key, Core.getCoin.key] ++ keys.map (.ofKind · .send) ++ localKeys) p)
    (t : Kept A) (s : Story I g) :
    record profile fixed draw ((simulateQ (committing I g programs) p).run (heldOf I A keptAs t))
        (Path.mapHeard (wireOf I profile g) s) =
      erase profile A keptAs <$> announced profile A fixed answers draw
        ((simulateQ (speakingNames I g profile) p).run t.length) t s := by
  induction p using OracleComp.inductionOn generalizing s t with
  | pure value =>
    simp only [simulateQ_pure,StateT.run_pure,done,returned]
    rfl
  | query_bind q k ih =>
    cases q with
    | inr e =>
      rw [run_simulateQ_query_bind (speakingNames I g profile),announced_bind,Checking.abort,ends,
        abort]
      change none = _ <$> (announced _ _ _ _ _ (leave I e) _ _ >>= _)
      erw [left]
      rfl
    | inl op =>
      obtain ⟨eq,count⟩ := step (draw := draw) (keys := keys) said commits local_ op only.1 t s
      rw [run_simulateQ_query_bind,record_bind,run_simulateQ_query_bind,announced_bind]
      erw [eq]
      cases h : announced profile A fixed answers draw
          ((speakingNames I g profile (.inl op)).run t.length) t s with
      | none => erw [h]; rfl
      | some z =>
        erw [h]
        have size := count z h
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, size]
        exact ih z.1.1.1 (only.2 _) z.1.2 z.2

end Demonstrandum.Opening.Saying

/-! ## The committing speaker on the wire -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp
open Saying

variable {v : Vocabulary} (I : Interpretation v)

variable {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {g : Grounds} {keeps : OracleLabel → GroundTy}
  (P : Opening.Rules prim (ComOf I g) (SentOf I g) (QueryPosition I) (AnswerOf I)
    (EvidenceOf I g))
  (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g))
  (keptAs : ∀ label, g.serves label = true → A.Kept label → KeptOf I keeps label)

/-- **The committing speaker on the wire**: a process of the speaker's operations,
through the code that commits and said in chunks, is on the wire what the speaker at names
is under the prover that commits, the tables held and the paths written. -/
theorem committing_speaker (profile : Nat) (said : g.Said I profile) (programs : Programs I g keeps)
    (fixed) (answers)
    (commits : Commits I g programs A keptAs fixed answers)
    (draw : Path (List UInt8) (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) →
      Option (CoinOf I type))
    (keys : List Key) (own : List OperationKey) (local_ : own.all Apart = true) {α : Type}
    (program : Process I α)
    (only : Effects.Only ([Core.send.key, Core.getCoin.key] ++ keys.map (.ofKind · .send) ++ own)
      program)
    (table : Handles OracleLabel A.Saved)
    (start : Path (Heard (List UInt8) OracleLabel (ComOf I g)) (CoinTypeOf v) (CoinOf I)) :
    Speaking.said (fixedAll I fixed) draw
        (simulateQ (speakingChunks I profile)
          ((simulateQ (committing I g programs) program).run (heldOf I A keptAs table)))
        (Path.mapHeard (wireOf I profile g) start) =
      (fun out => ((out.1.1.1, heldOf I A keptAs out.1.2),
          Path.mapHeard (wireOf I profile g) out.2)) <$>
        Speaking.said (fixedAll I fixed + answering answers)
          (fun path => draw (Path.mapHeard (wireOf I profile g) path))
          ((simulateQ (A.committing (own := signature I))
            ((simulateQ (speakingNames I g profile) program).run table.length)).run table)
          start := by
  exact Saying.say said commits local_ program only table start

end Demonstrandum.Opening

end
