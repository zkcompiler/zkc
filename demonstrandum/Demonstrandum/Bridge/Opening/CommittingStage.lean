module

public import Demonstrandum.Bridge.Opening.Committing

/-!
# The committed stage

The prover's side of a stage's decision, and the stage. After the speaker has committed, the
decision asks queries at the committed entries. The code that commits answers a query of a
kind from the table it holds (`emitted_query`); the prover's answer program (`Opening.answer`)
looks the saved entry up by position (`lookup`) and says the value read with the evidence it
presents (`publish`).

`committing_decision` relates the two for every process of queries: on the wire, the code
that commits reaches a value, with its table unchanged, exactly where the answer program
reaches it on a path at names written as that wire. `committing_stage` joins it to the
committing speaker: where the speaker and then the decision of a stage reach a result on the
wire, the prover's speaking (`Opening.speaking`) reaches a path written as that wire.

SKELETON: real.
-/

@[expose] public section

/-! ## Looking up saved openings by position -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
  {A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)}
  {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l}
  {answers : QueryImpl prim Id} {programs : Programs I g keeps}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

variable {P : Opening.Rules prim (ComOf I g) (SentOf I g) (QueryPosition I) (AnswerOf I)
  (EvidenceOf I g)}

/-- The queries at the prover's saved entries: at a label, a saved entry and a position,
the answer at the label. -/
abbrev QueriesAt (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I)
    (EvidenceOf I g)) := Queries OracleLabel A.Saved (QueryPosition I) (AnswerOf I)

/-- Deciding a query by position looks the entry up in the table: where its label is the
query's, the query is asked at the saved entry; otherwise there is no result. -/
theorem lookup (table : Kept A) (l : OracleLabel) (n : Nat) (p : QueryPosition I l)
    (k : AnswerOf I l → OptionT (OracleComp (Asks I)) α) :
    (decideWith (byPosition table) (OptionT.lift
      (liftM ((Asks I).query ⟨l,n,p⟩)) >>= k)).run =
      match table[n]? with
      | none => pure none
      | some ⟨found, com⟩ =>
        if eq : found = l then
          liftM ((QueriesAt A).query ⟨l,eq ▸ com,p⟩) >>= fun reply =>
            (decideWith (byPosition table) (k reply)).run
        else pure none := by
  erw [decideWith_query_bind]
  simp only [byPosition]
  cases table[n]? with
  | none => simp
  | some entry =>
    obtain ⟨found, com⟩ := entry
    by_cases eq : found = l
    · subst found
      simp only [↓reduceDIte, OptionT.run_bind, OptionT.run_lift, Option.elimM,
        bind_assoc, pure_bind, Option.elim_some]
    · simp [eq]


/-- Answers to queries at saved entries, run on a path: each answer read and its evidence
presented and said as a chunk. -/
def publish (profile : Nat) (fixed : (op : Operation I) → Option (El I.carrier op.reply))
    (answers : QueryImpl prim Id) (draw : Draw I)
    (P : Opening.Rules prim (ComOf I g) (SentOf I g) (QueryPosition I) (AnswerOf I)
      (EvidenceOf I g))
    (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g))
    (exact) (p : OracleComp (QueriesAt A) α) (s : Story I g) :=
  Speaking.said (fixedAll I fixed + answering answers) (logOf profile draw)
    (simulateQ (Opening.answer (own := signature I) P A (occurrenceFormat I profile g exact)) p) s

/-- Publishing a value leaves the path. -/
theorem publish_done (exact) (x : α) (s : Story I g) :
    publish profile fixed answers draw P A exact (pure x) s = some (x,s) := by
  simp [publish, Speaking.said]

/-- Publishing a query reads the value at the saved payload and says it with the
evidence that the prover presents. -/
theorem publish_next (exact)
    (reads : ∀ l x p, P.read l x p = I.read l x.val p)
    (s : Story I g) (l : OracleLabel) (entry : A.Saved l) (p : QueryPosition I l)
    (k : AnswerOf I l → OracleComp (QueriesAt A) α) :
    publish profile fixed answers draw P A exact
      (liftM ((QueriesAt A).query ⟨l,entry,p⟩) >>= k) s =
      let value := I.read l entry.2.1.val p
      let ev := (simulateQ answers (A.present l entry.2.1 entry.2.2 p)).run
      publish profile fixed answers draw P A exact (k value)
        (s ++ [.heard (.plain ((occurrenceFormat I profile g exact).write l (value,ev)))]) := by
  unfold publish
  erw [simulateQ_bind,simulateQ_spec_query]
  simp only [Opening.answer, bind_assoc, pure_bind, reads]
  rw [Speaking.said_asking, QueryImpl.simulateQ_add_liftComp_right, simulateQ_answering]
  simp only [Option.bind_eq_bind,Option.bind_some,Speaking.say]
  erw [Speaking.said_say]


end Demonstrandum.Opening.Saying

/-! ## The wire after a lookup and a presentation -/

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
  {A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g)}
  {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I keeps l}
  {answers : QueryImpl prim Id} {programs : Programs I g keeps}

variable {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {draw : Draw I}

/-- A process recorded on a path through the code that commits, from a table. -/
def emitted (profile : Nat) (programs : Programs I g keeps)
    (fixed : (op : Operation I) → Option (El I.carrier op.reply)) (draw : Draw I)
    (p : Process I α) (table : Handles OracleLabel (SavedOf I g keeps)) (w : Wire I) :=
  record profile fixed draw ((simulateQ (committing I g programs) p).run table) w

/-- Emitting an operation and the rest records the operation, then the rest. -/
theorem emitted_step (op : Operation I) (k : El I.carrier op.reply → Process I α)
    (table : Handles OracleLabel (SavedOf I g keeps)) (w : Wire I) :
    emitted profile programs fixed draw (perform op >>= k) table w =
      (record profile fixed draw ((committing I g programs (.inl op)).run table) w >>= fun r =>
        emitted profile programs fixed draw (k r.1.1) r.1.2 r.2) := by
  unfold emitted perform
  erw [run_query_bind, record_bind]

/-- Emitting a query of a kind looks its entry up: where its label is the query's, the
answer is the value read with its evidence, said as a chunk; otherwise none. -/
theorem emitted_query (exact) (said : g.Said I profile)
    (commits : Commits I g programs A keptAs fixed answers)
    (op : Operation I) (k : El I.carrier op.reply → Process I α)
    (t : Kept A) (s : Story I g) {key : Key} (query : op.declaration.key = .ofKind key .query)
    {l : OracleLabel} {n : Nat} {p : QueryPosition I l}
    (asked : op.query? = some ⟨l,n,p⟩)
    (same : op.reply = l.answer v) :
    emitted profile programs fixed draw (perform op >>= k)
      (heldOf I A keptAs t) (Path.mapHeard (wireOf I profile g) s) =
      match t[n]? with
      | none => none
      | some ⟨found,entry⟩ =>
        if eq : found = l then
          let saved : A.Saved l := eq ▸ entry
          let value := I.read l saved.2.1.val p
          let ev := (simulateQ answers (A.present l saved.2.1 saved.2.2 p)).run
          emitted profile programs fixed draw (k (cast (congrArg (El I.carrier) same.symm) value))
            (heldOf I A keptAs t) (Path.mapHeard (wireOf I profile g)
              (s ++ [.heard (.plain ((occurrenceFormat I profile g exact).write l (value,ev)))]))
        else none := by
  rw [emitted_step]
  simp only [committing,StateT.run_mk,query,asked]
  cases lookup : t[n]? with
  | none =>
    have no : (heldOf I A keptAs t)[n]? = none := by simp [heldOf,Handles.mapHandle,lookup]
    rw [no]
    simp [abort]
  | some pair =>
    obtain ⟨label,root,x,y⟩ := pair
    have there : (heldOf I A keptAs t)[n]? =
        some ⟨label,x,keptAs label x.property y⟩ := by simp [heldOf,Handles.mapHandle,lookup]
    rw [there]
    by_cases eq : label = l
    · subst label
      simp only [↓reduceDIte, Checking.decoded same, pure_bind]
      simp only [record_bind,fixed_path commits.quiet _ _ (commits.present l x y p),
        Option.bind_eq_bind,Option.bind_some,done]
      erw [record_send (said.occurrence l),Path.mapHeard_append]
      rfl
    · simp [eq,abort]


end Demonstrandum.Opening.Saying

/-! ## Agreement of the answer program for every adaptive decision -/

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

/-- The decision of the code that commits, with its table: a process of
queries reaches a value, a table and a path on the wire exactly where the table is the one
held and the answer program of the prover reaches the value on a path at names written as
that path. -/
theorem committing_decision_table (profile : Nat) (exact) (said : g.Said I profile)
    (programs : Programs I g keeps) (fixed) (answers)
    (reads : ∀ label payload index, P.read label payload index = I.read label payload.val index)
    (commits : Commits I g programs A keptAs fixed answers)
    (draw : Path (List UInt8) (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) →
      Option (CoinOf I type))
    (keys : List Key) {α : Type} (program : Process I α)
    (only : Effects.Only (keys.map (.ofKind · .query)) program)
    (table : Handles OracleLabel A.Saved)
    (start : Path (Heard (List UInt8) OracleLabel (ComOf I g)) (CoinTypeOf v) (CoinOf I))
    (after : Handles OracleLabel (SavedOf I g keeps)) (out : α)
    (wire : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) :
    Speaking.said (fixedAll I fixed) draw
        (simulateQ (speakingChunks I profile)
          ((simulateQ (committing I g programs) program).run (heldOf I A keptAs table)))
        (Path.mapHeard (wireOf I profile g) start) =
          some ((out, after), wire) ↔ after = heldOf I A keptAs table ∧
      ∃ path, Path.mapHeard (wireOf I profile g) path = wire ∧
        Speaking.said (fixedAll I fixed + answering answers)
          (fun path => draw (Path.mapHeard (wireOf I profile g) path))
          (simulateQ (Opening.answer (own := signature I) P A (occurrenceFormat I profile g exact))
            (decideWith (byPosition table) (decidingOf I program)).run) start =
          some (some out, path) := by
  change emitted profile programs fixed draw program (heldOf I A keptAs table)
      (Path.mapHeard (wireOf I profile g) start) = some ((out,after),wire) ↔
    after = heldOf I A keptAs table ∧ ∃ path, Path.mapHeard (wireOf I profile g) path = wire ∧
      publish profile fixed answers draw P A exact
        (decideWith (byPosition table) (decidingOf I program)).run start = some (some out,path)
  induction program using OracleComp.inductionOn generalizing start with
  | pure x =>
    rw [decidingOf_pure,decideWith_pure]
    change _ ↔ _ ∧ ∃ path, _ ∧ publish _ _ _ _ _ _ _ (pure (some x)) _ = _
    simp only [emitted, simulateQ_pure, StateT.run_pure, Saying.done, publish_done,
      Prod.mk.injEq, Option.some.injEq]
    grind
  | query_bind q k ih =>
    cases q with
    | inr e =>
      rw [Checking.abort, decidingOf_exit, decideWith_failure]
      change _ ↔ _ ∧ ∃ path, _ ∧ publish _ _ _ _ _ _ _ (pure none) _ = _
      simp [emitted,ends,abort,publish_done]
    | inl op =>
      obtain ⟨key, _, atKey⟩ := List.mem_map.mp only.1
      have query : op.declaration.key = .ofKind key .query := atKey.symm
      obtain ⟨⟨l,n,p⟩,same,asked,decides⟩ := decidingAt_query I op
        (fun r => decidingOf I (k r)) query
      have decideStep : decidingOf I (perform op >>= k) = _ := decides
      erw [emitted_query exact said commits op k table start query asked same,decideStep,
        Saying.lookup]
      cases lookupAt : table[n]? with
      | none => simp [publish_done]
      | some entry =>
        obtain ⟨found,saved⟩ := entry
        by_cases eq : found = l
        · subst found
          simp only [↓reduceDIte]
          erw [publish_next exact reads]
          exact ih _ (only.2 _) _
        · simp [eq,publish_done]

/-- **Agreement of the answer program for every adaptive decision**: a process of
queries, through the code that commits and said in chunks, reaches a value on the wire with
the table unchanged exactly where the prover's answer program reaches it on a path at names
written as that path. -/
theorem committing_decision (profile : Nat) (exact) (said : g.Said I profile)
    (programs : Programs I g keeps) (fixed) (answers)
    (reads : ∀ label payload index, P.read label payload index = I.read label payload.val index)
    (commits : Commits I g programs A keptAs fixed answers)
    (draw : Path (List UInt8) (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) →
      Option (CoinOf I type))
    (keys : List Key) {α : Type} (program : Process I α)
    (only : Effects.Only (keys.map (.ofKind · .query)) program)
    (table : Handles OracleLabel A.Saved)
    (start : Path (Heard (List UInt8) OracleLabel (ComOf I g)) (CoinTypeOf v) (CoinOf I))
    (out : α) (wire : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) :
    Speaking.said (fixedAll I fixed) draw
        (simulateQ (speakingChunks I profile)
          ((simulateQ (committing I g programs) program).run (heldOf I A keptAs table)))
        (Path.mapHeard (wireOf I profile g) start) =
          some ((out, heldOf I A keptAs table), wire) ↔
      ∃ path, Path.mapHeard (wireOf I profile g) path = wire ∧
        Speaking.said (fixedAll I fixed + answering answers)
          (fun path => draw (Path.mapHeard (wireOf I profile g) path))
          (simulateQ (Opening.answer (own := signature I) P A (occurrenceFormat I profile g exact))
            (decideWith (byPosition table) (decidingOf I program)).run) start =
          some (some out, path) := by
  simpa only [true_and, eq_self] using committing_decision_table I P A keptAs profile exact
    said programs fixed answers reads commits draw keys program only table start
      (heldOf I A keptAs table) out wire

end Demonstrandum.Opening

/-! ## The committed speaker followed by its decision -/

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

/-- **The committed speaker followed by its decision**: where the speaker and then the
decision of a stage, through the code that commits, reach a result on the wire, the
prover's speaking at names reaches a path written as that wire. -/
theorem committing_stage (profile : Nat) (exact) (said : g.Said I profile)
    (programs : Programs I g keeps) (fixed) (answers)
    (reads : ∀ label payload index, P.read label payload index = I.read label payload.val index)
    (commits : Commits I g programs A keptAs fixed answers)
    (draw : Path (List UInt8) (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) →
      Option (CoinOf I type))
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (stated : El I.carrier claim) (speaker : Process I (Val I.carrier)) (keys : List Key)
    (own : List OperationKey) (local_ : own.all Apart = true)
    (speaks : Effects.Only ([Core.send.key, Core.getCoin.key] ++ keys.map (.ofKind · .send) ++ own)
      speaker)
    (asks : ∀ view, Effects.Only (keys.map (.ofKind · .query))
      (meaning I decision naturals [encode I.carrier claim stated, view]))
    (result : Val I.carrier) (table : Handles OracleLabel (SavedOf I g keeps))
    (wire : Path (List UInt8) (CoinTypeOf v) (CoinOf I))
    (runs : Speaking.said (fixedAll I fixed) draw (simulateQ (speakingChunks I profile)
      ((simulateQ (committing I g programs) (speaker >>= fun view =>
        meaning I decision naturals [encode I.carrier claim stated, view])).run [])) [] =
          some ((result, table), wire)) :
    ∃ path, Path.mapHeard (wireOf I profile g) path = wire ∧
      Speaking.said (fixedAll I fixed + answering answers)
        (fun path => draw (Path.mapHeard (wireOf I profile g) path))
        (Opening.speaking (own := signature I) P A (occurrenceFormat I profile g exact)
          (namesOf I profile hearer decision naturals claim)
          ((·.1) <$> (simulateQ (speakingNames I g profile) speaker).run 0) stated) [] =
        some ((), path) := by
  let choose := fun path => draw (Path.mapHeard (wireOf I profile g) path)
  let source := (simulateQ (speakingNames I g profile) speaker).run 0
  have first := committing_speaker I A keptAs profile said programs fixed answers commits
    draw keys own local_ speaker speaks [] []
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, Speaking.said_bind] at runs
  erw [first] at runs
  cases words : Speaking.said (fixedAll I fixed + answering answers) choose
      ((simulateQ (A.committing (own := signature I)) source).run []) [] with
  | none => erw [words] at runs; cases runs
  | some z =>
    obtain ⟨⟨⟨view,count⟩,saved⟩,before⟩ := z
    erw [words] at runs
    obtain ⟨_,path,same,tail⟩ := (committing_decision_table I P A keptAs profile exact said programs
      fixed answers reads commits draw keys _ (asks view) saved before table result wire).mp runs
    refine ⟨path,same,?_⟩
    unfold Opening.speaking
    rw [simulateQ_map,StateT.run_map,bind_map_left,Speaking.said_bind]
    erw [words]
    simp only [Option.bind_eq_bind,Option.bind_some,NamedInteraction.over,namesOf]
    rw [Speaking.said_bind]
    erw [tail]
    simp [Speaking.said]

end Demonstrandum.Opening

end
