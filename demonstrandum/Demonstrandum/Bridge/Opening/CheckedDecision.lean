module

public import Demonstrandum.Bridge.Opening.Grounds

/-!
# The decision under the handler that checks

A decision of code asks queries of the kinds only. Under the handler that checks, each query
looks its handle up by name in the table of commitments, hears the occurrence and checks it
(`Checking.checking_query`); the theory's decision, answered by position on the same table, asks
the commitment at the name (`Checking.lookup`) and is accepted immediately where each occurrence
heard is valid (`Checking.immediate_next`). So the hearing of chunks reaches a value exactly
where the theory accepts the decision immediately, and the table is unchanged
(`checked_decision_table`, `checked_decision`).

SKELETON: real.
-/

@[expose] public section

/-! ## Hearing steps of the checking handler -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {v : Vocabulary} {I : Interpretation v} {α : Type} {g : Grounds} {profile : Nat}
  {test : Occurrence I g → Process I Bool}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}

/-- The theory's table of commitments: a label and a commitment for each handle made. -/
abbrev Table (I : Interpretation v) (g : Grounds) := Handles OracleLabel (ComOf I g)
/-- The chunks of the line. -/
abbrev Chunks := List (List UInt8)

/-- A process under the handler that checks, from a table, with every operation other than
the interaction answered by the fixed functions. -/
def settled (g : Grounds) (test : Occurrence I g → Process I Bool)
    (fixed : (op : Operation I) → Option (El I.carrier op.reply)) (p : Process I α)
    (table : Table I g) : Process I (α × Table I g) :=
  simulateQ (settling I fixed) ((simulateQ (checking I g test) p).run table)

/-- An operation and the rest, settled: the handler's answer to the operation, settled, and
then the rest from the table that it leaves. -/
theorem step (op : Operation I) (k : El I.carrier op.reply → Process I α) (table : Table I g) :
    settled g test fixed (perform op >>= k) table =
      (simulateQ (settling I fixed) ((checking I g test (.inl op)).run table) >>= fun r =>
        settled g test fixed (k r.1) r.2) := by
  unfold settled perform
  erw [simulateQ_run_query_bind, simulateQ_bind]

/-- An end, settled, is the same end. -/
theorem ends (which : Ending) (table : Table I g) :
    settled (α := α) g test fixed (exit which) table = exit which := by
  unfold settled exit
  erw [simulateQ_query_bind, StateT.run_bind]
  change simulateQ _ ((liftM (liftM ((signature I).query (.inr which)) :
    Process I (control.Range which)) : StateT _ (Process I) _).run table >>= _) = _
  erw [StateT.run_monadLift, bind_assoc, simulateQ_query_bind]
  congr 1
  funext impossible
  exact nomatch impossible

/-- A value, settled, is the value with the table. -/
theorem finish (x : α) (table : Table I g) :
    settled g test fixed (pure x) table = pure (x,table) := by
  simp only [settled, simulateQ_pure, StateT.run_pure]

/-- A value encoded at a type and decoded at the same type is the value. -/
theorem decoded {s t : GroundTy} (same : t = s) (x : El I.carrier s) :
    orEnd (I := I) (inScope (decode I.carrier t (encode I.carrier s x))) =
      pure (cast (congrArg (El I.carrier) same.symm) x) := by
  subst t
  rw [decode_encode]
  rfl

/-- The query of an end and the rest is the end. -/
theorem abort (e : Ending) (k : (signature I).Range (.inr e) → Process I α) :
    (liftM ((signature I).query (.inr e)) >>= k) = exit e := by
  unfold exit
  exact congrArg _ (funext fun x => nomatch x)

/-- A decision that is a result is accepted on the empty path only, where the result is
the value. -/
theorem immediate_pure {format : Opening.Format (List UInt8) (AnswerOf I) (EvidenceOf I g)}
    {valid : Occurrence I g → Prop} (r : Option α)
    (path : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : α) :
    Opening.immediate format valid (pure r) (Path.mapHeard .plain path) out ↔
      path = [] ∧ r = some out := by
  change Path.mapHeard (Heard.plain (Handle := ComOf I g)) path = [] ∧ r = some out ↔ _
  simp [Path.mapHeard]

end Demonstrandum.Opening.Checking

/-! ## Lookup by absolute name and consumption of one occurrence -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {v : Vocabulary} {I : Interpretation v} {α : Type} {g : Grounds} {profile : Nat}
  {test : Occurrence I g → Process I Bool}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {valid : Occurrence I g → Prop} [DecidablePred valid]

/-- The value of an occurrence's chunk at a label: the answer and the evidence. -/
abbrev PairAt (g : Grounds) (I : Interpretation v) (l : OracleLabel) :=
  El I.carrier (g.occurrence (v := v) l)

/-- The check of an occurrence heard: where it is valid, the rest at the answer; otherwise a
rejection. -/
def nextCheck (valid : Occurrence I g → Prop) [DecidablePred valid]
    (l : OracleLabel) (com : ComOf I g l) (p : QueryPosition I l)
    (k : AnswerOf I l → Process I α) (r : PairAt g I l) : Process I α :=
  if valid ⟨l,com,p,r.1,r.2.1⟩ then k r.1 else exit .reject

/-- **A query, settled**: a name past the table, or a handle of another label, is a
rejection; otherwise the occurrence is heard at the label and checked, and the rest goes on at
its answer. -/
theorem checking_query (tests : Tests I g test fixed valid)
    (op : Operation I) (k : El I.carrier op.reply → Process I α)
    (table : Table I g) {key : Key} (query : op.declaration.key = .ofKind key .query)
    {l : OracleLabel} {name : Nat} {p : QueryPosition I l}
    (asked : op.query? = some ⟨l,name,p⟩)
    (same : op.reply = l.answer v) :
    settled g test fixed (perform op >>= k) table =
      match table[name]? with
      | none => exit .reject
      | some ⟨found, com⟩ =>
        if eq : found = l then
          receiveAt I (g.occurrence (v := v) l) >>= nextCheck valid l (eq ▸ com) p
            (fun reply => settled g test fixed
              (k (cast (congrArg (El I.carrier) same.symm) reply)) table)
        else exit .reject := by
  rw [step]
  simp only [checking, StateT.run_mk, query, asked]
  cases lookup : table[name]? with
  | none => rw [settles_end, exit_bind]
  | some found =>
    obtain ⟨found, com⟩ := found
    by_cases eq : found = l
    · subst found
      simp only [↓reduceDIte, simulateQ_bind, (receives fixed _).1, bind_assoc]
      refine bind_congr fun pair => ?_
      rw [tests ⟨l,com,p,pair.1,pair.2.1⟩, pure_bind]
      unfold nextCheck
      by_cases ok : valid ⟨l,com,p,pair.1,pair.2.1⟩
      · simp only [ok, ↓reduceIte, decide_true, decoded same, simulateQ_pure, pure_bind]
      · simp only [ok, ↓reduceIte, decide_false, Bool.false_eq_true, settles_end, exit_bind]
    · simp only [eq, ↓reduceDIte, settles_end, exit_bind]

/-- The check of an occurrence reaches a value exactly where the occurrence is valid and the
rest reaches it. -/
theorem next_ends (l : OracleLabel) (com : ComOf I g l) (p : QueryPosition I l)
    (k : AnswerOf I l → Process I α) (r : PairAt g I l)
    (path : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : α) :
    (hearingOfBy I (chunkReader I profile) (nextCheck valid l com p k r)).advance path =
      some (.done out) ↔
      valid ⟨l,com,p,r.1,r.2.1⟩ ∧
        (hearingOfBy I (chunkReader I profile) (k r.1)).advance path = some (.done out) := by
  by_cases yes : valid ⟨l,com,p,r.1,r.2.1⟩ <;>
    simp [nextCheck, yes, never]

end Demonstrandum.Opening.Checking

/-! ## A successful name lookup exposes exactly one immediate test -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {v : Vocabulary} {I : Interpretation v} {α : Type} {g : Grounds} {profile : Nat}
  {test : Occurrence I g → Process I Bool}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {valid : Occurrence I g → Prop}

/-- The queries of the theory, at a label, a commitment and a position. -/
abbrev WithCom (I : Interpretation v) (g : Grounds) :=
  Queries OracleLabel (ComOf I g) (QueryPosition I) (AnswerOf I)

/-- A query decided by position on a table: nothing at a name past the table or at a
handle of another label, and otherwise the theory's query at its commitment. -/
theorem lookup (table : Table I g) (l : OracleLabel) (n : Nat) (p : QueryPosition I l)
    (k : AnswerOf I l → OptionT (OracleComp (Asks I)) α) :
    (decideWith (byPosition table) (OptionT.lift
      (liftM ((Asks I).query ⟨l,n,p⟩)) >>= k)).run =
      match table[n]? with
      | none => pure none
      | some ⟨found, com⟩ =>
        if eq : found = l then
          liftM ((WithCom I g).query ⟨l,eq ▸ com,p⟩) >>= fun reply =>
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

/-- A query of the theory and the rest are accepted immediately exactly where the path
starts with a chunk that reads as a valid occurrence and the rest is accepted at its answer. -/
theorem immediate_next (exact) (l : OracleLabel) (com : ComOf I g l) (p : QueryPosition I l)
    (k : AnswerOf I l → OracleComp (WithCom I g) (Option α))
    (path : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : α) :
    Opening.immediate (occurrenceFormat I profile g exact) valid
      (liftM ((WithCom I g).query ⟨l,com,p⟩) >>= k) (Path.mapHeard .plain path) out ↔
    ∃ chunk tail, ∃ r : PairAt g I l, path = .heard chunk :: tail ∧
      chunkReader I profile _ chunk = some r ∧ valid ⟨l,com,p,r.1,r.2.1⟩ ∧
      Opening.immediate (occurrenceFormat I profile g exact) valid (k r.1)
        (Path.mapHeard .plain tail) out := by
  erw [Opening.immediate, OracleComp.construct_query_bind]
  cases path with
  | nil => simp [Path.mapHeard]
  | cons a rest =>
    cases a with
    | coin => simp [Path.mapHeard, Path.Step.map]
    | heard chunk =>
      cases h : chunkReader I profile (g.occurrence (v := v) l) chunk <;>
        simp [Path.mapHeard, Path.Step.map, occurrenceFormat, h, Opening.immediate]

end Demonstrandum.Opening.Checking

/-! ## A decision accepts exactly at the requested openings -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp
open Checking

variable {v : Vocabulary} (I : Interpretation v)

/-- **The decision under the handler that checks, from any table**: where it asks
queries of the kinds only, the hearing of chunks reaches a value and a table exactly where the
table is unchanged and the theory accepts the decision, answered by position on the table,
immediately on the chunks as plain messages. -/
theorem checked_decision_table (profile : Nat) (g : Grounds) (exact) (said : g.Said I profile)
    (test : Occurrence I g → Process I Bool) (fixed) (valid : Occurrence I g → Prop)
    [DecidablePred valid] (tests : Tests I g test fixed valid)
    (keys : List Key) {α : Type} (program : Process I α)
    (only : Effects.Only (keys.map (.ofKind · .query)) program)
    (table after : Handles OracleLabel (ComOf I g))
    (path : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : α) :
    (checkedHearing I profile g test fixed program table).advance path =
        some (.done (out, after)) ↔ after = table ∧
      Opening.immediate (occurrenceFormat I profile g exact) valid
        (decideWith (byPosition table) (decidingOf I program)).run
        (Path.mapHeard .plain path) out := by
  unfold checkedHearing
  change (hearingOfBy I (chunkReader I profile)
      (settled g test fixed program table)).advance path = _ ↔ _
  induction program using OracleComp.inductionOn generalizing path with
  | pure x =>
    rw [finish, hearingOfBy_pure, returned, decidingOf_pure, decideWith_pure]
    change _ ↔ _ ∧ Opening.immediate _ _ (pure (some x)) _ _
    rw [immediate_pure]
    simp only [Prod.mk.injEq, Option.some.injEq]
    grind
  | query_bind q k ih =>
    cases q with
    | inr e =>
      rw [abort, ends, hearingOfBy_exit, decidingOf_exit, decideWith_failure]
      change _ ↔ _ ∧ Opening.immediate _ _ (pure none) _ _
      rw [immediate_pure]
      simp [never]
    | inl op =>
      obtain ⟨key, _, atKey⟩ := List.mem_map.mp only.1
      have query : op.declaration.key = .ofKind key .query := atKey.symm
      obtain ⟨⟨l,n,p⟩,same,asked,decides⟩ := decidingAt_query I op
        (fun r => decidingOf I (k r)) query
      have decideStep : decidingOf I (perform op >>= k) = _ := decides
      erw [checking_query tests op k table query asked same, decideStep, lookup]
      cases lookupAt : table[n]? with
      | none =>
        rw [hearingOfBy_exit, immediate_pure]
        simp [never]
      | some entry =>
        obtain ⟨found,com⟩ := entry
        by_cases eq : found = l
        · subst found
          simp only [↓reduceDIte]
          rw [receive_ends _ _ (said.occurrence l), immediate_next]
          simp only [next_ends]
          have later := fun x => ih x (only.2 x)
          constructor
          · rintro ⟨b,t,x,e,h,a,r⟩
            obtain ⟨sameTable, tail⟩ := (later _ t).mp r
            exact ⟨sameTable,b,t,x,e,h,a,tail⟩
          · rintro ⟨sameTable,b,t,x,e,h,a,tail⟩
            exact ⟨b,t,x,e,h,a,(later _ t).mpr ⟨sameTable,tail⟩⟩
        · simp only [eq, ↓reduceDIte, hearingOfBy_exit, never, immediate_pure,
            reduceCtorEq, and_false]

/-- **The checked decision**: a decision that asks queries of the kinds only, under the
handler that checks, reaches a value exactly where the theory accepts it immediately on the
chunks, answered by position on the table of commitments. -/
theorem checked_decision (profile : Nat) (g : Grounds) (exact) (said : g.Said I profile)
    (test : Occurrence I g → Process I Bool) (fixed) (valid : Occurrence I g → Prop)
    [DecidablePred valid] (tests : Tests I g test fixed valid)
    (keys : List Key) {α : Type} (program : Process I α)
    (only : Effects.Only (keys.map (.ofKind · .query)) program)
    (table : Handles OracleLabel (ComOf I g))
    (path : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : α) :
    (checkedHearing I profile g test fixed program table).advance path = some (.done (out, table)) ↔
      Opening.immediate (occurrenceFormat I profile g exact) valid
        (decideWith (byPosition table) (decidingOf I program)).run
        (Path.mapHeard .plain path) out := by
  exact (checked_decision_table I profile g exact said test fixed valid tests keys
    program only table table path out).trans (and_iff_right rfl)

end Demonstrandum.Opening

end
