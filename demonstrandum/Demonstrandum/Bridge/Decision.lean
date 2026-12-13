module

public import Demonstrandum.Bridge.Reading
public import Demonstrandum.Bridge.Store
import Demonstrandum.Bridge.Worlds
public import Demonstrandum.Semantics.Spec.Exits

/-!
# A decision at a table of messages

The ideal interaction answers queries at positions in a table of salted payloads.
The store answers them at positions in the messages sent. Erase the salts, keeping
the order and labels. If the decision only queries messages present there, the two
give the same observation, including rejection and the absence of a verdict.

The access condition follows the actual answers, so it also covers adaptive decisions.
Conversely, ideal acceptance with a value recovers both valid reads at the table
and that same value in the store. The comparison does not establish how the table
or view was obtained. In particular, the hearing
process and the deployment must still agree on the names and contents of the handles.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {α β : Type}
  {Salt : OracleLabel → Type}

/-- A transcript's handles as a store state. Each occurrence still has its own position. -/
@[expose] def Sent.ofHandles (table : Handles OracleLabel (Salted Salt (PayloadOf I))) :
    List (Sent I) :=
  table.map fun message => ⟨message.1, message.2.2⟩

/-- A decision uses only queries into this store. Only the continuation at the actual
answer needs to use the store correctly. Both written exits and a fault are observable. -/
inductive ReadsFrom (sent : List (Sent I)) : Process I α → Prop where
  | pure (value : α) : ReadsFrom sent (Pure.pure value)
  | exit (which : Ending) : ReadsFrom sent (Demonstrandum.exit which)
  | query {op : Operation I} {request : OracleQuery I}
      (asked : op.query? = some request) {payload : PayloadOf I request.1}
      (held : sent[request.2.1]? = some ⟨request.1, payload⟩)
      {rest : El I.carrier op.reply → Process I α}
      (next : ReadsFrom sent (rest (op.storedReply asked payload))) :
      ReadsFrom sent (perform op >>= rest)

/-- A rejected decision has no output. A stop or a fault has the output `none`. -/
@[expose] def decisionResult : Except Ending α → Option (Option α)
  | .ok value => some (some value)
  | .error .reject => none
  | .error .stop | .error .fault => some none

end

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {α β : Type}
  {Salt : OracleLabel → Type} (table : Handles OracleLabel (Salted Salt (PayloadOf I)))

private theorem stored {label : OracleLabel} {name : Nat} {payload : PayloadOf I label}
    (held : (Sent.ofHandles table)[name]? = some ⟨label, payload⟩) :
    ∃ salt, table[name]? = some ⟨label, salt, payload⟩ := by
  rw [Sent.ofHandles, List.getElem?_map, Option.map_eq_some_iff] at held
  obtain ⟨⟨other, salt, body⟩, found, equal⟩ := held
  cases equal
  exact ⟨salt, found⟩

private theorem read_at {request : OracleQuery I} {payload : PayloadOf I request.1}
    (held : (Sent.ofHandles table)[request.2.1]? = some ⟨request.1, payload⟩) :
    simulateQ (reads I.read) (byPosition (Reply := AnswerOf I) table request).run =
      pure (some (I.read request.1 payload request.2.2)) := by
  obtain ⟨salt, found⟩ := stored table held
  simp [byPosition, found, reads]
  rfl

private def answerDecision (computation : OptionT (OracleComp (Asks I)) (Option α)) :
    Option (Option α) :=
  (simulateQ (reads I.read) (decideWith (byPosition table) computation).run).run

private theorem answer_query {request : OracleQuery I} {payload : PayloadOf I request.1}
    (held : (Sent.ofHandles table)[request.2.1]? = some ⟨request.1, payload⟩)
    (rest : AnswerOf I request.1 → OptionT (OracleComp (Asks I)) (Option α)) :
    answerDecision table ((OptionT.lift (liftM ((Asks I).query request))) >>= rest) =
      answerDecision table (rest (I.read request.1 payload request.2.2)) := by
  simp [answerDecision, decideWith, OptionT.run_bind, Option.elimM, read_at table held]

private theorem answered_perform {op : Operation I} {request : OracleQuery I}
    (asked : op.query? = some request) {payload : PayloadOf I request.1}
    (held : (Sent.ofHandles table)[request.2.1]? = some ⟨request.1, payload⟩)
    (rest : El I.carrier op.reply → Process I α) :
    answerDecision table (decidingOf I (perform op >>= rest)) =
      answerDecision table (decidingOf I (rest (op.storedReply asked payload))) := by
  obtain ⟨_, query⟩ := op.key_of_query asked
  obtain ⟨r, same, found, step⟩ := decidingAt_query I op (fun x => decidingOf I (rest x)) query
  rw [asked, Option.some.injEq] at found
  subst r
  change answerDecision table (decidingAt I op (fun x => decidingOf I (rest x))) = _
  rw [step, answer_query table held]
  rfl

private theorem absent_query {request : OracleQuery I}
    (absent : ¬ ∃ payload : PayloadOf I request.1,
      (Sent.ofHandles table)[request.2.1]? = some ⟨request.1, payload⟩)
    (rest : AnswerOf I request.1 → OptionT (OracleComp (Asks I)) (Option α)) :
    answerDecision table ((OptionT.lift (liftM ((Asks I).query request))) >>= rest) = none := by
  have rejects : simulateQ (reads I.read) (byPosition (Reply := AnswerOf I) table request).run =
      pure none := by
    cases found : table[request.2.1]? with
    | none => simp [byPosition, found]
    | some message =>
      obtain ⟨label, salt, payload⟩ := message
      by_cases same : label = request.1
      · subst label
        exact (absent ⟨payload, by rw [Sent.ofHandles, List.getElem?_map, found]; rfl⟩).elim
      · simp [byPosition, found, same]
  simp [answerDecision, decideWith, OptionT.run_bind, Option.elimM, rejects]

private theorem access_of_answer {process : Process I α} {value : α}
    (success : answerDecision table (decidingOf I process) = some (some value)) :
    ReadsFrom (Sent.ofHandles table) process := by
  induction process using OracleComp.inductionOn with
  | pure value => exact .pure _
  | query_bind node rest ih =>
    rcases node with op | which
    · change answerDecision table (decidingAt I op (fun x => decidingOf I (rest x))) = _ at success
      cases asked : op.query? with
      | none =>
        rw [decidingAt, asked] at success
        cases success
      | some request =>
        by_cases here : ∃ payload : PayloadOf I request.1,
            (Sent.ofHandles table)[request.2.1]? = some ⟨request.1, payload⟩
        · obtain ⟨payload, held⟩ := here
          refine .query asked held (ih (op.storedReply asked payload) ?_)
          exact (answered_perform table asked held rest).symm.trans success
        · obtain ⟨_, key⟩ := op.key_of_query asked
          obtain ⟨r, _, found, step⟩ :=
            decidingAt_query I op (fun x => decidingOf I (rest x)) key
          rw [asked, Option.some.injEq] at found
          subst r
          rw [step, absent_query table here] at success
          contradiction
    · cases which <;> cases success

private theorem at_append {sent later : List (Sent I)} {name : Nat} {message : Sent I}
    (held : sent[name]? = some message) :
    (sent ++ later)[name]? = some message := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp held
  rw [List.getElem?_append_left inside, held]

private theorem runDecision {sent : List (Sent I)} {process : Process I α}
    (access : ReadsFrom sent process) :
    ∃ result,
      (∀ later, ((World.store I).runIn (confine I (storeKeys vocabulary) process)).run
        (sent ++ later) = pure (result, sent ++ later)) ∧
      ∀ {S : OracleLabel → Type} (handles : Handles OracleLabel (Salted S (PayloadOf I))),
        sent.IsPrefix (Sent.ofHandles handles) →
        answerDecision handles (decidingOf I process) = decisionResult result := by
  induction access with
  | pure value =>
    refine ⟨.ok value, ?_, fun _ _ => rfl⟩
    intro later
    rw [World.runIn_confine_pure]
    rfl
  | exit which =>
    refine ⟨.error which, ?_, ?_⟩
    · intro later
      rw [World.runIn_confine_exit]
      rfl
    · intro _ _ _
      cases which <;> rfl
  | @query op request asked payload held rest _ earlier =>
    obtain ⟨result, ran, answered⟩ := earlier
    refine ⟨result, ?_, ?_⟩
    · intro later
      rw [World.runIn_confine_perform_bind _ op (Operation.within_store asked)]
      erw [StateT.run_bind]
      erw [World.store_read asked (at_append (later := later) held)]
      exact ran later
    · intro S handles initial
      obtain ⟨later, same⟩ := initial
      have found : (Sent.ofHandles handles)[request.2.1]? = some ⟨request.1, payload⟩ := by
        rw [← same]
        exact at_append held
      rw [answered_perform handles asked found, answered handles ⟨later, same⟩]

/-- A single query into a store, with the answer as its result. -/
public theorem ReadsFrom.perform {sent : List (Sent I)} {op : Operation I}
    {request : OracleQuery I} (asked : op.query? = some request)
    {payload : PayloadOf I request.1}
    (held : sent[request.2.1]? = some ⟨request.1, payload⟩) :
    ReadsFrom sent (Demonstrandum.perform op) := by
  rw [← bind_pure (Demonstrandum.perform op)]
  exact .query asked held (.pure _)

/-- Sequential decisions can use the same names. -/
public theorem ReadsFrom.bind {sent : List (Sent I)} {process : Process I α}
    {rest : α → Process I β} (first : ReadsFrom sent process)
    (next : ∀ value, ReadsFrom sent (rest value)) :
    ReadsFrom sent (process >>= rest) := by
  induction first with
  | pure value =>
    rw [pure_bind]
    exact next value
  | exit which =>
    rw [exit_bind]
    exact .exit which
  | query asked held _ hypothesis =>
    rw [bind_assoc]
    exact .query asked held hypothesis

/-- One outcome for every extension of the store and every corresponding table of handles,
whatever the salts. The real run consumes no randomness and leaves the state unchanged.
The ideal decision accepts exactly the outputs that read back from the outcome. -/
public theorem ReadsFrom.idealInteraction {Claim View : Type} {sent : List (Sent I)}
    (program : Claim → Process I View) (decision : Claim → View → Process I α)
    (claim : Claim) (view : View) (access : ReadsFrom sent (decision claim view)) :
    ∃ result,
      (∀ later, ((World.store I).runIn
        (confine I (storeKeys vocabulary) (decision claim view))).run (sent ++ later) =
          Pure.pure (result, sent ++ later)) ∧
      ∀ {S : OracleLabel → Type} (handles : Handles OracleLabel (Salted S (PayloadOf I))),
        sent.IsPrefix (Sent.ofHandles handles) → ∀ output,
        (idealInteraction I S program decision).accepts claim (some view, handles) output ↔
          decisionResult result = some output := by
  obtain ⟨result, ran, answered⟩ := runDecision access
  refine ⟨result, ran, ?_⟩
  intro S handles initial output
  change answerDecision handles (decidingOf I (decision claim view)) = some output ↔ _
  rw [answered handles initial]

/-- At a fixed view and table, returning a value in the ideal interaction is
equivalent to a successful store run with no unanswered read. No restriction on
the operation tree or on untaken branches is needed in the forward direction.
A missing verdict is deliberately outside this equivalence. -/
public theorem idealInteraction_accepts_value_iff {Claim View : Type}
    (program : Claim → Process I View) (decision : Claim → View → Process I α)
    (claim : Claim) (view : View) (value : α) :
    (idealInteraction I Salt program decision).accepts claim (some view, table) (some value) ↔
      ReadsFrom (Sent.ofHandles table) (decision claim view) ∧
        ((World.store I).runIn (confine I (storeKeys vocabulary) (decision claim view))).run
          (Sent.ofHandles table) = pure (.ok value, Sent.ofHandles table) := by
  have initial : (Sent.ofHandles table).IsPrefix (Sent.ofHandles table) :=
    ⟨[], List.append_nil _⟩
  constructor
  · intro accepts
    have access := access_of_answer table (process := decision claim view) (value := value) accepts
    obtain ⟨result, ran, observed⟩ :=
      access.idealInteraction program decision claim view
    have output := (observed table initial (some value)).mp accepts
    have equal : result = .ok value := by
      cases result with
      | ok => simpa [decisionResult] using output
      | error which => cases which <;> simp [decisionResult] at output
    refine ⟨access, ?_⟩
    rw [← equal, ← List.append_nil (Sent.ofHandles table)]
    exact ran []
  · rintro ⟨access, success⟩
    obtain ⟨result, ran, observed⟩ :=
      access.idealInteraction program decision claim view
    have run : ((World.store I).runIn
        (confine I (storeKeys vocabulary) (decision claim view))).run (Sent.ofHandles table) =
        pure (result, Sent.ofHandles table) := by
      rw [← List.append_nil (Sent.ofHandles table)]
      exact ran []
    have equal : (.ok value : Except Ending α) = result :=
      congrArg Prod.fst ((OracleComp.pure_inj _ _).mp (success.symm.trans run))
    apply (observed table initial _).mpr
    rw [← equal]
    rfl

/-- Counting any output gives non-rejection. Requiring an actual value gives acceptance.
These are the two event projections of the decision, even when it stops or faults. -/
public theorem decisionResult_observations (result : Except Ending α)
    (allows : Option α → Prop)
    (observed : ∀ output, allows output ↔ decisionResult result = some output) :
    (notRejected result = true ↔ ∃ output, allows output) ∧
      (accepts result = true ↔ ∃ value, allows (some value)) := by
  cases result with
  | ok value => simp [observed, decisionResult, notRejected, accepts, verdict]
  | error which =>
    cases which <;> simp [observed, decisionResult, notRejected, accepts, verdict]

end Demonstrandum
