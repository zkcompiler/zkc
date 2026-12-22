module

public import Demonstrandum.Source.Compose
public import Demonstrandum.Theory.Compose.InStep

/-!
# What is kept of what has been heard

A decision asks positions of messages that were heard. So its meaning at a point of a
description is read at what is kept there of what has been heard.

A *keeping* (`Keeping`) says what a program hears of a message at what is kept, what is kept
after the message, and which queries what is kept answers. The answers are partial: a query of
a message that was not heard has none. The one law is that what is answered stays answered, with
the same answer, as more is heard (`Keeping.grows`). Two keepings are used:

- the payloads heard (`payloadsHeard`): what is kept is the table of handles heard, a program
  hears the position of a handle in it, and a query reads the payload at its name;
- answers fixed beforehand (`fixedAnswers`): nothing is kept, and every query is answered.

A hearing at a keeping (`Hearing.keeping`) ends with what it gave and what is kept; at the
payloads heard it is the theory's positioned hearing (`keeping_payloadsHeard`).

A process read as deciding at partial answers (`judgedBy`) has one of three outcomes: a value,
a rejection, or a query that has no answer. The third is no verdict: more may be heard. A reading
is *settled* (`Settled`) where it is one of the first two, and a settled reading is the same at
every later point (`judgedBy_mono`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

section Hearings

variable {Kept Message Inner CoinType : Type} {Coin : CoinType → Type} {View Later : Type}

/-- **A hearing at what is kept**: a message is heard as `hears` gives it at what is kept, and
what is kept after it is `after`. It ends with its transcript and what is kept. -/
def Hearing.keeping (hears : Kept → Message → Inner) (after : Kept → Message → Kept) :
    Kept → Hearing Inner CoinType Coin View → Hearing Message CoinType Coin (View × Kept)
  | kept, .done view => .done (view, kept)
  | _, .reject => .reject
  | kept, .hear next => .hear fun message =>
    Hearing.keeping hears after (after kept message) (next (hears kept message))
  | kept, .coin type next => .coin type fun value => Hearing.keeping hears after kept (next value)

variable (hears : Kept → Message → Inner) (after : Kept → Message → Kept)

/-- A hearing and then another, at what is kept: the second starts at what the first keeps. -/
theorem Hearing.keeping_bind (next : View → Hearing Inner CoinType Coin Later) :
    (hearing : Hearing Inner CoinType Coin View) → (kept : Kept) →
    (hearing.bind next).keeping hears after kept =
      (hearing.keeping hears after kept).bind fun ended =>
        (next ended.1).keeping hears after ended.2
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear inner, kept => congrArg Hearing.hear (funext fun message =>
      Hearing.keeping_bind next (inner (hears kept message)) (after kept message))
  | .coin type inner, kept => congrArg (Hearing.coin type) (funext fun value =>
      Hearing.keeping_bind next (inner value) kept)

/-- A hearing with its transcript through a function, at what is kept. -/
theorem Hearing.keeping_map (change : View → Later) (hearing : Hearing Inner CoinType Coin View)
    (kept : Kept) :
    (hearing.map change).keeping hears after kept =
      (hearing.keeping hears after kept).map fun ended => (change ended.1, ended.2) := by
  rw [Hearing.map_eq_bind, Hearing.keeping_bind, Hearing.map_eq_bind]
  rfl

/-- What is kept at each end is related to what was kept at the start, by a relation that holds
of a point with itself, and of the start with an end where it holds after a message. -/
theorem Hearing.keeping_related {related : Kept → Kept → Prop} (same : ∀ kept, related kept kept)
    (step : ∀ kept message last, related (after kept message) last → related kept last) :
    (hearing : Hearing Inner CoinType Coin View) → (kept : Kept) →
    Hearing.InStep (fun ended other => ended = other ∧ related kept ended.2)
      (hearing.keeping hears after kept) (hearing.keeping hears after kept)
  | .done _, kept => .done ⟨rfl, same kept⟩
  | .reject, _ => .reject
  | .hear inner, kept => .hear fun message =>
      (Hearing.keeping_related same step (inner (hears kept message))
        (after kept message)).weaken fun _ _ ⟨equal, holds⟩ => ⟨equal, step _ _ _ holds⟩
  | .coin type inner, kept => .coin type fun value =>
      Hearing.keeping_related same step (inner value) kept

/-- Hearings in step are in step at what is kept, and keep the same. -/
theorem Hearing.InStep.keeping {related : View → Later → Prop}
    {first : Hearing Inner CoinType Coin View} {second : Hearing Inner CoinType Coin Later}
    (inStep : Hearing.InStep related first second) (kept : Kept) :
    Hearing.InStep (fun ended other => related ended.1 other.1 ∧ ended.2 = other.2)
      (first.keeping hears after kept) (second.keeping hears after kept) := by
  induction inStep generalizing kept with
  | done holds => exact .done ⟨holds, rfl⟩
  | reject => exact .reject
  | hear _ ih => exact .hear fun message => ih (hears kept message) (after kept message)
  | coin type _ ih => exact .coin type fun value => ih value kept

end Hearings

end

end Demonstrandum

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

/-! ## Partial answers -/

/-- What answers the queries of a decision where not every message has been heard: none at a
query of a message that has not. -/
abbrev Known (I : Interpretation v) := QueryImpl (Asks I) Option

/-- Whatever the first answers the second answers, alike. -/
def Known.Grows (first second : Known I) : Prop :=
  ∀ asked answer, first asked = some answer → second asked = some answer

theorem Known.Grows.refl (known : Known I) : known.Grows known := fun _ _ found => found

theorem Known.Grows.trans {first second third : Known I} (left : first.Grows second)
    (right : second.Grows third) : first.Grows third :=
  fun asked answer found => right asked answer (left asked answer found)

variable (I) in
/-- **A process read as deciding at partial answers**: the value that it ends with, a rejection
where it ends with none, and nothing where it asks what has no answer. -/
def judgedBy (known : Known I) (process : Process I α) : OptionT Option α :=
  OptionT.mk (simulateQ known (decidingOf I process).run)

variable {known later : Known I}

@[simp] theorem judgedBy_pure (value : α) : judgedBy I known (pure value : Process I α) =
    pure value := by
  simp [judgedBy]
  rfl

@[simp] theorem judgedBy_exit (which : Ending) :
    judgedBy I known (exit which : Process I α) = failure := by
  simp [judgedBy]
  rfl

theorem judgedBy_bind (process : Process I α) (next : α → Process I β) :
    judgedBy I known (process >>= next) =
      judgedBy I known process >>= fun value => judgedBy I known (next value) := by
  apply OptionT.ext
  simp only [judgedBy, decidingOf_bind, OptionT.run_bind, Option.elimM, simulateQ_bind,
    OptionT.run_mk]
  refine congrArg _ (funext fun found => ?_)
  cases found with
  | none => simp
  | some value => rfl

/-- A decision that asks a query with an answer goes on at the answer. -/
theorem simulateQ_asked {asked : OracleQuery I} {answer : AnswerOf I asked.1}
    (answered : known asked = some answer)
    (after : AnswerOf I asked.1 → OptionT (OracleComp (Asks I)) α) :
    simulateQ known (OptionT.lift (liftM ((Asks I).query asked)) >>= after).run =
      simulateQ known (after answer).run := by
  simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, simulateQ_bind, simulateQ_query,
    OracleQuery.cont_query, OracleQuery.input_query, id_map, answered]
  rfl

/-- **A reading is settled** where it is a value or a rejection: it asks nothing that has no
answer. -/
def Settled (reading : OptionT Option α) : Prop := reading.run ≠ none

/-- What a computation gives where every query has an answer it gives where more is answered. -/
theorem simulateQ_mono (grows : known.Grows later) (computation : OracleComp (Asks I) α)
    {value : α} (found : simulateQ known computation = some value) :
    simulateQ later computation = some value := by
  induction computation using OracleComp.inductionOn with
  | pure other => exact found
  | query_bind asked rest ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map] at found ⊢
    obtain ⟨answer, answered, rest⟩ := Option.bind_eq_some_iff.mp found
    exact Option.bind_eq_some_iff.mpr ⟨answer, grows _ _ answered, ih answer rest⟩

/-- **A settled reading is the same as more is heard.** -/
theorem judgedBy_mono (grows : known.Grows later) {process : Process I α}
    (settled : Settled (judgedBy I known process)) :
    judgedBy I later process = judgedBy I known process := by
  obtain ⟨outcome, found⟩ := Option.ne_none_iff_exists'.mp settled
  apply OptionT.ext
  rw [found]
  exact simulateQ_mono grows _ found

/-- **What a reading judges**: a value where a condition holds, and a rejection where it does
not. So it is settled. -/
def Judges (reading : OptionT Option α) (accepts : Prop) (value : α) : Prop :=
  (accepts → reading = pure value) ∧ (¬ accepts → reading = failure)

section Judges

variable {reading : OptionT Option α} {accepts other : Prop} {value : α}

theorem Judges.settled (judges : Judges reading accepts value) : Settled reading := by
  by_cases holds : accepts
  · rw [judges.1 holds]
    exact Option.some_ne_none _
  · rw [judges.2 holds]
    exact Option.some_ne_none _

/-- What is judged is accepted, with the value, exactly where the condition holds. -/
theorem Judges.iff (judges : Judges reading accepts value) (result : α) :
    reading = pure result ↔ accepts ∧ result = value := by
  by_cases holds : accepts
  · rw [judges.1 holds]
    constructor
    · intro same
      have inside : (some (some value) : Option (Option α)) = some (some result) :=
        congrArg OptionT.run same
      exact ⟨holds, by simpa using inside.symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  · rw [judges.2 holds]
    refine ⟨fun same => ?_, fun accepted => absurd accepted.1 holds⟩
    have inside : (some none : Option (Option α)) = some (some result) :=
      congrArg OptionT.run same
    simp at inside

/-- A settled reading judges a condition where it gives the value exactly there. -/
theorem Judges.of_iff (settled : Settled reading)
    (same : ∀ result, reading = pure result ↔ accepts ∧ result = value) :
    Judges reading accepts value := by
  refine ⟨fun holds => (same value).mpr ⟨holds, rfl⟩, fun fails => ?_⟩
  obtain ⟨outcome, found⟩ := Option.ne_none_iff_exists'.mp settled
  cases outcome with
  | none => exact OptionT.ext found
  | some result => exact absurd ((same result).mp (OptionT.ext found)).1 fails

theorem Judges.congr (judges : Judges reading accepts value) (same : accepts ↔ other) :
    Judges reading other value :=
  ⟨fun holds => judges.1 (same.mpr holds), fun fails => judges.2 fun holds => fails (same.mp holds)⟩

/-- One reading and then another judge both conditions; the second is owed where the first
accepts. -/
theorem Judges.bind {next : α → OptionT Option β} {last : β} (left : Judges reading accepts value)
    (right : accepts → Judges (next value) other last) :
    Judges (reading >>= next) (accepts ∧ other) last := by
  by_cases holds : accepts
  · rw [left.1 holds, pure_bind]
    exact (right holds).congr ⟨fun also => ⟨holds, also⟩, fun both => both.2⟩
  · rw [left.2 holds]
    exact ⟨fun both => absurd both.1 holds, fun _ => rfl⟩

theorem Judges.pure (value : α) : Judges (pure value) True value :=
  ⟨fun _ => rfl, fun fails => absurd trivial fails⟩

theorem Judges.map (judges : Judges reading accepts value) (change : α → β) :
    Judges (change <$> reading) accepts (change value) := by
  rw [map_eq_bind_pure_comp]
  exact (judges.bind (next := Pure.pure ∘ change) fun _ => .pure _).congr
    ⟨fun both => both.1, fun holds => ⟨holds, trivial⟩⟩

theorem Judges.mono {process : Process I α} (grows : known.Grows later)
    (judges : Judges (judgedBy I known process) accepts value) :
    Judges (judgedBy I later process) accepts value :=
  (judgedBy_mono grows judges.settled).symm ▸ judges

end Judges

/-! ## Keepings -/

/-- **What is kept of what has been heard**: what a program hears of a message, what is kept
after it, and the queries that what is kept answers. What is answered stays answered, alike, as
more is heard. -/
structure Keeping (I : Interpretation v) (Inner Message Kept : Type) where
  /-- What a program hears of a message. -/
  hears : Kept → Message → Inner
  /-- What is kept after a message. -/
  after : Kept → Message → Kept
  /-- What answers the queries of a decision at what is kept. -/
  answers : Kept → Known I
  /-- What is answered stays answered, with the same answer. -/
  grows : ∀ kept message, (answers kept).Grows (answers (after kept message))

variable {Inner Message Kept View : Type}

/-- A hearing of a program at what is kept. -/
abbrev Keeping.hearing (keeping : Keeping I Inner Message Kept) (kept : Kept)
    (hearing : Hearing Inner (CoinTypeOf v) (CoinOf I) View) :
    Hearing Message (CoinTypeOf v) (CoinOf I) (View × Kept) :=
  hearing.keeping keeping.hears keeping.after kept

theorem Keeping.hearing_bind {Later : Type} (keeping : Keeping I Inner Message Kept) (kept : Kept)
    (hearing : Hearing Inner (CoinTypeOf v) (CoinOf I) View)
    (next : View → Hearing Inner (CoinTypeOf v) (CoinOf I) Later) :
    keeping.hearing kept (hearing.bind next) =
      (keeping.hearing kept hearing).bind fun ended => keeping.hearing ended.2 (next ended.1) :=
  Hearing.keeping_bind _ _ next hearing kept

theorem Keeping.hearing_map {Later : Type} (keeping : Keeping I Inner Message Kept) (kept : Kept)
    (hearing : Hearing Inner (CoinTypeOf v) (CoinOf I) View) (change : View → Later) :
    keeping.hearing kept (hearing.map change) =
      (keeping.hearing kept hearing).map fun ended => (change ended.1, ended.2) :=
  Hearing.keeping_map _ _ change hearing kept

/-- **What is answered at the start of a hearing is answered at each of its ends.** -/
theorem Keeping.grows_hearing (keeping : Keeping I Inner Message Kept) (kept : Kept)
    (hearing : Hearing Inner (CoinTypeOf v) (CoinOf I) View) :
    Hearing.InStep (fun ended other =>
        ended = other ∧ (keeping.answers kept).Grows (keeping.answers ended.2))
      (keeping.hearing kept hearing) (keeping.hearing kept hearing) :=
  Hearing.keeping_related _ _ (related := fun first last =>
      (keeping.answers first).Grows (keeping.answers last)) (fun _ => .refl _)
    (fun kept message _ grown => (keeping.grows kept message).trans grown) hearing kept

/-- Answers fixed beforehand: nothing is kept. -/
def fixedAnswers (Message : Type) (answers : QueryImpl (Asks I) Id) :
    Keeping I Message Message Unit where
  hears _ message := message
  after _ _ := ()
  answers _ := ⟨fun asked => some (answers asked)⟩
  grows _ _ _ _ found := found

/-- The queries that a table of handles answers: a position of the payload at the name, where a
handle of the label is there. -/
def tableAnswers {Label : Type} [DecidableEq Label] {Salt Payload Position Reply : Label → Type}
    (read : (label : Label) → Payload label → Position label → Reply label)
    (table : Handles Label (Salted Salt Payload)) :
    QueryImpl (Queries Label (Name Label) Position Reply) Option :=
  ⟨fun asked =>
    match table[asked.2.1]? with
    | some ⟨label, handle⟩ =>
      if same : label = asked.1 then some (read asked.1 (same ▸ handle).2 asked.2.2) else none
    | none => none⟩

/-- **The payloads heard**: what is kept is the table of the handles heard, a program hears the
position of a handle in it, and a query reads the payload at its name. -/
def payloadsHeard (Plain : Type) (Salt : OracleLabel → Type) {Payload : OracleLabel → Type}
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label) :
    Keeping I (Heard Plain OracleLabel (Name OracleLabel))
      (Heard Plain OracleLabel (Salted Salt Payload))
      (Handles OracleLabel (Salted Salt Payload)) where
  hears table message := message.named table.length
  after table message := table ++ Heard.handles [message]
  answers table := tableAnswers read table
  grows table message asked answer found := by
    simp only [tableAnswers] at found ⊢
    cases here : table[asked.2.1]? with
    | none => simp [here] at found
    | some held =>
      have inside := (List.getElem?_eq_some_iff.mp here).1
      rw [List.getElem?_append_left inside, here]
      simpa only [here] using found

/-- **A hearing at the payloads heard is the theory's positioned hearing.** -/
theorem keeping_payloadsHeard {Plain : Type} {Salt Payload : OracleLabel → Type}
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label) :
    (hearing : Hearing (Heard Plain OracleLabel (Name OracleLabel)) (CoinTypeOf v) (CoinOf I)
      View) → (table : Handles OracleLabel (Salted Salt Payload)) →
    (payloadsHeard Plain Salt read).hearing table hearing = hearing.positioned table
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, table => congrArg Hearing.hear (funext fun message =>
      keeping_payloadsHeard read (next (message.named table.length)) _)
  | .coin type next, table => congrArg (Hearing.coin type) (funext fun value =>
      keeping_payloadsHeard read (next value) table)

/-- A hearing at answers fixed beforehand is the hearing. -/
theorem keeping_fixedAnswers (answers : QueryImpl (Asks I) Id) :
    (hearing : Hearing Message (CoinTypeOf v) (CoinOf I) View) → (kept : Unit) →
    (fixedAnswers Message answers).hearing kept hearing = hearing.map fun view => (view, ())
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, _ => congrArg Hearing.hear (funext fun message =>
      keeping_fixedAnswers answers (next message) ())
  | .coin type next, _ => congrArg (Hearing.coin type) (funext fun value =>
      keeping_fixedAnswers answers (next value) ())

/-- A decision at answers fixed beforehand is settled, and is the reading of the decision at
them. -/
theorem judgedBy_fixedAnswers (answers : QueryImpl (Asks I) Id) (kept : Unit)
    (process : Process I α) :
    judgedBy I ((fixedAnswers Message answers).answers kept) process =
      OptionT.mk (some (answeredBy I answers process)) := by
  apply OptionT.ext
  simp only [judgedBy, answeredBy, OptionT.run_mk]
  generalize (decidingOf I process).run = computation
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind asked rest ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact ih _

end

end Demonstrandum.Source
