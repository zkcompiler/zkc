module

public import Demonstrandum.Source.Compose
public import Demonstrandum.Bridge.Total
public import Demonstrandum.Bridge.Transport

/-!
# Code that cannot stop ends with a verdict

A process of code ends with a stop only where the code asks for one: an exit `stop`, a guarded
function outside its domain, a natural with no strict value. Code that the check of totality
admits (`Quod.Datum.Resolved.stopFree`) asks for none, so no path of its meaning ends with a
stop, whatever replies what it performs gets (`Demonstrandum.meaning_neverStops`, owed). With
the law of
checked code, under which no path of its meaning ends with a fault, every path ends with its
value or a rejection (`endsByVerdict_of_safe`): the program that hears ends with a verdict, as
the line asks of it.

A process that performs no operation ends at once, with its value or an end
(`eq_orEnd_of_only`); read as deciding, with what it asks answered, it gives its value, and
nothing at an end (`answeredBy_orEnd`). So a decision that performs nothing, ends with no fault
and no stop, and does not reject, gives its value (`answeredBy_of_not_reject`).

A process whose values are good, read as a hearing at any reader, ends every path that it
follows to an end with a good transcript (`Safe.done_of_advance`): a transcript that the
hearer of checked code reaches reads at the hearer's result.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## No stop -/

/-- **A safe process that never stops ends with a verdict**: every end of it is its value or a
rejection. -/
theorem endsByVerdict_of_safe {α : Type} {allowed : Operation I → Prop} {good : α → Prop}
    {process : Process I α} (safe : Safe I allowed good process) (never : NeverStops process) :
    EndsByVerdict process := by
  induction process using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind asked rest ih =>
    cases asked with
    | inl operation => exact fun reply => ih reply (safe.2 reply) (never reply)
    | inr which =>
      change which = .reject
      have notFault : which ≠ .fault := safe
      have notStop : which ≠ .stop := never
      cases which
      · rfl
      · exact absurd rfl notStop
      · exact absurd rfl notFault

/-! ## A process that performs nothing -/

/-- A process that performs no operation is its value or an end. -/
theorem eq_orEnd_of_only {α : Type} {process : Process I α} (only : Effects.Only [] process) :
    ∃ outcome, process = orEnd outcome := by
  induction process using OracleComp.inductionOn with
  | pure value => exact ⟨.ok value, rfl⟩
  | query_bind asked rest _ =>
    cases asked with
    | inl operation => exact absurd only.1 (List.not_mem_nil)
    | inr which =>
      exact ⟨.error which, eq_exit_of_exitAt rfl⟩

/-- Read as deciding, with what it asks answered, a value or an end is its value, and nothing
at an end. -/
theorem answeredBy_orEnd (answers : QueryImpl (Asks I) Id) {α : Type}
    (outcome : Except Ending α) :
    answeredBy I answers (orEnd outcome : Process I α) = outcome.toOption := by
  cases outcome with
  | ok value => exact answeredBy_pure value
  | error which => exact answeredBy_exit which

/-- **A decision that performs nothing and does not reject gives its value**, where it ends
with no fault and no stop, read as deciding with what it asks answered. -/
theorem answeredBy_of_not_reject (answers : QueryImpl (Asks I) Id) {α : Type}
    {allowed : Operation I → Prop} {good : α → Prop} {process : Process I α}
    (only : Effects.Only [] process) (safe : Safe I allowed good process)
    (never : NeverStops process) (accepted : process ≠ exit .reject) :
    ∃ value, answeredBy I answers process = some value ∧ good value := by
  obtain ⟨outcome, rfl⟩ := eq_orEnd_of_only only
  cases outcome with
  | ok value => exact ⟨value, answeredBy_pure value, safe⟩
  | error which =>
    have notFault : which ≠ .fault := safe
    have notStop : which ≠ .stop := never
    cases which
    · exact absurd rfl accepted
    · exact absurd rfl notStop
    · exact absurd rfl notFault

/-! ## The transcript of a safe hearer -/

/-- A node read as a hearing ends a path only after a reply: where it follows a path to an
end, a reply's hearing follows the rest of the path to that end. -/
theorem hearingAtBy_advance_done {Message α : Type} (read : Reader I Message)
    (operation : Operation I)
    {after : El I.carrier operation.reply → Hearing Message (CoinTypeOf v) (CoinOf I) α}
    {path : Path Message (CoinTypeOf v) (CoinOf I)} {result : α}
    (reached : (hearingAtBy I read operation after).advance path = some (.done result)) :
    ∃ reply later, (after reply).advance later = some (.done result) := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  unfold hearingAtBy at reached
  split at reached
  · rcases path with _ | ⟨_ | ⟨_, _⟩, later⟩
    · cases reached
    · simp only [Hearing.advance] at reached
      split at reached
      · exact ⟨_, _, reached⟩
      · rcases later with _ | ⟨_, _⟩ <;> cases reached
    · cases reached
  · split at reached
    · rename_i coin
      have same := declaration_of_key Core.coin declaration naturals types admitted rfl coin
      subst same
      rcases path with _ | ⟨_ | ⟨said, value⟩, later⟩
      · cases reached
      · cases reached
      · simp only [Hearing.advance] at reached
        split at reached
        · exact ⟨_, _, reached⟩
        · cases reached
    · rcases path with _ | ⟨_, _⟩ <;> cases reached

/-- **A safe process ends its hearing with a good transcript**: where its hearing at any reader
follows a path to an end, the transcript there is a value of the process, which is good. -/
theorem Safe.done_of_advance {Message α : Type} (read : Reader I Message)
    {allowed : Operation I → Prop} {good : α → Prop} {process : Process I α}
    (safe : Safe I allowed good process) {path : Path Message (CoinTypeOf v) (CoinOf I)}
    {result : α} (reached : (hearingOfBy I read process).advance path = some (.done result)) :
    good result := by
  induction process using OracleComp.inductionOn generalizing path with
  | pure value =>
    rcases path with _ | ⟨_, _⟩
    · cases reached
      exact safe
    · cases reached
  | query_bind asked rest ih =>
    cases asked with
    | inl operation =>
      obtain ⟨reply, later, found⟩ := hearingAtBy_advance_done read operation reached
      exact ih reply (safe.2 reply) found
    | inr which =>
      rcases path with _ | ⟨_, _⟩ <;> cases reached

end

end Demonstrandum.Source
