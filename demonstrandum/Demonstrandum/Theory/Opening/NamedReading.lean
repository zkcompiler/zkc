module

public import Demonstrandum.Theory.Oracle

/-!
# Reading a named decision at salted payloads by name

The ideal interaction at salted payloads (`NamedInteraction.ideal`, in `Theory.Oracle`) answers a
query at a name in two steps: the name is taken to the handle at that position (`byPosition`), and
the query at the handle is answered by reading its payload (`reads`). This module gives the one
handler that does both (`NamedReading.atName`): a query at a label and a name is answered by
reading, at the query's position, the payload of the handle at that name, where that handle is of
the query's label; it is none where the name holds no handle or a handle of another label.

A program at names run under `byPosition` and then under `reads` runs as it does under
`NamedReading.atName` (`NamedReading.read_names`), by induction on the program. So the ideal
interaction accepts at a view, handles and output exactly where the decision at the view, answered
by `NamedReading.atName` at the handles, gives that output (`NamedReading.accepts_iff`). A decision
is then read at given payloads by running it once, with no positioned hearing and no handler at
handles.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

namespace NamedReading

variable {Salt : Label → Type}
  (read : ∀ l, Payload l → Position l → Reply l)
  (handles : Handles Label (Salted Salt Payload))

/-- Read each question by its actual name and label. -/
def atName [DecidableEq Label] : QueryImpl (Queries Label (Name Label) Position Reply) Option :=
  ⟨fun q =>
    match handles[q.2.1]? with
    | some ⟨l, pair⟩ =>
      if eq : l = q.1 then some (read q.1 (eq ▸ pair.2) q.2.2) else none
    | none => none⟩

variable [DecidableEq Label]

/-- A program at names run under `byPosition` and then under `reads` runs as it does under
`atName`. -/
theorem read_names {α : Type} (p : OracleComp (Queries Label (Name Label) Position Reply) α) :
    (simulateQ (reads read) (simulateQ (byPosition handles) p).run).run =
      simulateQ (atName read handles) p := by
  induction p using OracleComp.inductionOn with
  | pure v => rfl
  | query_bind q next ih =>
    obtain ⟨l, name, pos⟩ := q
    rw [simulateQ_query_bind, simulateQ_query_bind, OptionT.run_bind]
    rcases h : handles[name]? with _ | ⟨k, pair⟩
    · simp [byPosition, atName, h, Option.elimM]
    by_cases eq : k = l
    · subst k
      simp [byPosition, atName, h, Option.elimM, reads] at ih ⊢
      exact ih _
    · simp [byPosition, atName, h, eq, Option.elimM]

/-- The ideal interaction accepts at a view, handles and output exactly where the decision at
the view, answered by `atName` at the handles, gives that output. -/
theorem accepts_iff
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (view : View) (output : Output) :
    (names.ideal Salt read).accepts claim (view, handles) output ↔
      simulateQ (atName read handles) (names.decision claim view).run = some (some output) := by
  simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    decideWith, OptionT.run_mk, simulateQ_map, Id.run_map, read_names]
  cases simulateQ (atName read handles) (names.decision claim view).run with
  | none => simp
  | some result => simp

end NamedReading

end

end Demonstrandum.Opening
