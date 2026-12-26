module

public import Demonstrandum.Theory.Compose.Seq
public import Demonstrandum.Theory.Provider.Ideal
public import Demonstrandum.Theory.Speaking.Through
public import Demonstrandum.Theory.Commitment.Notes

/-!
# Hearings followed to their ends along a path

Two hearings that hear alike through a map end together along a path through the map
(`Hearing.Along.advance_done`), and the handles that a hearing at names, positioned at handles,
ends with are those that it started with and then those heard along the path
(`Hearing.positioned_handles`). The completeness of an interaction compiled at rules
(`Demonstrandum.Theory.Opening.Completeness`) stands on both. A handle of a payload with no salt
is `Provider.Unsalted`.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## Hearings that hear alike, along a path -/

section Along

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}
  [DecidableEq CoinType]

/-- **Two hearings that hear alike end together** along a path through the map. -/
theorem Hearing.Along.advance_done {change : Message → Other} {carry : Transcript → Later} :
    ∀ (path : Path Message CoinType Coin) {hearing : Hearing Message CoinType Coin Transcript}
      {other : Hearing Other CoinType Coin Later}, Hearing.Along change carry hearing other →
      ∀ transcript, hearing.advance path = some (.done transcript) →
        other.advance (Path.mapHeard change path) = some (.done (carry transcript))
  | [], _, _, along, transcript, reached => by
    simp only [Hearing.advance, Option.some.injEq] at reached
    subst reached
    cases along
    rfl
  | step :: rest, _, _, along, transcript, reached => by
    cases along with
    | done => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | hear alike =>
      cases step with
      | heard message =>
        simp only [Hearing.advance] at reached
        exact Hearing.Along.advance_done rest (alike message) transcript reached
      | coin type value => simp [Hearing.advance] at reached
    | coin type alike =>
      cases step with
      | heard message => simp [Hearing.advance] at reached
      | coin said value =>
        simp only [Hearing.advance] at reached
        by_cases same : said = type
        · subst same
          simp only [dite_true] at reached
          have inner := Hearing.Along.advance_done rest (alike value) transcript reached
          simpa [Path.mapHeard, Path.Step.map, Hearing.advance] using inner
        · simp [same] at reached

variable {Plain Label : Type} {Handle : Label → Type} {View : Type}

/-- The handles that a hearing at names positioned at handles ends with are those it started
with and then those heard along the path. -/
theorem Hearing.positioned_handles :
    ∀ (path : Path (Heard Plain Label Handle) CoinType Coin)
      (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (table : Handles Label Handle) (transcript : View × Handles Label Handle),
      (hearing.positioned table).advance path = some (.done transcript) →
        transcript.2 = table ++ Heard.handles (Path.messages path)
  | [], hearing, table, transcript, reached => by
    cases hearing <;> simp [Hearing.positioned, Hearing.advance] at reached
    subst reached
    simp [Path.messages, Heard.handles]
  | step :: rest, hearing, table, transcript, reached => by
    cases hearing with
    | done view => simp [Hearing.positioned, Hearing.advance] at reached
    | reject => simp [Hearing.positioned, Hearing.advance] at reached
    | hear next =>
      cases step with
      | heard message =>
        simp only [Hearing.positioned, Hearing.advance] at reached
        have inner := Hearing.positioned_handles rest _ _ transcript reached
        rw [inner, List.append_assoc]
        cases message <;> simp [Path.messages, Heard.handles]
      | coin type value => simp [Hearing.positioned, Hearing.advance] at reached
    | coin type next =>
      cases step with
      | heard message => simp [Hearing.positioned, Hearing.advance] at reached
      | coin said value =>
        simp only [Hearing.positioned, Hearing.advance] at reached
        by_cases same : said = type
        · subst same
          simp only [dite_true] at reached
          have inner := Hearing.positioned_handles rest _ _ transcript reached
          simpa [Path.messages] using inner
        · simp [same] at reached

end Along

/-- A handle of a payload with no salt. -/
abbrev Provider.Unsalted {Label : Type} (Payload : Label → Type) : Label → Type :=
  Salted (fun _ => Unit) Payload

end

end Demonstrandum
