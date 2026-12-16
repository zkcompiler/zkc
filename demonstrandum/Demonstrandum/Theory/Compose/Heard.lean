module

public import Demonstrandum.Theory.Compose.Iterate
public import Demonstrandum.Theory.Compose.InStep
import Demonstrandum.Theory.Interaction.Paths

/-!
# The values that a hearing hears on the way to an end

A hearing hears only values of a kind (`Hearing.HearsOnly`) where every value heard along every
path that it follows to an end is of that kind. It is a fact of the hearing alone, with no
speaker: a transport that carries each value in a format needs it of the values that the
verifier accepts, whoever says them.

It composes as the hearings do: a hearing that ends at once hears nothing (`HearsOnly.done`); a
hearing and then what follows its transcript hear only such values where each part does
(`HearsOnly.bind`), since a path to the end of the whole is a path to the end of the first and
then one of what follows; so does a hearing with its transcript through a function
(`HearsOnly.map`), every hearing in step with one that does (`HearsOnly.of_inStep`), and the
rounds of a body (`Interaction.iterate_hearsOnly`).
-/

namespace Demonstrandum

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  {Transcript Later : Type}

/-- Every value heard along a path that a hearing follows to an end is allowed. -/
def Hearing.HearsOnly (allowed : Message → Prop)
    (hearing : Hearing Message CoinType Coin Transcript) : Prop :=
  ∀ path transcript, hearing.advance path = some (.done transcript) →
    ∀ message ∈ Path.messages path, allowed message

namespace Hearing.HearsOnly

/-- A hearing that ends at once hears nothing. -/
theorem done {allowed : Message → Prop} (transcript : Transcript) :
    (.done transcript : Hearing Message CoinType Coin Transcript).HearsOnly allowed := by
  intro path ended reached message inside
  cases path with
  | nil => cases inside
  | cons step rest => cases reached

/-- A hearing and then what follows its transcript. -/
theorem bind {allowed : Message → Prop} {hearing : Hearing Message CoinType Coin Transcript}
    {after : Transcript → Hearing Message CoinType Coin Later}
    (first : hearing.HearsOnly allowed)
    (rest : ∀ transcript, (after transcript).HearsOnly allowed) :
    (hearing.bind after).HearsOnly allowed := by
  intro path last reached message inside
  rcases found : hearing.seam path with _ | ⟨front, transcript, tail⟩
  · rw [Hearing.advance_bind_of_seam_none hearing after found] at reached
    rcases stands : hearing.advance path with _ | standing
    · rw [stands] at reached
      cases reached
    · rw [stands] at reached
      cases standing with
      | done transcript => exact first path transcript stands message inside
      | reject => cases reached
      | hear next => cases reached
      | coin type next => cases reached
  · rw [Hearing.advance_bind_of_seam hearing after found] at reached
    obtain ⟨rfl, ended⟩ := Hearing.seam_eq_some.mp found
    rw [Path.messages_append, List.mem_append] at inside
    rcases inside with early | late
    · exact first front transcript ended message early
    · exact rest transcript tail last reached message late

/-- A hearing with its transcript through a function. -/
theorem map {allowed : Message → Prop} {hearing : Hearing Message CoinType Coin Transcript}
    (change : Transcript → Later) (holds : hearing.HearsOnly allowed) :
    (hearing.map change).HearsOnly allowed := by
  rw [Hearing.map_eq_bind]
  exact holds.bind fun transcript => done _

/-- A hearing in step with one that hears only such values. -/
theorem of_inStep {allowed : Message → Prop} {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later} {related : Transcript → Later → Prop}
    (inStep : Hearing.InStep related hearing other) (holds : other.HearsOnly allowed) :
    hearing.HearsOnly allowed := by
  intro path transcript reached message inside
  obtain ⟨later, found, -⟩ := inStep.swap.endAt path reached
  exact holds path later found message inside

end Hearing.HearsOnly

/-- The rounds of a body hear only such values where each round does. -/
theorem Interaction.iterate_hearsOnly {Claim : Type} {allowed : Message → Prop}
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {output : Nat → Claim → Transcript → Claim}
    (each : ∀ round claim, ((body round).hearing claim).HearsOnly allowed) :
    (rounds first : Nat) → (claim : Claim) →
      ((Interaction.iterate body output rounds first).hearing claim).HearsOnly allowed
  | 0, _, _ => Hearing.HearsOnly.done _
  | rounds + 1, first, claim =>
    (each first claim).bind fun _ => (Interaction.iterate_hearsOnly each rounds (first + 1) _).map _

end

end Demonstrandum
