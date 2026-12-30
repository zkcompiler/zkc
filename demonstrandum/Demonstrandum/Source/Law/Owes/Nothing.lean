module

public import Demonstrandum.Theory.Compose.Export
public import Demonstrandum.Theory.Compose.Iterate

/-!
# Nothing is owed where every claim is valid

An export whose input relation holds of every claim (`exportOfAlways`): the predicate of its record
is true everywhere, nothing is extracted, and its error is zero. A rule at a call reads the caller's
scope. At a scope where its relations say nothing (a value that does not read at its type), this is
the evidence (`exportWhereRead`).
-/

namespace Demonstrandum.Source.Law

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)] {Claim Transcript Output : Type}

/-- **Nothing is owed where every claim is valid.** -/
noncomputable def exportOfAlways
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    {relationIn : Claim → Unit → Prop} (relationOut : Output → Unit → Prop)
    (always : ∀ claim, relationIn claim ()) : Export interaction relationIn relationOut where
  Candidate := Unit
  back := Backward.unitTo Message CoinType Coin Claim Output
  error := fun _ _ => 0
  record := {
    holds := fun _ _ _ => True
    start := fun claim _ _ => ⟨(), rfl, always claim⟩
    heard := fun _ _ _ _ _ => ⟨(), rfl, trivial⟩
    finish := fun _ _ _ _ _ _ _ _ => ⟨(), rfl, trivial⟩
    bound := fun claim path _ _ _ => le_of_eq
      (prEvent_eq_zero_of_forall_not _ _ fun drawn ⟨candidate, _, absent⟩ =>
        absent ⟨(), Backward.unitTo_along claim drawn.1 path candidate, trivial⟩) }

theorem exportOfAlways_error
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    {relationIn : Claim → Unit → Prop} (relationOut : Output → Unit → Prop)
    (always : ∀ claim, relationIn claim ()) (claim : Claim)
    (path : Path Message CoinType Coin) :
    (exportOfAlways interaction relationOut always).error claim path = 0 :=
  rfl

/-- **Evidence at relations that read a value which may not be there.** Where the value reads,
the evidence at it; where it does not, the input relation holds of every claim and nothing is
owed. A rule at a call asks for evidence at every scope of the caller, and the relations of the
call say something at the scopes whose values read at their types alone. -/
noncomputable def exportWhereRead
    (interaction : Interaction Message CoinType Coin Claim Transcript Output) {Typed : Type}
    {relationIn : Claim → Unit → Prop} {relationOut : Output → Unit → Prop} :
    (read : Option Typed) →
    (∀ typed, read = some typed → Export interaction relationIn relationOut) →
    (read = none → ∀ claim, relationIn claim ()) → Export interaction relationIn relationOut
  | some typed, each, _ => each typed rfl
  | none, _, always => exportOfAlways interaction relationOut (always rfl)

/-- Its error is at most that of the evidence where the value reads. -/
theorem exportWhereRead_le
    (interaction : Interaction Message CoinType Coin Claim Transcript Output) {Typed : Type}
    {relationIn : Claim → Unit → Prop} {relationOut : Output → Unit → Prop} {largest : ENNReal}
    (claim : Claim) (path : Path Message CoinType Coin) :
    (read : Option Typed) →
    (each : ∀ typed, read = some typed → Export interaction relationIn relationOut) →
    (always : read = none → ∀ claim, relationIn claim ()) →
    (∀ typed found, (each typed found).error claim path ≤ largest) →
    (exportWhereRead interaction read each always).error claim path ≤ largest
  | some typed, _, _, below => below typed rfl
  | none, _, _, _ => zero_le

end

end Demonstrandum.Source.Law
