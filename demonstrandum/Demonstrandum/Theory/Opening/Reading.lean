module

public import Demonstrandum.Theory.Opening.Located
import Demonstrandum.Theory.Compose.Seq

/-!
# The decision heard one plain value at each query

The decision driven by a format (`driveDecision`, of `Core`) does not choose its queries in advance:
each query is heard when the decision asks it, and the next query may read the reply. At a query the
driven decision hears one value, and a handle or a value that the format does not read is a
rejection (`driveDecision_step`). It has no block of coins (`driveDecision_no_coins`), and where the
program fits a count it hears at most that many values (`driveDecision_heard`).

A result records a run of a program (`Recorded`) where it holds at most the count of
occurrences, their cost is at most the work, each is at one of the handles, and every function
of answers that agrees with the recorded replies makes the program give the result's output.
Where the program is located at the handles (`Located`, of `Located`) and fits its budget,
every transcript of the driven decision records a run (`driveDecision_recorded`): the list
records the occurrences heard, and agreement with a function is asked only where the list is
read against it.

A property of every transcript of a hearing process is `Hearing.EndsWith`; it passes a sequence of
two processes and a change of the transcripts.

SKELETON: real.
-/

namespace Demonstrandum

@[expose] public section

/-! ## The transcripts of a hearing process -/

section Transcripts

variable {Message CoinType : Type} {Coin : CoinType → Type} {α β : Type}

/-- Every transcript of a hearing process has a property. -/
def Hearing.EndsWith (holds : α → Prop) : Hearing Message CoinType Coin α → Prop
  | .done transcript => holds transcript
  | .reject => True
  | .hear next => ∀ value, Hearing.EndsWith holds (next value)
  | .coin _ next => ∀ value, Hearing.EndsWith holds (next value)

/-- A process followed at each of its transcripts by another: every transcript of the two in
sequence has a property that every transcript of the second has. -/
theorem Hearing.EndsWith.bind {holds : α → Prop} {later : β → Prop}
    {hearing : Hearing Message CoinType Coin α} {next : α → Hearing Message CoinType Coin β}
    (ends : hearing.EndsWith holds)
    (each : ∀ transcript, holds transcript → (next transcript).EndsWith later) :
    (hearing.bind next).EndsWith later := by
  induction hearing with
  | done transcript => exact each transcript ends
  | reject => trivial
  | coin type after step => exact fun value => step value (ends value)
  | hear after step => exact fun value => step value (ends value)

/-- A process with its transcripts changed: every transcript has a property that the change
gives. -/
theorem Hearing.EndsWith.map {holds : α → Prop} {later : β → Prop}
    {hearing : Hearing Message CoinType Coin α} {change : α → β}
    (ends : hearing.EndsWith holds)
    (each : ∀ transcript, holds transcript → later (change transcript)) :
    (hearing.map change).EndsWith later := by
  rw [Hearing.map_eq_bind]
  exact ends.bind each

end Transcripts

end

end Demonstrandum

namespace Demonstrandum.Opening

open OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable (format : Format Plain Reply Evidence)

/-- The driven decision at a query hears one value: a handle or a value that the format does
not read is a rejection, and a reply goes on with its occurrence recorded. -/
theorem driveDecision_step (l : Label) (root : Com l) (pos : Position l)
    (next : Reply l → OracleComp (Queries Label Com Position Reply) (Option Output)) :
    driveDecision (Coin := Coin) format
      ((liftM ((Queries Label Com Position Reply).query ⟨l, root, pos⟩)) >>= next) =
      .hear fun message => match message with
        | .oracle _ _ => .reject
        | .plain chunk => match format.read l chunk with
          | none => .reject
          | some pair => (driveDecision format (next pair.1)).map fun result =>
            (result.1, ⟨l, root, pos, pair⟩ :: result.2) := by
  simp only [driveDecision, OracleComp.construct_query_bind]
  congr 1
  funext message
  cases message with
  | oracle => rfl
  | plain chunk =>
    dsimp only
    cases format.read l chunk <;> rfl

/-- The driven decision has no block of coins. -/
theorem driveDecision_no_coins
    (program : OracleComp (Queries Label Com Position Reply) (Option Output)) :
    (driveDecision (Coin := Coin) format program).blocksAtMost 0 := by
  induction program using OracleComp.inductionOn with
  | pure value => cases value <;> trivial
  | query_bind q next ih =>
    obtain ⟨l, root, pos⟩ := q
    rw [driveDecision_step]
    rintro (chunk | ⟨⟩)
    · dsimp only
      split
      · trivial
      · exact Hearing.blocksAtMost_map _ _ (ih _)
    · trivial

/-- The driven decision of a program that fits a count hears at most that many values. -/
theorem driveDecision_heard (tariff : Label → Nat)
    (program : OracleComp (Queries Label Com Position Reply) (Option Output))
    {count work : Nat} (ok : Fits tariff program count work) :
    (driveDecision (Coin := Coin) format program).heardAtMost count := by
  induction program using OracleComp.inductionOn generalizing count work with
  | pure value => cases value <;> trivial
  | query_bind q next ih =>
    obtain ⟨l, root, pos⟩ := q
    change 0 < count ∧ tariff l ≤ work ∧
      ∀ a, Fits tariff (next a) (count - 1) (work - tariff l) at ok
    cases count with
    | zero => exact (Nat.lt_irrefl _ ok.1).elim
    | succ n =>
      rw [driveDecision_step]
      rintro (chunk | ⟨⟩)
      · dsimp only
        split
        · trivial
        · exact Hearing.heardAtMost_map _ _ _ (ih _ (ok.2.2 _))
      · trivial

/-- A result that records a run of a program: at most the count of occurrences, of a cost at
most the work, each at one of the handles, and every function of answers that agrees with the
recorded replies makes the program give the result's output. -/
def Recorded (handles : Handles Label Com) (tariff : Label → Nat) (count work : Nat)
    (program : OracleComp (Queries Label Com Position Reply) (Option Output))
    (result : Result Com Position Reply Evidence Output) : Prop :=
  result.2.length ≤ count ∧ cost tariff result.2 ≤ work ∧
  (∀ a ∈ result.2, (⟨a.1, a.2.1⟩ : (l : Label) × Com l) ∈ handles) ∧
  ∀ answers : QueryImpl (Queries Label Com Position Reply) Id,
    (∀ a ∈ result.2, a.2.2.2.1 = answers ⟨a.1, a.2.1, a.2.2.1⟩) →
    (simulateQ answers program).run = some result.1

/-- Every successful transcript records the actual occurrences. Agreement
is required only when reading the resulting list against a function. -/
theorem driveDecision_recorded (handles : Handles Label Com) (tariff : Label → Nat)
    (program : OracleComp (Queries Label Com Position Reply) (Option Output))
    {count work : Nat} (located : Located handles program) (ok : Fits tariff program count work) :
    (driveDecision (Coin := Coin) format program).EndsWith
      (Recorded handles tariff count work program) := by
  induction program using OracleComp.inductionOn generalizing count work with
  | pure value =>
    cases value with
    | none => trivial
    | some result =>
      change Recorded _ _ _ _ _ (result, [])
      exact ⟨Nat.zero_le _, Nat.zero_le _, by simp, fun _ _ => rfl⟩
  | query_bind q next ih =>
    obtain ⟨l, root, pos⟩ := q
    change 0 < count ∧ tariff l ≤ work ∧
      ∀ a, Fits tariff (next a) (count - 1) (work - tariff l) at ok
    change (⟨l, root⟩ : (l : Label) × Com l) ∈ handles ∧ ∀ a, Located handles (next a) at located
    rw [driveDecision_step]
    rintro (chunk | ⟨⟩)
    · dsimp only
      rcases pair : format.read l chunk with _ | ⟨reply, proof⟩
      · trivial
      refine (ih reply (located.2 reply) (ok.2.2 reply)).map ?_
      rintro ⟨result, items⟩ ⟨hlen, hcost, inHandles, correct⟩
      dsimp at hlen hcost
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · change tariff l + cost tariff items ≤ work
        omega
      · intro a member
        rcases List.mem_cons.mp member with rfl | inside
        · exact located.1
        · exact inHandles a inside
      · intro answers complies
        have head : reply = answers ⟨l, root, pos⟩ := complies _ List.mem_cons_self
        have reading := correct answers fun a member => complies a (List.mem_cons_of_mem _ member)
        subst reply
        exact reading
    · trivial

end

end Demonstrandum.Opening
