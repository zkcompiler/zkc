module

public import Demonstrandum.Source.Law.Inside.Plain
public import Demonstrandum.Source.Law.Owes
public import Demonstrandum.Source.Law.Whole.Meaning
public import Demonstrandum.Source.Law.Whole.Rounds

/-!
# Soundness of a whole from the relation after it

`Whole.Sound` says what a whole owes before it from what holds after it, at relations of the scope.
The rules are for an end that decides (`Whole.Sound.ofEnds`), for a sequence
(`Whole.Sound.andThen`), for a call (`Whole.Sound.called`), for a loop (`Whole.Sound.rounds`) and
for the interaction of a whole from a claim (`Whole.Sound.plain`), each from what a hearing owes at
one scope (`Owes`). A relation may read anything in the scope, so data that is fixed before a call
needs no rule of its own.
-/

namespace Demonstrandum.Source.Law

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Hearings

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)] {Transcript : Type}
  {hearing : Hearing Message CoinType Coin Transcript} {wins : Transcript → Prop} {owed : Prop}
  {largest : ENNReal}

/-- A fact that every win gives is owed with what the hearing owes. -/
theorem Owes.given (fact : Prop) (owes : Owes hearing wins owed largest) :
    Owes hearing (fun transcript => fact ∧ wins transcript) (fact ∧ owed) largest := by
  obtain ⟨alive, start, heard, finish, bound⟩ := owes
  refine ⟨fun path => fact ∧ alive path, fun held => ⟨held.1, start held.2⟩,
    fun path message held => ⟨held.1, heard path message held.2⟩,
    fun path transcript reached won => ⟨won.1, finish path transcript reached won.2⟩,
    fun path reached found atCoin => ?_⟩
  refine (prEvent_mono _ _ _ fun drawn ⟨held, lost⟩ => ?_).trans (bound path reached found atCoin)
  exact ⟨held.2, fun earlier => lost ⟨held.1, earlier⟩⟩

/-- The wins narrowed at the ends that a path reaches. -/
theorem Owes.narrow {fewer : Transcript → Prop} (owes : Owes hearing wins owed largest)
    (among : ∀ path transcript, hearing.advance path = some (.done transcript) →
      fewer transcript → wins transcript) : Owes hearing fewer owed largest := by
  obtain ⟨alive, start, heard, finish, bound⟩ := owes
  exact ⟨alive, start, heard, fun path transcript reached won =>
    finish path transcript reached (among path transcript reached won), bound⟩

end Hearings

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Message Kept : Type}
  [∀ type, SampleableType (CoinOf I type)]

/-- **A whole is sound from what holds after it to what is owed before it**: at every scope its
hearing owes the relation before, where a win is an end whose checks hold with the relation after
at the scope there. -/
def Whole.Sound (whole : Whole I Message Kept) (before after : Scope I Kept → Prop)
    (largest : ENNReal) : Prop :=
  ∀ scope, Owes (whole scope) (fun told => told.holds ∧ after told.scope) (before scope) largest

/-- A whole whose every end gives the relation before from its checks and the relation after:
a told check, a computation, a step that no group has a part in. -/
theorem Whole.Sound.ofEnds {whole : Whole I Message Kept} {before after : Scope I Kept → Prop}
    (settles : ∀ scope path told, (whole scope).advance path = some (.done told) → told.holds →
      after told.scope → before scope) : whole.Sound before after 0 :=
  fun scope => Owes.ofWins fun path told reached won => settles scope path told reached won.1 won.2

/-- **One whole after another**: the relation in the middle is what the first has after and the
second owes before. The errors add. -/
theorem Whole.Sound.andThen {first second : Whole I Message Kept}
    {before middle after : Scope I Kept → Prop} {former latter : ENNReal}
    (left : first.Sound before middle former) (right : second.Sound middle after latter) :
    (first.andThen second).Sound before after (former + latter) := fun scope =>
  Owes.bind (left scope) fun told => Owes.map _
    (((right told.scope).given told.holds).weaken (fun held => held)
      (fun _ won => ⟨won.1.1, won.1.2, won.2⟩) le_rfl)

/-- **The same with one bound for both**, where the second never starts at a coin: a position is
charged the error of its own part alone. -/
theorem Whole.Sound.andThenSame {first second : Whole I Message Kept}
    {before middle after : Scope I Kept → Prop} {largest : ENNReal}
    (left : first.Sound before middle largest) (right : second.Sound middle after largest)
    (start : ∀ scope, (second scope).atCoin = false) :
    (first.andThen second).Sound before after largest := fun scope =>
  Owes.bindSame (left scope) (fun told => Owes.map _
    (((right told.scope).given told.holds).weaken (fun held => held)
      (fun _ won => ⟨won.1.1, won.1.2, won.2⟩) le_rfl))
    fun told => by rw [Hearing.atCoin_map]; exact start told.scope

/-- The scope after a call: the results of each role, the output and the wire before the scope. -/
def calledScope (played : List Bool) (scope : Scope I Kept) (packet : Val I.carrier × Kept) :
    Scope I Kept :=
  ((spread (.tuple []) played (resultsAt (played.count true) packet.1)).reverse ++
    outputOf packet.1 :: wireOf packet.1 :: scope.1, packet.2)

/-- **A call**, from what the child's hearing owes at the claim that the scope has. -/
theorem Whole.Sound.called {child : Child I Message Kept} {played : List Bool} {claimAt : Nat}
    {before after : Scope I Kept → Prop} {largest : ENNReal}
    (owes : ∀ scope claim, scope.1[claimAt]? = some claim →
      Owes (child.hearing (claim, scope.2))
        (fun packet => (∃ output, child.accepts (claim, scope.2) packet output) ∧
          after (calledScope played scope packet)) (before scope) largest) :
    (Whole.called child played claimAt).Sound before after largest := fun scope => by
  unfold Whole.called
  split
  · exact (Owes.ofWins fun path told reached _ => by
      cases path <;> simp [Hearing.advance] at reached).weaken id (fun _ won => won) zero_le
  · next claim found => exact Owes.map _ (owes scope claim found)

/-- **A call, from an export of the child for each scope of the caller.** The child's relations
may read the caller's scope: a callee that is sound for every table is taken at the table that
the scope has. Asked: the output accepted is the packet's; the child's relation of the claim
gives the caller's before; the caller's after gives the child's relation of the output. -/
theorem Whole.Sound.calledExport {child : Child I Message Kept} {played : List Bool}
    {claimAt : Nat} {before after : Scope I Kept → Prop} {largest : ENNReal}
    {valid holds : Scope I Kept → Val I.carrier × Kept → Prop}
    (evidence : ∀ scope : Scope I Kept, Export child (fun claim (_ : Unit) => valid scope claim)
      (fun output (_ : Unit) => holds scope output))
    (below : ∀ scope claim path, (evidence scope).error claim path ≤ largest)
    (selected : ∀ claim, Selecting child (fun packet => (outputOf packet.1, packet.2)) claim)
    (enters : ∀ scope claim, scope.1[claimAt]? = some claim → valid scope (claim, scope.2) →
      before scope)
    (leaves : ∀ scope claim packet, scope.1[claimAt]? = some claim →
      after (calledScope played scope packet) → holds scope (outputOf packet.1, packet.2)) :
    (Whole.called child played claimAt).Sound before after largest :=
  Whole.Sound.called fun scope claim found =>
    ((owes_of_export (evidence scope) (claim, scope.2) largest (below scope _)).weaken
      (fun ⟨_, held⟩ => enters scope claim found held) (fun _ won => won) le_rfl).narrow
      fun path packet reached ⟨⟨output, accepted⟩, held⟩ =>
        ⟨output, (), accepted,
          selected (claim, scope.2) path packet output reached accepted ▸
            leaves scope claim packet found held⟩

/-- **The root**: an export of the interaction of a whole from a claim, at the relation before
read at the scope that the claim starts. -/
noncomputable def Whole.Sound.plain {whole : Whole I Message Unit}
    {before : Scope I Unit → Prop} {largest : ENNReal} (roles position : Nat)
    (sound : whole.Sound before (fun _ => True) largest) :
    Export (Whole.plain whole roles position)
      (fun claim (_ : Unit) => before ((claim :: List.replicate roles (.tuple [])).reverse, ()))
      (fun _ (_ : Unit) => True) :=
  exportOfOwes _ _ largest fun _ =>
    (sound _).narrow fun _ _ _ ⟨_, accepted, _⟩ => ⟨accepted.1, trivial⟩

/-! ## A loop -/

omit [∀ type, SampleableType (CoinOf I type)] in
/-- The rounds from a state never start at a coin where the body of no round below the count
does. -/
theorem roundsFrom_atCoin (body : Nat → Whole I Message Kept) (outer : Nat → List (Val I.carrier))
    (nextOf : Scope I Kept → List (Val I.carrier)) (count : Nat)
    (start : ∀ round scope, round < count → (body round scope).atCoin = false) :
    ∀ rounds first state, first + rounds ≤ count →
      (Whole.roundsFrom body outer nextOf rounds first state).atCoin = false
  | 0, _, _, _ => rfl
  | rounds + 1, first, state, within => by
    unfold Whole.roundsFrom
    have here := start first (state.1.reverse ++ outer first, state.2) (by omega)
    cases found : body first (state.1.reverse ++ outer first, state.2) with
    | done told =>
      simp only [Hearing.bind, Hearing.atCoin_map]
      exact roundsFrom_atCoin body outer nextOf count start rounds (first + 1) _ (by omega)
    | reject => rfl
    | hear next => rfl
    | coin type next => rw [found] at here; cases here

/-- **The rounds from a state owe what is kept at their first round**, where the body of each
round below the count owes what is kept at its round from what is kept at the next, and no such
body starts at a coin: a position is charged the error of its own round alone. -/
theorem owes_roundsFrom (body : Nat → Whole I Message Kept) (outer : Nat → List (Val I.carrier))
    (nextOf : Scope I Kept → List (Val I.carrier)) (kept : Nat → Scope I Kept → Prop)
    (largest : ENNReal) (count : Nat)
    (each : ∀ round state, round < count →
      Owes (body round (state.1.reverse ++ outer round, state.2))
      (fun told => told.holds ∧ kept (round + 1) (nextOf told.scope, told.scope.2))
      (kept round state) largest)
    (start : ∀ round scope, round < count → (body round scope).atCoin = false) :
    ∀ rounds first state, first + rounds ≤ count →
      Owes (Whole.roundsFrom body outer nextOf rounds first state)
        (fun last => last.2.1 ∧ kept (first + rounds) last.1) (kept first state) largest
  | 0, first, state, _ => (Owes.ofWins fun path last reached won => by
      cases path with
      | nil => cases reached; exact won.2
      | cons step rest => cases step <;> simp [Whole.roundsFrom, Hearing.advance] at reached).weaken
        id (fun _ won => won) zero_le
  | rounds + 1, first, state, within => by
    unfold Whole.roundsFrom
    refine Owes.bindSame (each first state (by omega)) (fun told => Owes.map _ ?_) fun told => ?_
    · exact ((owes_roundsFrom body outer nextOf kept largest count each start rounds (first + 1)
        _ (by omega)).given told.holds).weaken (fun held => held)
        (fun _ won => ⟨won.1.1, won.1.2, by
          have last := won.2
          rwa [show first + (rounds + 1) = first + 1 + rounds by omega] at last⟩) le_rfl
    · rw [Hearing.atCoin_map]
      exact roundsFrom_atCoin body outer nextOf count start rounds (first + 1) _ (by omega)

/-- **A loop**, from what is kept at each round. What is kept may read the loop's scope, and the
items of a round are the ones that it reads there. Asked:
what is kept at the first round at the values that the loop starts with gives the relation
before; and the relation after, at the scope with the rounds' fields and the last carried
values, gives what is kept after the last round. -/
theorem Whole.Sound.rounds {body : Nat → Whole I Message Kept} {count : Nat} {over : List Nat}
    {startOf nextOf : Scope I Kept → List (Val I.carrier)}
    {before after : Scope I Kept → Prop} {largest : ENNReal}
    (kept : Scope I Kept → Nat → Scope I Kept → Prop)
    (each : ∀ scope round state, round < count →
      Owes (body round
          (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2))
        (fun told => told.holds ∧ kept scope (round + 1) (nextOf told.scope, told.scope.2))
        (kept scope round state) largest)
    (start : ∀ round scope, round < count → (body round scope).atCoin = false)
    (enters : ∀ scope, kept scope 0 (startOf scope, scope.2) → before scope)
    (leaves : ∀ scope (last : Scope I Kept) (fields : List (Val I.carrier)),
      after (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        kept scope count last) :
    (Whole.rounds body count over startOf nextOf).Sound before after largest := fun scope => by
  unfold Whole.rounds
  refine Owes.map _ ?_
  exact (owes_roundsFrom body _ nextOf (kept scope) largest count (each scope) start count 0
    _ (by omega)).weaken (enters scope)
    (fun last won => ⟨won.1, by rw [Nat.zero_add]; exact leaves scope last.1 last.2.2 won.2⟩)
    le_rfl

end

end Demonstrandum.Source.Law
