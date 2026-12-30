module

public import Demonstrandum.Source.Law.Whole.Meaning
import Demonstrandum.Source.Law.Whole.Transfer

/-!
# A call as a whole

`Follows.called`: a call follows the hearing of the called protocol at the claim that the scope has,
and the scope after it has the results of each role, the output and the wire.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

theorem padded_length {carrier : Key → Type} :
    ∀ (count : Nat) (values : List (Val carrier)), (padded values count).length = count
  | 0, _ => rfl
  | count + 1, values => by simp [padded, padded_length count]

theorem spread_length {α : Type} (other : α) :
    ∀ (played : List Bool) (values : List α), (spread other played values).length = played.length
  | [], _ => rfl
  | true :: marks, value :: rest => by simp [spread, spread_length other marks]
  | true :: marks, [] => by simp [spread, spread_length other marks]
  | false :: marks, values => by simp [spread, spread_length other marks]

/-- A group that holds the results of the roles that are played holds what was spread. -/
theorem valuesOf_spread {α : Type} (other : α) :
    ∀ (held : List (Option Nat)) (played : List Bool) (values : List α),
      held.map Option.isSome = played → values.length = played.count true →
      valuesOf held (spread other played values) = values
  | [], _, values, plays, long => by
    subst plays
    simp only [List.map_nil, List.count_nil, List.length_eq_zero_iff] at long
    subst long
    rfl
  | some level :: held, _, [], plays, long => by
    subst plays
    simp at long
  | some level :: held, _, value :: rest, plays, long => by
    subst plays
    simp only [List.map_cons, Option.isSome_some, List.count_cons_self, List.length_cons,
      Nat.add_right_cancel_iff] at long
    simp [spread, valuesOf, valuesOf_spread other held _ rest rfl long]
  | none :: held, _, values, plays, long => by
    subst plays
    simp only [List.map_cons, Option.isSome_none, List.count_cons, Bool.false_eq_true,
      beq_iff_eq, ↓reduceIte, Nat.add_zero] at long
    simp [spread, valuesOf, valuesOf_spread other held _ values rfl long]

/-- **A call follows the child** over the scope. The group holds the results of the roles of
`roles` at the levels `held`, the reader none; after the results come the output and the wire,
which both hold. Asked: what `FollowsAt.call` asks, at the claim that the scope has at a joint
position. -/
theorem Follows.called {site : Site I Inner Message Kept}
    {group reader held seen : List (Option Nat)} (wireLevel outputLevel shownWire shownOutput : Nat)
    {protocol : Nat} {naturals : List Size} {players : List Nat} {claimAt : Nat}
    {witnesses : List Nat} {played : List Bool} {output wire : Ty} {results : List Ty}
    {readerPlayers : List Nat} {shownAt : Nat} {readerWitnesses : List Nat}
    {readerPlayed : List Bool} {readerOutput readerWire : Ty} {readerResults : List Ty}
    {child : Child I Message Kept} {roles : List Bool} {joint : Nat} {scope : Scope I Kept}
    {claim : Val I.carrier} (found : scope.1[joint]? = some claim)
    (plays : held.map Option.isSome = roles) (count : results.length = roles.count true)
    (idle : ∀ level ∈ seen, level = none) (wide : seen.length = roles.length)
    (selected : Selecting child (fun packet => (outputOf packet.1, packet.2)) (claim, scope.2))
    (returns : site.keeping.hearing scope.2
        (hearingOfBy I site.read (site.place.call site.indices (valuesOf group scope.1)
          protocol naturals players (claimAt :: witnesses))) =
      child.hearing (claim, scope.2))
    (shaped : ∀ path packet,
      (child.hearing (claim, scope.2)).advance path = some (.done packet) →
      ∃ fields given kept, packet.1 = .tuple [fields, given, .tuple kept] ∧
        kept.length = results.length)
    (decision : ChildDecision I) (sizes : List Nat)
    (linked : site.bench.children[protocol]? = some decision)
    (sizedHere : naturals.mapM (sized site.bench.naturals site.indices) = .ok sizes)
    (argument : (valuesOf reader scope.1)[shownAt]? = some claim)
    (settled : ∀ path packet,
      (child.hearing (claim, scope.2)).advance path = some (.done packet) →
      Settled (judgedBy I (site.keeping.answers packet.2)
        (decision sizes claim (wireOf packet.1))))
    (judged : ∀ packet result,
      judgedBy I (site.keeping.answers packet.2) (decision sizes claim (wireOf packet.1)) =
          pure result.1 ∧ result.2 = packet.2 ↔
      child.accepts (claim, scope.2) packet result) :
    Follows site group reader (held.reverse ++ some outputLevel :: some wireLevel :: group)
      (seen.reverse ++ some shownOutput :: some shownWire :: reader)
      [.invoke protocol naturals players claimAt witnesses played output wire results]
      [.invoke protocol naturals readerPlayers shownAt readerWitnesses readerPlayed readerOutput
        readerWire readerResults]
      (Whole.called child roles joint) scope := by
  have rule := FollowsAt.call site (frameOf group reader) protocol naturals players claimAt
    witnesses played output wire results readerPlayers shownAt readerWitnesses readerPlayed
    readerOutput readerWire readerResults child (fun _ => claim) scope selected returns shaped
    decision sizes linked sizedHere argument settled judged
  refine FollowsAt.transfer rule _ _ (Whole.called child roles joint).part scope
    (fun packet => ⟨((spread (.tuple []) roles (resultsAt (roles.count true) packet.1)).reverse ++
        outputOf packet.1 :: wireOf packet.1 :: scope.1, packet.2),
      ∃ given, child.accepts (claim, scope.2) packet given, [wireOf packet.1]⟩)
    (fun _ told => told.scope) (fun _ told => told.wire) rfl rfl rfl ?_ ?_
  · simp only [Whole.part, Whole.called, found, Interaction.inFrame]
    rfl
  · intro path packet _
    have long : held.length = (spread (Val.tuple []) roles
        (resultsAt (roles.count true) packet.1)).length := by
      rw [spread_length, ← plays, List.length_map]
    refine ⟨?_, ?_, rfl, rfl, ?_⟩
    · simp only [Frame.called, frameOf, count]
      rw [valuesOf_reverse_append held _ _ _ long,
        valuesOf_spread _ held roles (resultsAt (roles.count true) packet.1) plays
          (padded_length _ _)]
      rfl
    · simp only [Frame.called, frameOf]
      rw [valuesOf_reverse_append seen _ _ _ (by rw [spread_length, wide]),
        valuesOf_none seen _ idle (by rw [spread_length, wide])]
      rfl
    · constructor
      · rintro ⟨given, accepts, _⟩
        exact ⟨rfl, given, accepts⟩
      · rintro ⟨_, given, accepts⟩
        exact ⟨given, accepts, rfl⟩

end

end Demonstrandum.Source.Law
