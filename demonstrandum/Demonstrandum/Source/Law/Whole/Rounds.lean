module

public import Demonstrandum.Source.Follows.Loop
public import Demonstrandum.Source.Law.Whole
import Demonstrandum.Source.Law.Whole.Transfer

/-!
# The rounds of a loop as a whole

`Whole.rounds` is a loop as a whole: its rounds from the values that it starts with, each round the
whole of its body at the carried values and at the items of the sequences that the loop reads
(`itemsOf`). `Follows.rounds` is its rule: a loop follows the rounds of its body, where the body's
steps follow it at every round below the count and every state of as many carried values. The items
are in no view.
-/

namespace Demonstrandum.Source.Law

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- What a group holds of values put on a scope, the last first. -/
theorem valuesOf_reverse_append {α : Type} : ∀ (marks : List (Option Nat)) (values : List α)
    (levels : List (Option Nat)) (rest : List α), marks.length = values.length →
    valuesOf (marks.reverse ++ levels) (values.reverse ++ rest) =
      (valuesOf marks values).reverse ++ valuesOf levels rest
  | [], [], _, _, _ => rfl
  | mark :: marks, value :: values, levels, rest, long => by
    have shorter : marks.length = values.length := by simpa using long
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [valuesOf_reverse_append marks values (mark :: levels) (value :: rest) shorter]
    cases mark <;> simp [valuesOf]
  | [], _ :: _, _, _, long => by simp at long
  | _ :: _, [], _, _, long => by simp at long

/-- A group that holds none of some values holds nothing of them. -/
theorem valuesOf_none {α : Type} :
    ∀ (seen : List (Option Nat)) (values : List α), (∀ level ∈ seen, level = none) →
      seen.length = values.length → valuesOf seen values = []
  | [], [], _, _ => rfl
  | level :: seen, value :: values, idle, long => by
    obtain rfl := idle level (List.mem_cons_self ..)
    simp only [List.length_cons, Nat.add_right_cancel_iff] at long
    simpa [valuesOf] using valuesOf_none seen values
      (fun other inside => idle other (List.mem_cons_of_mem _ inside)) long
  | [], _ :: _, _, long => by simp at long
  | _ :: _, [], _, long => by simp at long

/-- **The items of a round**: of each sequence that a loop reads, the item at the round where
the scope has a sequence with an item there, and the empty tuple otherwise, which is what
stands in a scope for a value that is not everyone's. -/
def itemsOf (scope : List (Val I.carrier)) (over : List Nat) (round : Nat) :
    List (Val I.carrier) :=
  over.map fun (position : Nat) =>
    match scope[position]? with
    | some (.sequence items) => items[round]?.getD (.tuple [])
    | _ => .tuple []

/-- An item stands for each sequence that is read. -/
theorem itemsOf_length (scope : List (Val I.carrier)) (over : List Nat) (round : Nat) :
    (itemsOf scope over round).length = over.length :=
  List.length_map ..

/-- **Items at no level are in no view**: a group that holds none of them holds of the values that
have them before what it holds of the others. -/
theorem valuesOf_items (scope : List (Val I.carrier)) (over : List Nat) (round : Nat)
    (levels : List (Option Nat)) (rest : List (Val I.carrier)) :
    valuesOf (over.map (fun _ => none) ++ levels) ((itemsOf scope over round).reverse ++ rest) =
      valuesOf levels rest := by
  have turned : over.map (fun _ => (none : Option Nat)) = (over.map fun _ => none).reverse := by
    simp
  rw [turned, valuesOf_reverse_append _ _ _ _ (by rw [List.length_map, itemsOf_length]),
    valuesOf_none _ _ (by simp) (by rw [List.length_map, itemsOf_length])]
  rfl

/-- **The rounds of a loop from a state**, the carried values and what is kept. A round is the
body at the carried values, the last first, before what stands around it at the round (`outer`). The
rounds end with the last state, whether the checks of every round hold, and a tuple of fields a
round. -/
def Whole.roundsFrom (body : Nat → Whole I Message Kept) (outer : Nat → List (Val I.carrier))
    (nextOf : Scope I Kept → List (Val I.carrier)) :
    (rounds first : Nat) → Scope I Kept →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
        (Scope I Kept × Prop × List (Val I.carrier))
  | 0, _, state => .done (state, True, [])
  | rounds + 1, first, state =>
    (body first (state.1.reverse ++ outer first, state.2)).bind fun told =>
      (Whole.roundsFrom body outer nextOf rounds (first + 1) (nextOf told.scope, told.scope.2)).map
        fun rest => (rest.1, told.holds ∧ rest.2.1, .tuple told.wire :: rest.2.2)

/-- **A loop**: its rounds from the first carried values, each with the items of the sequences at
the positions `over` between the carried values and the loop's values, the last first; the scope
after has the sequence of the rounds' fields before the last carried values. -/
def Whole.rounds (body : Nat → Whole I Message Kept) (count : Nat) (over : List Nat)
    (startOf nextOf : Scope I Kept → List (Val I.carrier)) : Whole I Message Kept :=
  fun scope => (Whole.roundsFrom body (fun round => (itemsOf scope.1 over round).reverse ++ scope.1)
      nextOf count 0 (startOf scope, scope.2)).map
    fun last => ⟨(.sequence last.2.2.toArray :: last.1.1.reverse ++ scope.1, last.1.2), last.2.1,
      [.sequence last.2.2.toArray]⟩

/-- A round that has the same around it as every other runs at the carried values before that. -/
theorem Whole.roundsFrom_same (body : Nat → Whole I Message Kept) (outer : List (Val I.carrier))
    (nextOf : Scope I Kept → List (Val I.carrier)) (rounds first : Nat) (state : Scope I Kept) :
    Whole.roundsFrom body (fun _ => outer) nextOf (rounds + 1) first state =
      (body first (state.1.reverse ++ outer, state.2)).bind fun told =>
        (Whole.roundsFrom body (fun _ => outer) nextOf rounds (first + 1)
          (nextOf told.scope, told.scope.2)).map
            fun rest => (rest.1, told.holds ∧ rest.2.1, .tuple told.wire :: rest.2.2) :=
  rfl

/-- **A loop that reads no sequence** has the loop's values alone around every round. -/
theorem Whole.rounds_unread (body : Nat → Whole I Message Kept) (count : Nat)
    (startOf nextOf : Scope I Kept → List (Val I.carrier)) :
    Whole.rounds body count [] startOf nextOf = fun scope =>
      (Whole.roundsFrom body (fun _ => scope.1) nextOf count 0 (startOf scope, scope.2)).map
        fun last => ⟨(.sequence last.2.2.toArray :: last.1.1.reverse ++ scope.1, last.1.2),
          last.2.1, [.sequence last.2.2.toArray]⟩ :=
  rfl

/-- The body of a round as a part over the loop's scope and a state. -/
def roundPart (body : Nat → Whole I Message Kept) (over : List Nat) (round : Nat) :
    Part I Message (Scope I Kept × Scope I Kept) (Told I Kept) (Scope I Kept) where
  hearing held := body round
    (held.2.1.reverse ++ ((itemsOf held.1.1 over round).reverse ++ held.1.1), held.2.2)
  accepts _ told after := after = told.scope ∧ told.holds

/-- The frame after a round's body. -/
def roundNext (_ : Nat) (_ : Scope I Kept × Scope I Kept) (told : Told I Kept) : Scope I Kept :=
  told.scope

/-- The fields of a round. -/
def roundFields (_ : Nat) (_ : Scope I Kept × Scope I Kept) (told : Told I Kept) :
    List (Val I.carrier) :=
  told.wire

/-- The state that the next round starts at. -/
def roundKeep (scope : Scope I Kept) (nextOf : Scope I Kept → List (Val I.carrier))
    (inner : Scope I Kept) : Scope I Kept × Scope I Kept :=
  (scope, (nextOf inner, inner.2))

/-- The rounds of the loop rule's part are in step with the rounds of the whole, and at related
ends they have one last state, one list of fields and one acceptance. -/
theorem rounds_inStep (body : Nat → Whole I Message Kept) (over : List Nat) (scope : Scope I Kept)
    (nextOf : Scope I Kept → List (Val I.carrier)) (width count : Nat)
    (keeps : ∀ round (state : Scope I Kept) path told, round < count → state.1.length = width →
      (body round (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1),
        state.2)).advance path = some (.done told) → (nextOf told.scope).length = width) :
    ∀ (rounds first : Nat) (state : Scope I Kept), first + rounds = count →
      state.1.length = width →
    Hearing.InStep (fun (transcript : Rounds (Told I Kept) rounds)
        (last : Scope I Kept × Prop × List (Val I.carrier)) =>
        Interaction.iterateOutput (loopOutput roundNext (roundKeep scope nextOf)) rounds first
          (scope, state) transcript = (scope, last.1) ∧
        last.1.1.length = width ∧
        roundItems roundFields (loopOutput roundNext (roundKeep scope nextOf)) rounds first
          (scope, state) transcript = last.2.2 ∧
        ((Interaction.iterate (fun round => (roundPart body over round).observed (roundNext round)
            (roundKeep scope nextOf)) (loopOutput roundNext (roundKeep scope nextOf)) rounds
            first).accepts (scope, state) transcript
          (Interaction.iterateOutput (loopOutput roundNext (roundKeep scope nextOf)) rounds first
            (scope, state) transcript) ↔ last.2.1))
      ((Interaction.iterate (fun round => (roundPart body over round).observed (roundNext round)
        (roundKeep scope nextOf)) (loopOutput roundNext (roundKeep scope nextOf)) rounds
        first).hearing (scope, state))
      (Whole.roundsFrom body (fun round => (itemsOf scope.1 over round).reverse ++ scope.1) nextOf
        rounds first state) := by
  intro rounds
  induction rounds with
  | zero =>
    intro first state _ long
    exact .done ⟨rfl, long, rfl, by simp [Interaction.iterate, Interaction.identity,
      Interaction.iterateOutput]⟩
  | succ rounds ih =>
    intro first state total long
    refine Hearing.InStep.bind
      (hearing := body first
        (state.1.reverse ++ ((itemsOf scope.1 over first).reverse ++ scope.1), state.2))
      (other := body first
        (state.1.reverse ++ ((itemsOf scope.1 over first).reverse ++ scope.1), state.2))
      (Hearing.InStep.refl _).reached ?_
    rintro told _ ⟨rfl, path, reached, _⟩
    have longer := keeps first state path told (by omega) long reached
    refine (ih (first + 1) (nextOf told.scope, told.scope.2) (by omega) longer).map ?_
    rintro later rest ⟨output, wide, items, accepts⟩
    refine ⟨output, wide, congrArg (Val.tuple told.wire :: ·) items, ?_⟩
    constructor
    · rintro ⟨⟨⟨_, holds⟩, _⟩, others⟩
      exact ⟨holds, accepts.mp others⟩
    · rintro ⟨holds, others⟩
      exact ⟨⟨⟨rfl, holds⟩, rfl⟩, accepts.mpr others⟩

/-- **A loop follows the rounds of its body** over the scope. The carried values have the levels
`held` for the group and `seen` for the reader; a round starts with them, the last first, before
the items of the sequences that the loop reads and the loop's values, and the scope after the loop
has the sequence of the rounds' fields before the last carried values. **The items are in no view**:
their level is `none` for the group and for the reader, so the steps of both read no sequence.
Asked: the count for both, the first carried values of both at their
positions, the body's steps at every round below the count and every state of as many carried
values, and that the body's two results are the next carried values of both. -/
theorem Follows.rounds {site : Site I Inner Message Kept}
    {group reader held seen after readerAfter : List (Option Nat)} (first second : Nat)
    {bound : Size} {carried shown : List (Ty × Nat)} {steps readerSteps : List Local}
    {positions results over : List Nat} {count : Nat} {body : Nat → Whole I Message Kept}
    {startOf nextOf : Scope I Kept → List (Val I.carrier)} {scope : Scope I Kept}
    (sizedLive : sized site.place.naturals site.indices bound = .ok count)
    (sizedShown : sized site.bench.naturals site.indices bound = .ok count)
    (width : positions.length = carried.length) (wide : seen.length = held.length)
    (long : (startOf scope).length = held.length)
    (startsLive : valuesAt (valuesOf group scope.1) (carried.map (·.2)) =
      some (valuesOf held (startOf scope)))
    (startsShown : valuesAt (valuesOf reader scope.1) (shown.map (·.2)) =
      some (valuesOf seen (startOf scope)))
    (follows : ∀ round (state : Scope I Kept), round < count → state.1.length = held.length →
      Follows (site.atRound count round) (held.reverse ++ (over.map (fun _ => none) ++ group))
        (seen.reverse ++ (over.map (fun _ => none) ++ reader)) after readerAfter steps readerSteps
        (body round)
        (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2))
    (keeps : ∀ round (state : Scope I Kept) path told, round < count →
      state.1.length = held.length →
      (body round (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1),
        state.2)).advance path = some (.done told) →
        (nextOf told.scope).length = held.length ∧
        valuesAt (valuesOf after told.scope.1) positions =
          some (valuesOf held (nextOf told.scope)) ∧
        valuesAt (valuesOf readerAfter told.scope.1) results =
          some (valuesOf seen (nextOf told.scope))) :
    Follows site group reader (some first :: held.reverse ++ group)
      (some second :: seen.reverse ++ reader)
      [.loop bound carried [] (.mk steps positions)]
      [.loop bound shown [] (.mk readerSteps results)]
      (Whole.rounds body count over startOf nextOf) scope := by
  have rule := FollowsAt.loop site (frameOf group reader) (frameOf held seen)
    (frameOf after readerAfter) bound carried shown steps readerSteps positions results count
    (roundPart body over) roundNext roundFields (roundKeep scope nextOf)
    (fun scope => (startOf scope, scope.2)) (fun _ state => state.1.length = held.length) scope
    sizedLive sizedShown width startsLive startsShown rfl long
    (fun round state below longer =>
      FollowsAt.transfer (follows round state below longer) _ _ (roundPart body over round)
        (scope, state) id (roundNext round) (roundFields round)
        ((valuesOf_reverse_append held state.1 _ _ longer.symm).trans
          (congrArg (_ ++ ·) (valuesOf_items scope.1 over round group scope.1)))
        ((valuesOf_reverse_append seen state.1 _ _ (wide.trans longer.symm)).trans
          (congrArg (_ ++ ·) (valuesOf_items scope.1 over round reader scope.1)))
        rfl (Hearing.map_id _).symm fun _ _ _ => ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩)
    (fun round state path told below longer reached =>
      have ⟨next, lives, shows⟩ := keeps round state path told below longer reached
      ⟨(nextOf told.scope, told.scope.2), rfl, lives, shows, rfl, next⟩)
  refine FollowsAt.along rule _ _ (Whole.rounds body count over startOf nextOf).part scope
    (fun _ told => told.scope) (fun _ told => told.wire) rfl rfl rfl ?_
  have inner := rounds_inStep body over scope nextOf held.length count
    (fun round state path told below longer reached =>
      (keeps round state path told below longer reached).1)
    count 0 (startOf scope, scope.2) (by omega) long
  refine inner.trans (Hearing.inStep_map _ _).swap ?_
  rintro transcript last _ ⟨output, longer, items, accepts⟩ rfl
  have wire : loopWire roundFields roundNext (roundKeep scope nextOf)
      (fun scope => (startOf scope, scope.2)) count scope transcript =
        .sequence last.2.2.toArray := by
    simp only [loopWire, items]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Frame.looped, Frame.carried, loopNext, output, wire, frameOf]
    exact congrArg (_ :: ·)
      (valuesOf_reverse_append held last.1.1 group scope.1 longer.symm).symm
  · simp only [Frame.looped, Frame.carried, loopNext, output, wire, frameOf]
    exact congrArg (_ :: ·)
      (valuesOf_reverse_append seen last.1.1 reader scope.1 (wide.trans longer.symm)).symm
  · simp only [Frame.looped, loopNext, output, frameOf]
  · simp only [wire]
  · constructor
    · rintro ⟨given, accepted, same⟩
      obtain rfl := (Prod.mk.inj same).1
      exact ⟨rfl, accepts.mp accepted⟩
    · rintro ⟨_, holds⟩
      exact ⟨_, accepts.mpr holds, rfl⟩

end

end Demonstrandum.Source.Law
