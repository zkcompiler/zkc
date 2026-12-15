module

public import Demonstrandum.Source.LoopRounds
public import DemonstrandumTests.Source.Blocks

/-!
# Controls of the law of rounds whose bodies agree

The law of rounds whose bodies agree (`Block.roundsOf_agreeAt`) asks seven things; each is
needed. The bodies here are interactions between frames written by hand: one hears nothing and
accepts the frame it starts from (`acceptsAll`), one hears nothing and accepts nothing
(`acceptsNone`), one hears a bit and accepts nothing (`hearsNone`). The rounds carry no value and
read no sequence. In each control, every condition but one holds, and the rounds do not agree.

- Without `each`: at the predicate that always holds, a body that accepts its frame and one that
  accepts nothing; the first's rounds accept and the second's accept nothing
  (`acceptsAll_not_agreeAt`). The same two bodies at the predicate that never holds are the
  control of `initial`.
- Without `kept`: two rounds, the predicate holding at the first round alone; the bodies agree
  there and not at the second (`laterNone_not_agreeAt`).
- Without `selects` or `selectsOther`: the same body twice, one output function giving a frame
  that the body does not accept (`elsewhere_not_agreeAt`).
- Without `entries`: the same body twice, with entries of the rounds that differ
  (`entries_not_agreeAt`).
- Without `inStep`: two rounds whose first rejects on both sides, the predicate holding there
  alone; at the second one body hears a bit and the other does not (`hears_not_agreeAt`).

These controls are also those of the laws below it, where it discharges their conditions: of the
law of rounds that agree at the claims that the rounds before reach
(`Interaction.AgreeAt.iterate`), whose `each`, `kept` and `rejected` are this law's `each`, `kept`
and `inStep`, and whose `left` and `right` its `selects` and `selectsOther` give; and of the law
of children in step carried in a frame (`Interaction.inFrame_agreeAt`), whose `accepts` and `puts`
are this law's agreement and `entries`. Two conditions have their own controls: rounds whose
output does not keep the key at which their bodies are in step are not in step
(`keyChanged_not_inStep`, the control of `keeps` in `Interaction.iterate_inStep`), and hearings in
step at one relation are not in step at it and another at which they are not
(`and_not_inStep`, the control of `Hearing.InStep.and`).
-/

namespace DemonstrandumTests.Source.LoopRounds

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources
open DemonstrandumTests.Source.Blocks (I V)

@[expose] public section

/-- A body between frames, with no transcript. -/
abbrev Body := Interaction Bool (CoinTypeOf vocabulary) (CoinOf I) (Frame I.carrier) Unit
  (Frame I.carrier)

/-- Hears nothing and accepts the frame that it starts from. -/
def acceptsAll : Body := ⟨fun _ => .done (), fun frame _ after => after = frame⟩

/-- Hears nothing and accepts nothing. -/
def acceptsNone : Body := ⟨fun _ => .done (), fun _ _ _ => False⟩

/-- Hears a bit and accepts nothing. -/
def hearsNone : Body := ⟨fun _ => .hear fun _ => .done (), fun _ _ _ => False⟩

/-- The frame that the body starts from. -/
def keep : Frame I.carrier → Unit → Frame I.carrier := fun frame _ => frame

/-- A frame that no body here starts from. -/
def elsewhere : Frame I.carrier → Unit → Frame I.carrier := fun _ _ => ⟨[.bool true], []⟩

/-- The entries of no value at every round. -/
def noEntries (count : Nat) : Rounds (Unit × Unit) count → Rounds (List V × Unit) count :=
  Rounds.map (fun _ => ([], ())) count

/-- The entries of the bit true at every round. -/
def trueEntries (count : Nat) : Rounds (Unit × Unit) count → Rounds (List V × Unit) count :=
  Rounds.map (fun _ => ([.bool true], ())) count

/-- The rounds of bodies that carry no value and read no sequence. -/
abbrev rounds (count : Nat) (inner : Nat → Body) (innerAfter : Nat → Frame I.carrier → Unit →
    Frame I.carrier) (entriesOf : Rounds (Unit × Unit) count → Rounds (List V × Unit) count) :=
  Block.roundsOf I count [] [] [] inner innerAfter entriesOf

/-- The empty frame. -/
abbrev empty : Frame I.carrier := ⟨[], []⟩

theorem acceptsAll_selects : acceptsAll.Selects keep := fun _ _ _ _ _ accepted => accepted.symm

theorem acceptsNone_selects (after : Frame I.carrier → Unit → Frame I.carrier) :
    acceptsNone.Selects after := fun _ _ _ _ _ refused => refused.elim

theorem hearsNone_selects (after : Frame I.carrier → Unit → Frame I.carrier) :
    hearsNone.Selects after := fun _ _ _ _ _ refused => refused.elim

/-- Bodies that hear nothing are in step at every two frames. -/
theorem silent_inStep {inner other : Body} (innerSilent : ∀ frame, inner.hearing frame = .done ())
    (otherSilent : ∀ frame, other.hearing frame = .done ()) (frame frame' : Frame I.carrier) :
    Hearing.InStep (fun _ _ => True) (inner.hearing frame) (other.hearing frame') := by
  rw [innerSilent, otherSilent]
  exact .done trivial

/-- Two interactions whose hearings end at once do not agree where one accepts an output there
that the other does not. -/
theorem not_agreeAt_of_done {Transcript Later : Type}
    {first : Interaction Bool (CoinTypeOf vocabulary) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier)}
    {second : Interaction Bool (CoinTypeOf vocabulary) (CoinOf I) (Frame I.carrier) Later
      (Frame I.carrier)}
    {frame : Frame I.carrier} {transcript : Transcript} {later : Later} {output : Frame I.carrier}
    (left : first.hearing frame = .done transcript) (right : second.hearing frame = .done later)
    (accepted : first.accepts frame transcript output)
    (refused : ¬ second.accepts frame later output) :
    ¬ first.AgreeAt frame second := fun agree => by
  have inStep := Interaction.agreeAt_iff.mp agree
  rw [left, right] at inStep
  cases inStep with | done related => exact refused ((related output).mp accepted)

/-- One round of the body that accepts its frame accepts the frame after the rounds. -/
theorem one_accepts (entriesOf : Rounds (Unit × Unit) 1 → Rounds (List V × Unit) 1) :
    (rounds 1 (fun _ => acceptsAll) (fun _ => keep) entriesOf).accepts empty (((), ()), ())
      (Block.afterRounds I 1 empty (entriesOf (((), ()), ())) (empty, [])) :=
  ⟨(empty, []), ⟨⟨⟨_, rfl, rfl⟩, rfl, rfl⟩, rfl⟩, rfl⟩

/-! ## Without `each`, and without `initial` -/

/-- **Control of `each` and of `initial`**: one round of the body that accepts its frame and one
of the body that accepts nothing do not agree. The conditions other than `each` hold at the
predicate that always holds, and those other than `initial` at the predicate that never holds:
both bodies select, they are in step at every two frames, and the entries are the same. -/
theorem acceptsAll_not_agreeAt :
    ¬ (rounds 1 (fun _ => acceptsAll) (fun _ => keep) (noEntries 1)).AgreeAt empty
      (rounds 1 (fun _ => acceptsNone) (fun _ => keep) (noEntries 1)) :=
  not_agreeAt_of_done rfl rfl (one_accepts _) fun ⟨_, ⟨⟨⟨_, never, _⟩, _⟩, _⟩, _⟩ => never

example (round : Nat) (start start' : Frame I.carrier × List V) :
    Hearing.InStep (fun _ _ => True) (acceptsAll.hearing (Frame.round [] round start))
      (acceptsNone.hearing (Frame.round [] round start')) :=
  silent_inStep (fun _ => rfl) (fun _ => rfl) _ _
example (heard heardOther : Rounds (Unit × Unit) 1) :
    Rounds.toList 1 (noEntries 1 heard) = Rounds.toList 1 (noEntries 1 heardOther) := rfl

/-! ## Without `kept` -/

/-- Accepts its frame at the first round, and nothing after. -/
def firstOnly : Nat → Body
  | 0 => acceptsAll
  | _ + 1 => acceptsNone

/-- **Control of `kept`**: at the predicate that holds at the first round alone, two rounds of
the body that accepts its frame and two of the one that accepts it at the first round alone agree
there and not after, and the rounds do not agree. The other conditions hold: the predicate holds
at the start, the bodies agree where it holds, they select, they are in step at every two frames,
and the entries are the same. -/
theorem laterNone_not_agreeAt :
    ¬ (rounds 2 (fun _ => acceptsAll) (fun _ => keep) (noEntries 2)).AgreeAt empty
      (rounds 2 firstOnly (fun _ => keep) (noEntries 2)) :=
  not_agreeAt_of_done (output := Block.afterRounds I 2 empty (noEntries 2 (((), ()), ((), ()), ()))
      (empty, [])) rfl rfl
    ⟨(empty, []), ⟨⟨⟨_, rfl, rfl⟩, rfl, rfl⟩, ⟨⟨_, rfl, rfl⟩, rfl, rfl⟩, rfl⟩, rfl⟩
    fun ⟨_, ⟨_, ⟨⟨⟨_, never, _⟩, _⟩, _⟩⟩, _⟩ => never

example (round : Nat) (start : Frame I.carrier × List V) (first : round = 0) :
    acceptsAll.AgreeAt (Frame.round [] round start) (firstOnly round) := by
  subst first
  exact .refl _ _
example (round : Nat) : (firstOnly round).Selects keep := by
  cases round
  · exact acceptsAll_selects
  · exact acceptsNone_selects _

/-! ## Without `selects` or `selectsOther` -/

/-- **Control of `selectsOther`**: one round of the body that accepts its frame, with the output
function that gives it, and one of the same body with an output function that gives a frame that
it does not accept, do not agree. The other conditions hold: the bodies are the same, and agree,
in step, at every frame; the first selects; the entries are the same. -/
theorem elsewhere_not_agreeAt :
    ¬ (rounds 1 (fun _ => acceptsAll) (fun _ => keep) (noEntries 1)).AgreeAt empty
      (rounds 1 (fun _ => acceptsAll) (fun _ => elsewhere) (noEntries 1)) :=
  not_agreeAt_of_done rfl rfl (one_accepts _) fun ⟨_, ⟨⟨⟨_, accepted, same⟩, _⟩, _⟩, _⟩ => by
    subst accepted
    simp [elsewhere, Frame.round] at same

/-- **Control of `selects`**: the same rounds, the other way round. -/
theorem elsewhere_not_agreeAt' :
    ¬ (rounds 1 (fun _ => acceptsAll) (fun _ => elsewhere) (noEntries 1)).AgreeAt empty
      (rounds 1 (fun _ => acceptsAll) (fun _ => keep) (noEntries 1)) :=
  fun ⟨inside, outside⟩ => elsewhere_not_agreeAt ⟨outside, inside⟩

/-! ## Without `entries` -/

/-- **Control of `entries`**: one round of the body that accepts its frame, with entries of no
value, and one of the same body with entries of the bit true, do not agree: the frames after the
rounds differ. The other conditions hold: the bodies are the same, select, and are in step at
every two frames. -/
theorem entries_not_agreeAt :
    ¬ (rounds 1 (fun _ => acceptsAll) (fun _ => keep) (noEntries 1)).AgreeAt empty
      (rounds 1 (fun _ => acceptsAll) (fun _ => keep) (trueEntries 1)) :=
  not_agreeAt_of_done rfl rfl (one_accepts _) fun ⟨_, ⟨⟨⟨_, accepted, same⟩, carried, _⟩, ended⟩,
      after⟩ => by
    simp only [Block.afterRounds, noEntries, trueEntries, Rounds.map, Rounds.toList,
      Block.sequenceOf, Frame.mk.injEq] at after
    simp at after

/-! ## Without `inStep` -/

/-- Rejects at the first round, and hears a bit at the second. -/
def thenHears : Nat → Body
  | 0 => acceptsNone
  | _ + 1 => hearsNone

/-- **Control of `inStep`**: two rounds whose first rejects on both sides, the second hearing a
bit on one side and nothing on the other, do not agree: their hearings are not of one shape. The
other conditions hold at the predicate that holds at the first round alone: it holds at the
start, the bodies agree there, no first round accepts, the bodies select, and the entries are the
same. -/
theorem hears_not_agreeAt :
    ¬ (rounds 2 thenHears (fun _ => keep) (noEntries 2)).AgreeAt empty
      (rounds 2 (fun _ => acceptsNone) (fun _ => keep) (noEntries 2)) := fun agree => by
  have inStep := Interaction.agreeAt_iff.mp agree
  cases inStep

/-! ## The conditions of the laws below it -/

/-- A body of Booleans that hears a bit at the claim true and nothing at the claim false. -/
def hearsAtTrue : Interaction Bool Unit (fun _ => Bool) Bool Unit Bool :=
  ⟨fun claim => if claim then .hear fun _ => .done () else .done (), fun _ _ _ => True⟩

/-- **Control of `keeps` in `Interaction.iterate_inStep`**: two rounds of a body in step with
itself at two claims of one key (the claim itself), the output of one keeping the claim and of the
other turning it, are not in step: at the second round one hears and the other does not. -/
theorem keyChanged_not_inStep (related : Rounds Unit 2 → Rounds Unit 2 → Prop) :
    ¬ Hearing.InStep related
      ((Interaction.iterate (fun _ => hearsAtTrue) (fun _ claim _ => claim) 2 0).hearing false)
      ((Interaction.iterate (fun _ => hearsAtTrue) (fun _ claim _ => !claim) 2 0).hearing
        false) := fun inStep => by
  cases inStep

example (claim claimOther : Bool) (same : claim = claimOther) :
    Hearing.InStep (fun _ _ => True) (hearsAtTrue.hearing claim) (hearsAtTrue.hearing claimOther) := by
  subst same
  cases claim
  · exact .done trivial
  · exact .hear fun _ => .done trivial

/-- **Control of `Hearing.InStep.and`**: hearings in step at one relation and not at another are
not in step at both. -/
theorem and_not_inStep :
    ¬ Hearing.InStep (Message := Bool) (CoinType := Unit) (Coin := fun _ => Bool)
      (fun (_ _ : Unit) => True ∧ False) (.done ()) (.done ()) := fun inStep => by
  cases inStep with | done both => exact both.2

end

end DemonstrandumTests.Source.LoopRounds
