module

public import Demonstrandum.Source.Loop

/-!
# A loop whose body agrees with another interaction

The rounds of a loop are the iteration of its rounds, each the body's block carried in the
round's frame (`Block.rounds`). Each round's body may be any interaction between frames whose
output function reads the frame after it (`Block.roundsOf`), and so a loop whose body agrees with
another interaction at the frames of its rounds agrees with the rounds of that interaction: a
loop of calls with the rounds of the child carried in each round's frame.

**The law of rounds whose bodies agree** (`Block.roundsOf_agreeAt`). Two bodies agree at the
frame of a round where a predicate of the round and its start holds, each with an output function
that selects; an end of a round at which it accepts keeps the predicate for the next round; and
the two hearings are in step at a relation of their transcripts at any two starts whose hearer's
values are the same, at which the transcripts give the same entries of the rounds. Then the
rounds agree at a frame where the predicate holds at the start. Two parts carry the proof: the
rounds agree at the start (`Demonstrandum.Interaction.AgreeAt.iterate`, at the end of a round
that accepts nothing the rounds after in step from the hearer's values alone,
`Demonstrandum.Interaction.iterate_inStep`), and their transcripts are related round by round, so
the frames after them are the same; the two facts are one hearing in step at both relations
(`Demonstrandum.Hearing.InStep.and`), carried into the frame
(`Demonstrandum.Interaction.inFrame_agreeAt`).

The predicate is what the law of a call asks of a frame: a call agrees with its child at a frame
whose decision holds the claim. A round's output keeps the frame before the loop
(`Block.roundOf_fixes`), and so the hearer's values of every round.

**The law of a loop with another body** (`Block.loop_agreeAt_roundsOf`): the law of a loop
(`Block.loop_agreeAt`) followed by the law of rounds whose bodies agree, with the body's block on
one side. Where the hearer counts the rounds, the hearing of the loop is in step with the rounds
of the other body at any two frames of the same hearer's values (`Block.loop_inStep_roundsOf`),
from the hearing of the loop (`Block.loop_inStep`): the entry that the loop binds is the
sequence of the rounds' entries.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

section Rounds

variable (I) {count : Nat} {over results : List Nat} {carried : List (Ty × Nat)}
  {Transcript Later : Type}

/-- **A round accepts only the values carried that its output reads**: the frame before the
loop beside the values at the results of the frame after the body. -/
theorem Block.roundOf_fixes (round : Nat)
    (inner : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier))
    (innerAfter : Frame I.carrier → Transcript → Frame I.carrier) :
    (Block.roundOf I over results round inner innerAfter).Fixes
      (Block.roundOutputOf I over results round innerAfter) := by
  rintro start ⟨heard, ⟨⟩⟩ ⟨kept, values⟩ ⟨-, same, found⟩
  simp only at same found
  subst same
  simp [Block.roundOutputOf, Block.carryOutput, found]

/-- The body in a round's frame selects the frame before the loop beside the frame after the
body that its function reads, where the body selects that frame. -/
theorem Block.roundOf_selects_body [DecidableEq (CoinTypeOf v)] {round : Nat}
    {inner : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier)}
    {innerAfter : Frame I.carrier → Transcript → Frame I.carrier}
    (selects : inner.Selects innerAfter) :
    (inner.inFrame (Frame.round over round) fun start (_ : Transcript) after =>
        (start.1, after)).Selects
      fun start transcript => (start.1, innerAfter (Frame.round over round start) transcript) := by
  rintro start path transcript _ reached ⟨after, accepted, rfl⟩
  exact congrArg (Prod.mk start.1) (selects _ path transcript after reached accepted)

/-- **Rounds whose bodies agree** at the round's frame agree at its start. -/
theorem Block.roundOf_agreeAt [DecidableEq (CoinTypeOf v)] {round : Nat}
    {inner : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier)}
    {other : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Later
      (Frame I.carrier)}
    {innerAfter : Frame I.carrier → Transcript → Frame I.carrier}
    {otherAfter : Frame I.carrier → Later → Frame I.carrier}
    (selects : inner.Selects innerAfter) (selectsOther : other.Selects otherAfter)
    {start : Frame I.carrier × List (Val I.carrier)}
    (agree : inner.AgreeAt (Frame.round over round start) other) :
    (Block.roundOf I over results round inner innerAfter).AgreeAt start
      (Block.roundOf I over results round other otherAfter) :=
  Interaction.AgreeAt.seq
    (Interaction.inFrame_agreeAt (Interaction.agreeAt_iff.mp agree) (fun _ _ same => same)
      fun _ _ _ _ => rfl)
    (Block.roundOf_selects_body I selects) (Block.roundOf_selects_body I selectsOther)
    (fun _ _ _ _ _ => .refl _ _) fun _ _ _ _ _ _ => rfl

/-- The hearings of two rounds are in step where the hearings of their bodies are, at the
relation of the bodies' transcripts. -/
theorem Block.roundOf_inStep {round : Nat}
    {inner : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier)}
    {other : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Later
      (Frame I.carrier)}
    {innerAfter : Frame I.carrier → Transcript → Frame I.carrier}
    {otherAfter : Frame I.carrier → Later → Frame I.carrier}
    {related : Transcript → Later → Prop} {start start' : Frame I.carrier × List (Val I.carrier)}
    (inStep : Hearing.InStep related (inner.hearing (Frame.round over round start))
      (other.hearing (Frame.round over round start'))) :
    Hearing.InStep (fun heard heardOther => related heard.1 heardOther.1)
      ((Block.roundOf I over results round inner innerAfter).hearing start)
      ((Block.roundOf I over results round other otherAfter).hearing start') :=
  inStep.bind fun _ _ holds => .done holds

/-- **The hearings of rounds whose bodies are in step** at any two starts of the same hearer's
values are in step at two such starts, the transcripts related round by round. -/
theorem Block.roundsOf_inStep
    {inner : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier)}
    {other : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Later
      (Frame I.carrier)}
    {innerAfter : Nat → Frame I.carrier → Transcript → Frame I.carrier}
    {otherAfter : Nat → Frame I.carrier → Later → Frame I.carrier}
    {related : Transcript → Later → Prop}
    (inStep : ∀ round (start start' : Frame I.carrier × List (Val I.carrier)),
      start.1.hearer = start'.1.hearer →
      Hearing.InStep related ((inner round).hearing (Frame.round over round start))
        ((other round).hearing (Frame.round over round start')))
    (rounds first : Nat) (start start' : Frame I.carrier × List (Val I.carrier))
    (same : start.1.hearer = start'.1.hearer) :
    Hearing.InStep (fun heard heardOther => List.Forall₂ (fun one another => related one.1 another.1)
        (Rounds.toList rounds heard) (Rounds.toList rounds heardOther))
      ((Interaction.iterate (fun round => Block.roundOf I over results round (inner round)
          (innerAfter round)) (fun round => Block.roundOutputOf I over results round
          (innerAfter round)) rounds first).hearing start)
      ((Interaction.iterate (fun round => Block.roundOf I over results round (other round)
          (otherAfter round)) (fun round => Block.roundOutputOf I over results round
          (otherAfter round)) rounds first).hearing start') :=
  Interaction.iterate_inStep (fun start => start.1.hearer)
    (body := fun round => Block.roundOf I over results round (inner round) (innerAfter round))
    (bodyOther := fun round => Block.roundOf I over results round (other round)
      (otherAfter round))
    (round := fun round => Block.roundOutputOf I over results round (innerAfter round))
    (roundOther := fun round => Block.roundOutputOf I over results round (otherAfter round))
    (fun round _ _ same => Block.roundOf_inStep I (inStep round _ _ same)) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) rounds first start start' same

/-- **The law of rounds whose bodies agree.** Two bodies agree at the frame of each round where
a predicate of the round and its start holds, each with an output function that selects; a
round's accepted end keeps the predicate; the two hearings are in step at a relation of their
transcripts at any two starts of the same hearer's values, and related transcripts of the rounds
give the same entries. Then the rounds of the two bodies agree at a frame where the predicate
holds at the start. -/
theorem Block.roundsOf_agreeAt [DecidableEq (CoinTypeOf v)]
    {inner : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier)}
    {other : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Later
      (Frame I.carrier)}
    {innerAfter : Nat → Frame I.carrier → Transcript → Frame I.carrier}
    {otherAfter : Nat → Frame I.carrier → Later → Frame I.carrier}
    {entriesOf : Rounds (Transcript × Unit) count → Rounds (List (Val I.carrier) × Unit) count}
    {entriesOther : Rounds (Later × Unit) count → Rounds (List (Val I.carrier) × Unit) count}
    (related : Transcript → Later → Prop)
    (holds : Nat → Frame I.carrier × List (Val I.carrier) → Prop)
    (selects : ∀ round, (inner round).Selects (innerAfter round))
    (selectsOther : ∀ round, (other round).Selects (otherAfter round))
    (each : ∀ round start, holds round start →
      (inner round).AgreeAt (Frame.round over round start) (other round))
    (kept : ∀ round start heard next, holds round start →
      (Block.roundOf I over results round (inner round) (innerAfter round)).accepts start heard
        next → holds (round + 1) next)
    (inStep : ∀ round (start start' : Frame I.carrier × List (Val I.carrier)),
      start.1.hearer = start'.1.hearer →
      Hearing.InStep related ((inner round).hearing (Frame.round over round start))
        ((other round).hearing (Frame.round over round start')))
    (entries : ∀ heard heardOther,
      List.Forall₂ (fun one another => related one.1 another.1) (Rounds.toList count heard)
        (Rounds.toList count heardOther) →
      Rounds.toList count (entriesOf heard) = Rounds.toList count (entriesOther heardOther))
    {frame : Frame I.carrier}
    (initial : holds 0 (frame, (valuesAt frame.decision (carried.map (·.2))).getD [])) :
    (Block.roundsOf I count over results carried inner innerAfter entriesOf).AgreeAt frame
      (Block.roundsOf I count over results carried other otherAfter entriesOther) := by
  have agree := Interaction.AgreeAt.iterate holds
    (fun round start held => Block.roundOf_agreeAt I (selects round) (selectsOther round)
      (each round start held))
    (fun round => (Block.roundOf_fixes I round (inner round) (innerAfter round)).selects)
    (fun round => (Block.roundOf_fixes I round (other round) (otherAfter round)).selects)
    (fun round start _ heard result held _ accepted => by
      rw [Block.roundOf_fixes I round _ _ start heard result accepted]
      exact kept round start heard result held accepted)
    (fun round start _ heard heardOther rounds _ _ _ _ =>
      (Block.roundsOf_inStep I (innerAfter := innerAfter) (otherAfter := otherAfter) inStep rounds
        (round + 1) (Block.roundOutputOf I over results round (innerAfter round) start heard)
        (Block.roundOutputOf I over results round (otherAfter round) start heardOther)
        rfl).shape_eq)
    count 0 _ initial
  refine Interaction.inFrame_agreeAt
    ((Interaction.agreeAt_iff.mp agree).and (Block.roundsOf_inStep I (innerAfter := innerAfter)
      (otherAfter := otherAfter) inStep count 0 _ _ rfl))
    (fun _ _ both => both.1) fun heard heardOther both last => ?_
  simp only [Block.afterRounds, entries heard heardOther both.2]

end Rounds

section Loop

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat) {count : Nat} {over : List Nat} {body : Block} {results : List Nat}
  {carried : List (Ty × Nat)} {Later : Type}

/-- **The law of a loop with another body.** The block of a loop agrees, at a frame, with the
rounds of another body, where the law of a loop holds there (the hearer and the decision count
the same rounds, and the decision holds the values carried and the sequences read, each with an
item at every round), and the body's block and the other agree as the law of rounds whose bodies
agree asks, the entries of the rounds the other's. -/
theorem Block.loop_agreeAt_roundsOf [DecidableEq (CoinTypeOf v)] {bound : Size}
    (counted : sized place.naturals indices bound = .ok count)
    (decidedCount : sized bench.naturals indices bound = .ok count)
    {frame : Frame I.carrier} {initial read : List (Val I.carrier)}
    (carriedHeld : valuesAt frame.decision (carried.map (·.2)) = some initial)
    (overHeld : valuesAt frame.decision over = some read)
    (itemsHeld : ∀ round < count, (itemsAt read round).isSome)
    {other : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Later
      (Frame I.carrier)}
    {otherAfter : Nat → Frame I.carrier → Later → Frame I.carrier}
    {entriesOther : Rounds (Later × Unit) count → Rounds (List (Val I.carrier) × Unit) count}
    (related : List (Val I.carrier) → Later → Prop)
    (holds : Nat → Frame I.carrier × List (Val I.carrier) → Prop)
    (selectsOther : ∀ round, (other round).Selects (otherAfter round))
    (each : ∀ round start, holds round start →
      (Block.interaction I place bench answers (Block.roundIndices indices count round)
        body).AgreeAt (Frame.round over round start) (other round))
    (kept : ∀ round start heard next, holds round start →
      (Block.round I place bench answers indices count over body results round).accepts start
        heard next → holds (round + 1) next)
    (inStep : ∀ round (start start' : Frame I.carrier × List (Val I.carrier)),
      start.1.hearer = start'.1.hearer →
      Hearing.InStep related
        ((Block.interaction I place bench answers (Block.roundIndices indices count round)
          body).hearing (Frame.round over round start))
        ((other round).hearing (Frame.round over round start')))
    (entries : ∀ heard heardOther,
      List.Forall₂ (fun one another => related one.1 another.1) (Rounds.toList count heard)
        (Rounds.toList count heardOther) →
      Rounds.toList count heard = Rounds.toList count (entriesOther heardOther))
    (initialHolds : holds 0 (frame, initial)) :
    (Block.interaction I place bench answers indices
        (Block.loop bound carried over body results)).AgreeAt frame
      (Block.roundsOf I count over results carried other otherAfter entriesOther) :=
  (Block.loop_agreeAt place bench answers indices counted decidedCount carriedHeld overHeld
    itemsHeld).trans (Block.roundsOf_agreeAt I related holds
      (fun round => (Block.after_fixes place bench answers _ body).selects) selectsOther each kept
      inStep entries (by rw [carriedHeld]; exact initialHolds))

/-- **The hearing of a loop is in step with the rounds of another body** at two frames of the
same hearer's values, where the hearer counts the rounds and the hearings of the body's block
and of the other are in step at any two starts of the same hearer's values: the entry that the
loop binds is the sequence of rounds related round by round to the other's. -/
theorem Block.loop_inStep_roundsOf {bound : Size}
    (counted : sized place.naturals indices bound = .ok count)
    {other : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Later
      (Frame I.carrier)}
    {otherAfter : Nat → Frame I.carrier → Later → Frame I.carrier}
    {entriesOther : Rounds (Later × Unit) count → Rounds (List (Val I.carrier) × Unit) count}
    {related : List (Val I.carrier) → Later → Prop}
    (inStep : ∀ round (start start' : Frame I.carrier × List (Val I.carrier)),
      start.1.hearer = start'.1.hearer →
      Hearing.InStep related
        ((Block.interaction I place bench answers (Block.roundIndices indices count round)
          body).hearing (Frame.round over round start))
        ((other round).hearing (Frame.round over round start')))
    (frame frame' : Frame I.carrier) (same : frame.hearer = frame'.hearer) :
    Hearing.InStep (fun entries heardOther => ∃ heard, entries =
        [Block.sequenceOf (Rounds.toList count heard)] ∧
        List.Forall₂ (fun one another => related one.1 another.1) (Rounds.toList count heard)
          (Rounds.toList count heardOther))
      ((Block.interaction I place bench answers indices
        (Block.loop bound carried over body results)).hearing frame)
      ((Block.roundsOf I count over results carried other otherAfter entriesOther).hearing
        frame') :=
  (Block.loop_inStep place bench answers indices counted frame).trans
    (Block.roundsOf_inStep I (otherAfter := otherAfter) inStep count 0 _ _ same)
    fun _ heard _ bound pairs =>
      ⟨heard, bound, pairs⟩

end Loop

end

end Demonstrandum.Source
