module

import Demonstrandum.Source.Unsized.Speaking.Drawn
import Demonstrandum.Source.Unsized.Speaking.Wire

/-!
# What is asked of a value that a role samples for itself

A program samples a Boolean and gives it back. With the sample drawn it passes, with no error,
exactly where both Booleans are good (`passes_iff`). One way is the rule of an operation of a
speaker's own, which asks for every value (`Demonstrandum.Source.Law.passes_own`). The other is that
a run which passes with its samples drawn passes at every tape (`FailsAtMost.at_tape`), for some
tape has each of the two at its first place.

That the samples are drawn is asked there. Another answer may give every sample a value and always
the same one: with `true` the program passes where `true` alone is good, and at a tape that begins
with `false` it does not (`always_is_no_source`).
-/

namespace DemonstrandumTests.Source.Unsized.Drawn

open Demonstrandum Demonstrandum.Source.Law Quod.Datum OracleSpec OracleComp

variable {I : Interpretation ⟨[], [], [], []⟩}

/-- A sample of a Boolean. -/
def sample : Operation I := ⟨Core.sample, [], [.bool], rfl, ()⟩

/-- The program that gives it back. -/
def sampled : Process I Bool :=
  liftM ((signature I).query (.inl sample)) >>= fun value => pure value

/-- What hears nothing. -/
def silent : Hearing (Val I.carrier) (CoinTypeOf ⟨[], [], [], []⟩) (CoinOf I) Unit := .done ()

/-- Read at the wire the sample is an operation of the speaker's own. -/
theorem sampled_own : simulateQ (classify I) (sampled (I := I)) =
    liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query (.inr (.inl sample))) >>=
      fun value => pure value := by
  have own : classify I (.inl sample) = liftM ((wireSpec (Val I.carrier) (CoinOf I) +
      signature I).query (.inr (.inl sample))) := by
    have first : (Core.sample.key = Core.send.key) = False := eq_false (by decide)
    have second : (Core.sample.key = Core.getCoin.key) = False := eq_false (by decide)
    simp only [classify, sample, first, second, ite_false]
  unfold sampled
  rw [simulateQ_bind]
  exact congrArg (· >>= _) (((simulateQ_query (classify I) _).trans (id_map _)).trans own)

variable [∀ type, SampleableType (CoinOf I type)]

/-- A tape of which each place has this Boolean. -/
noncomputable def tapeOf (value : Bool) : Tape I := fun _ type =>
  if same : type = ⟨.bool, rfl⟩ then cast (congrArg (CoinOf I) same.symm) value
  else Classical.choice (SampleableType.nonempty (CoinOf I type))

/-- At a tape the program gives the Boolean at the first place. -/
theorem sampled_at (value : Bool) : resolved I (tapeOf value) sampled = pure value := by
  unfold sampled
  rw [resolved_sample sample rfl rfl]
  rfl

/-- What a program gives that does nothing else is good where the program passes. -/
theorem good_of_pure {value : Bool} {good : Bool → Prop}
    (passes : FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly silent
      (simulateQ (classify I) (pure value)) (fun _ => good) 0) : good value := by
  obtain ⟨_, _, _, ended, -, holds⟩ := FailsAtMost.chosen passes fun _ type =>
    Classical.choice (SampleableType.nonempty (CoinOf I type))
  cases ended
  exact holds

/-- **With its sample drawn, the program passes exactly where both Booleans are good.** -/
theorem passes_iff (good : Bool → Prop) :
    FailsAtMost (drawing I).handler uniformly silent (simulateQ (classify I) sampled)
      (fun _ => good) 0 ↔ ∀ value, good value := by
  refine ⟨fun passes value => ?_, fun all => ?_⟩
  · have at_tape := passes.at_tape (tapeOf value)
    rw [sampled_at] at at_tape
    exact good_of_pure at_tape
  · rw [sampled_own]
    exact passes_own ((drawing I).samples sample rfl) fun value => .pure (all value)

/-- An operation of a speaker's own that is always answered with one value: the program passes where
what follows that value does. -/
theorem passes_after {ι CoinType Message α Transcript : Type} {own : OracleSpec.{0, 0} ι}
    {Coin : CoinType → Type} [DecidableEq CoinType] {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript} {good : Transcript → α → Prop} {asked : ι}
    {value : own.Range asked} (given : answer asked = pure value)
    {rest : own.Range asked → Demonstrandum.Speaking own Message Coin α}
    (passes : FailsAtMost answer source hearing (rest value) good 0) :
    FailsAtMost answer source hearing
      (liftM ((wireSpec Message Coin + own).query (.inr asked)) >>= rest) good 0 := by
  unfold FailsAtMost
  rw [Speaking.said_own, given, pure_bind]
  exact passes

/-- What answers every sample of a Boolean with `true`, one of another type with some value of it,
and nothing else. -/
noncomputable def always : Answering I where
  handler := fixedly ⟨fun
    | .inl operation =>
      if coin : GroundTy.isCoin _ operation.reply = true then
        some (tapeOf true 0 ⟨operation.reply, coin⟩)
      else none
    | .inr _ => none⟩
  samples operation key := by
    have coin := sample_isCoin operation key
    simp [fixedly, coin]

/-- **Control of the source**: with that answer the program passes where `true` alone is good, and
it does not at a tape with the other. -/
theorem always_is_no_source :
    FailsAtMost (always (I := I)).handler uniformly silent (simulateQ (classify I) sampled)
        (fun _ => (· = true)) 0 ∧
      ¬ FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly silent
        (simulateQ (classify I) (resolved I (tapeOf false) sampled)) (fun _ => (· = true)) 0 := by
  constructor
  · rw [sampled_own]
    have given : (always (I := I)).handler (.inl sample) = (pure true : OptionT ProbComp Bool) :=
      rfl
    exact passes_after (own := signature I) given (.pure rfl)
  · rw [sampled_at]
    exact fun passes => Bool.false_ne_true (good_of_pure (good := (· = true)) passes)

end DemonstrandumTests.Source.Unsized.Drawn
