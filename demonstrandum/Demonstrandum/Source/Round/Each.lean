module

public import Demonstrandum.Source.Round.Record
public import Demonstrandum.Theory.Bounds

/-!
# An error for each challenge

The author's part of a round (`Demonstrandum.Source.Round.Argument`) has one error for a block of
challenges. An author who follows a condition from challenge to challenge has one for each, and
says after each of them what holds: this is the round-by-round form of a protocol on paper. It is a
special case. The conditions inside a block are left out, and the error of a block is the sum of the
errors of its challenges (`Each.Points.sound_byBlock`), by the union bound.

A row of challenges is one entry here, with one error for all its challenges.
-/

namespace Demonstrandum.Source.Round.Each

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v) (At : OracleLabel → Type)

/-- The conditions along a wire, one before each entry and one at the end, at the values so far. -/
def Points : List Entry → Type
  | [] => Prop
  | entry :: rest => Prop × (entry.Value I At → Points rest)

/-- The errors along a wire: one for each entry that is drawn. -/
def Errors : List Entry → Type
  | [] => Unit
  | .said _ :: rest | .committed _ :: rest => Errors rest
  | .drawn _ :: rest | .row _ _ :: rest => ENNReal × Errors rest

variable {I At}

/-- The condition where a wire starts. -/
def Points.here : {wire : List Entry} → Points I At wire → Prop
  | [], points => points
  | _ :: _, points => points.1

/-- The condition where a wire ends, at its values. -/
def Points.last : {wire : List Entry} → Points I At wire → Values I At wire → Prop
  | [], points, _ => points
  | _ :: _, points, values => (points.2 values.1).last values.2

/-- The conditions with those inside a block left out. -/
def Points.byBlock : (inside : Bool) → {wire : List Entry} → Points I At wire →
    Round.Points I At inside wire
  | _, [], points => points
  | _, .said _ :: _, points | _, .committed _ :: _, points =>
    (points.1, fun value => (points.2 value).byBlock false)
  | false, .drawn _ :: _, points | false, .row _ _ :: _, points =>
    (points.1, fun value => (points.2 value).byBlock true)
  | true, .drawn _ :: _, points | true, .row _ _ :: _, points =>
    fun value => (points.2 value).byBlock true

/-- The errors of the challenges up to the next message, together. -/
noncomputable def Errors.block : {wire : List Entry} → Errors wire → ENNReal
  | [], _ | .said _ :: _, _ | .committed _ :: _, _ => 0
  | .drawn _ :: rest, errors | .row _ _ :: rest, errors =>
    errors.1 + Errors.block (wire := rest) errors.2

/-- The errors of the blocks: of each the sum of those of its challenges. -/
noncomputable def Errors.byBlock : (inside : Bool) → {wire : List Entry} → Errors wire →
    Round.Errors inside wire
  | _, [], _ => ()
  | _, .said _ :: rest, errors | _, .committed _ :: rest, errors =>
    Errors.byBlock false (wire := rest) errors
  | false, .drawn _ :: _, errors | false, .row _ _ :: _, errors =>
    (errors.1 + errors.2.block, errors.2.byBlock true)
  | true, .drawn _ :: _, errors | true, .row _ _ :: _, errors => errors.2.byBlock true

variable [∀ type, SampleableType (CoinOf I type)]

/-- What the author proves of the conditions along a wire: where a condition holds after a message
the one before it held, and where the condition before a challenge does not hold, the one after it
holds with at most the challenge's error. -/
def Points.Sound : {wire : List Entry} → Points I At wire → Errors wire → Prop
  | [], _, _ => True
  | .said _ :: _, points, errors =>
    ∀ value, ((points.2 value).here → points.1) ∧ Points.Sound (points.2 value) errors
  | .committed _ :: _, points, errors =>
    ∀ payload, ((points.2 payload).here → points.1) ∧ Points.Sound (points.2 payload) errors
  | .drawn type :: _, points, errors =>
    (∀ coin, ¬ points.1 → Pr{let value ← $ᵗ (CoinOf I ⟨type, coin⟩)}[(points.2 value).here] ≤
      errors.1) ∧ ∀ value, Points.Sound (points.2 value) errors.2
  | .row count types :: _, points, errors =>
    (∃ round, types round ≠ []) ∧ (∀ coins, ¬ points.1 →
      Pr{let values ← drawRow I count types coins}[(points.2 values).here] ≤ errors.1) ∧
        ∀ values, Points.Sound (points.2 values) errors.2

end

public section

variable {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type}
  [∀ type, SampleableType (CoinOf I type)]

omit [∀ type, SampleableType (CoinOf I type)] in
theorem Points.here_byBlock : {wire : List Entry} → (points : Points I At wire) →
    (points.byBlock false).here = points.here
  | [], _ | .said _ :: _, _ | .committed _ :: _, _ | .drawn _ :: _, _ | .row _ _ :: _, _ => rfl

/-- The union bound over what is drawn first and what is drawn after it. -/
theorem after_le_add {α : Type} (first : ProbComp α) {after : α → ProbComp Prop}
    {bad : α → Prop} {before later : ENNReal} (badly : Pr{let value ← first}[bad value] ≤ before)
    (then_ : ∀ value, ¬ bad value → prEvent (after value) ≤ later) :
    prEvent (first >>= after) ≤ before + later := by
  simpa using prEvent_bind_le_add first after bad (fun held => held) badly
    fun value _ fails => by simpa using then_ value fails

/-- **The condition after a block holds with at most the errors of its challenges together**, where
the one at its start does not hold. -/
theorem Points.after_le_block : {wire : List Entry} → (points : Points I At wire) →
    (errors : Errors wire) → points.Sound errors → (coins : Drawable v wire) → ¬ points.here →
    prEvent ((points.byBlock true).after coins) ≤ errors.block
  | [], _, _, _, _, fails | .said _ :: _, _, _, _, _, fails
  | .committed _ :: _, _, _, _, _, fails => (prEvent_pure_mono (second := False) fails).trans (by
      classical
      rw [prEvent_pure_prop, ite_eq_right not_false]
      exact zero_le)
  | .drawn _ :: _, points, errors, sound, coins, fails =>
    after_le_add _ (sound.1 coins.1 fails) fun value next =>
      Points.after_le_block (points.2 value) errors.2 (sound.2 value) coins.2 next
  | .row _ _ :: _, points, errors, sound, coins, fails =>
    after_le_add _ (sound.2.1 coins.1 fails) fun value next =>
      Points.after_le_block (points.2 value) errors.2 (sound.2.2 value) coins.2 next

/-- **What an author proves challenge by challenge is what is asked block by block**, at the sums
of the errors. -/
theorem Points.sound_byBlock : (inside : Bool) → {wire : List Entry} → (points : Points I At wire) →
    (errors : Errors wire) → points.Sound errors →
    (points.byBlock inside).Sound (errors.byBlock inside)
  | true, [], _, _, _ | false, [], _, _, _ => trivial
  | true, .said _ :: _, points, errors, sound | false, .said _ :: _, points, errors, sound
  | true, .committed _ :: _, points, errors, sound
  | false, .committed _ :: _, points, errors, sound => fun value =>
    ⟨fun held => (sound value).1 (Points.here_byBlock _ ▸ held),
      Points.sound_byBlock false (points.2 value) errors (sound value).2⟩
  | false, .drawn _ :: _, points, errors, sound =>
    ⟨fun coins fails => Points.after_le_block points errors sound coins fails,
      fun value => Points.sound_byBlock true (points.2 value) errors.2 (sound.2 value)⟩
  | false, .row _ _ :: _, points, errors, sound =>
    ⟨sound.1, fun coins fails => Points.after_le_block points errors sound coins fails,
      fun value => Points.sound_byBlock true (points.2 value) errors.2 (sound.2.2 value)⟩
  | true, .drawn _ :: _, points, errors, sound => fun value =>
    Points.sound_byBlock true (points.2 value) errors.2 (sound.2 value)
  | true, .row _ _ :: _, points, errors, sound => fun value =>
    Points.sound_byBlock true (points.2 value) errors.2 (sound.2.2 value)

omit [∀ type, SampleableType (CoinOf I type)] in
theorem Points.last_byBlock : (inside : Bool) → {wire : List Entry} →
    (points : Points I At wire) → (values : Values I At wire) →
    (points.byBlock inside).last values = points.last values
  | true, [], _, _ | false, [], _, _ => rfl
  | true, .said _ :: _, points, values | false, .said _ :: _, points, values
  | true, .committed _ :: _, points, values | false, .committed _ :: _, points, values =>
    Points.last_byBlock false (points.2 values.1) values.2
  | true, .drawn _ :: _, points, values | false, .drawn _ :: _, points, values
  | true, .row _ _ :: _, points, values | false, .row _ _ :: _, points, values =>
    Points.last_byBlock true (points.2 values.1) values.2

/-- **The author's part of a round from a condition after each entry and an error for each
challenge.** The error of a block is the sum of those of its challenges. -/
@[expose]
noncomputable def argument {behind : Behind I At} {root : ResolvedDescription} {sizes : List Nat}
    {valid : El I.carrier (claimType root sizes) → Prop}
    {holds : El I.carrier (outputType root sizes) → Prop}
    (points : El I.carrier (claimType root sizes) → Points I At (wire root sizes))
    (errors : Errors (wire root sizes)) (start : ∀ claim, (points claim).here → valid claim)
    (sound : ∀ claim, (points claim).Sound errors)
    (finish : ∀ claim values output, gives behind root sizes claim values = some output →
      holds output → (points claim).last values) :
    Argument behind root sizes valid holds where
  points claim := (points claim).byBlock false
  errors := errors.byBlock false
  start claim held := start claim (Points.here_byBlock _ ▸ held)
  sound claim := Points.sound_byBlock false _ _ (sound claim)
  finish claim values output gave held :=
    Points.last_byBlock false _ values ▸ finish claim values output gave held

end

end Demonstrandum.Source.Round.Each
