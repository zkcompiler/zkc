module

public import Demonstrandum.Source.Round.Record

/-!
# The author's part of a round whose last block of challenges decides

The conditions along the wire of a round are the same for every round in which soundness is the
chance of its last block of challenges: the claim is valid, or no challenge is left and some values
end the wire well (`lastPoints`). With them an author states validity, and proves one bound for
every block (`Few`); `argumentOfLast` is the author's part of the round.
-/

namespace Demonstrandum.Source.Law

open Demonstrandum.Source.Round Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type}

/-- A wire with no challenge. -/
def quiet : List Entry → Bool
  | [] => true
  | .said _ :: rest | .committed _ :: rest => quiet rest
  | .drawn _ :: _ | .row _ _ :: _ => false

/-- The condition at a place: the claim is valid, or no challenge is left and some values end the
wire well. -/
def Open (valid : Prop) (wire : List Entry) (final : Values I At wire → Prop) : Prop :=
  valid ∨ (quiet wire = true ∧ ∃ values, final values)

/-- **The conditions of a round whose last block decides.** -/
def lastPoints (valid : Prop) : (inside : Bool) → (wire : List Entry) →
    (Values I At wire → Prop) → Points I At inside wire
  | _, [], final => valid ∨ final ()
  | _, .said type :: rest, final =>
    (Open valid (.said type :: rest) final,
      fun value => lastPoints valid false rest fun values => final (value, values))
  | _, .committed label :: rest, final =>
    (Open valid (.committed label :: rest) final,
      fun payload => lastPoints valid false rest fun values => final (payload, values))
  | false, .drawn _ :: rest, final =>
    (valid, fun value => lastPoints valid true rest fun values => final (value, values))
  | true, .drawn _ :: rest, final =>
    fun value => lastPoints valid true rest fun values => final (value, values)
  | false, .row _ _ :: rest, final =>
    (valid, fun drawn => lastPoints valid true rest fun values => final (drawn, values))
  | true, .row _ _ :: rest, final =>
    fun drawn => lastPoints valid true rest fun values => final (drawn, values)

/-- The same error at every block. -/
def sameErrors (error : ENNReal) : (inside : Bool) → (wire : List Entry) → Errors inside wire
  | _, [] => ()
  | _, .said _ :: rest | _, .committed _ :: rest => sameErrors error false rest
  | false, .drawn _ :: rest | false, .row _ _ :: rest => (error, sameErrors error true rest)
  | true, .drawn _ :: rest | true, .row _ _ :: rest => sameErrors error true rest

theorem sameErrors_within (error : ENNReal) :
    ∀ (inside : Bool) (wire : List Entry), (sameErrors error inside wire).Within error
  | _, [] => trivial
  | _, .said _ :: rest | _, .committed _ :: rest => sameErrors_within error false rest
  | false, .drawn _ :: rest | false, .row _ _ :: rest =>
    ⟨le_rfl, sameErrors_within error true rest⟩
  | true, .drawn _ :: rest | true, .row _ _ :: rest => sameErrors_within error true rest

/-- Where the wire ends, the condition is that the claim is valid or the values end it well. -/
theorem last_lastPoints (valid : Prop) :
    ∀ (inside : Bool) (wire : List Entry) (final : Values I At wire → Prop)
      (values : Values I At wire),
      (lastPoints valid inside wire final).last values ↔ valid ∨ final values
  | _, [], _, () => Iff.rfl
  | _, .said _ :: rest, final, values | _, .committed _ :: rest, final, values =>
    last_lastPoints valid false rest (fun others => final (values.1, others)) values.2
  | false, .drawn _ :: rest, final, values | false, .row _ _ :: rest, final, values =>
    last_lastPoints valid true rest (fun others => final (values.1, others)) values.2
  | true, .drawn _ :: rest, final, values | true, .row _ _ :: rest, final, values =>
    last_lastPoints valid true rest (fun others => final (values.1, others)) values.2

/-- The condition where a wire starts is open. -/
theorem open_of_here (valid : Prop) :
    ∀ (wire : List Entry) (final : Values I At wire → Prop),
      (lastPoints valid false wire final).here → Open valid wire final
  | [], _, held => held.imp_right fun ends => ⟨rfl, (), ends⟩
  | .said _ :: _, _, held | .committed _ :: _, _, held => held
  | .drawn _ :: _, _, held | .row _ _ :: _, _, held => .inl held

/-- Where a challenge is left, the condition where the wire starts is that the claim is valid. -/
theorem valid_of_here {valid : Prop} {wire : List Entry} {final : Values I At wire → Prop}
    (draws : quiet wire = false) (held : (lastPoints valid false wire final).here) : valid :=
  (open_of_here valid wire final held).elim id fun ends =>
    absurd (draws.symm.trans ends.1) Bool.false_ne_true

variable [∀ type, SampleableType (CoinOf I type)]

/-- **What the rest of a block comes to** at uniform challenges: before the next message, that no
challenge is left and some values end the wire well; at the end, that the values do. -/
noncomputable def ends : {wire : List Entry} → Drawable v wire →
    (Values I At wire → Prop) → ProbComp Prop
  | [], _, final => pure (final ())
  | .said type :: rest, _, final =>
    pure (quiet (.said type :: rest) = true ∧ ∃ values, final values)
  | .committed label :: rest, _, final =>
    pure (quiet (.committed label :: rest) = true ∧ ∃ values, final values)
  | .drawn type :: _, coins, final => ($ᵗ (CoinOf I ⟨type, coins.1⟩)) >>= fun value =>
    ends coins.2 fun values => final (value, values)
  | .row count types :: _, coins, final => drawRow I count types coins.1 >>= fun drawn =>
    ends coins.2 fun values => final (drawn, values)

/-- A wire with no challenge comes to this: some values end it well. -/
theorem ends_of_quiet : ∀ {wire : List Entry} (coins : Drawable v wire)
    (final : Values I At wire → Prop), quiet wire = true →
      ends coins final = pure (∃ values, final values)
  | [], _, _, _ => congrArg pure (propext ⟨fun held => ⟨(), held⟩, fun ⟨(), held⟩ => held⟩)
  | .said _ :: _, _, _, silent | .committed _ :: _, _, _, silent =>
    congrArg pure (propext ⟨fun held => held.2, fun held => ⟨silent, held⟩⟩)
  | .drawn _ :: _, _, _, silent | .row _ _ :: _, _, _, silent => nomatch silent

/-- The condition after a block is that the claim is valid or what the block comes to. -/
theorem after_lastPoints (valid : Prop) :
    ∀ (wire : List Entry) (coins : Drawable v wire) (final : Values I At wire → Prop),
      Points.after coins (lastPoints valid true wire final) =
        (fun held => valid ∨ held) <$> ends coins final
  | [], _, _ => (map_pure _ _).symm
  | .said _ :: _, _, _ | .committed _ :: _, _, _ => (map_pure _ _).symm
  | .drawn type :: rest, coins, final => by
    simp only [Points.after, ends, lastPoints, map_bind]
    exact congrArg _ (funext fun value => after_lastPoints valid rest coins.2 _)
  | .row count types :: rest, coins, final => by
    simp only [Points.after, ends, lastPoints, map_bind]
    exact congrArg _ (funext fun drawn => after_lastPoints valid rest coins.2 _)

/-- **What an author proves of a round whose last block decides**: at every block, whatever is
said before it, where the claim is not valid the chance of what the block comes to is at most the
error. Of a row that starts a block it asks too that the row has a challenge at some round. -/
def Few (valid : Prop) (error : ENNReal) : (inside : Bool) → (wire : List Entry) →
    (Values I At wire → Prop) → Prop
  | _, [], _ => True
  | _, .said _ :: rest, final =>
    ∀ value, Few valid error false rest fun values => final (value, values)
  | _, .committed _ :: rest, final =>
    ∀ payload, Few valid error false rest fun values => final (payload, values)
  | false, .drawn type :: rest, final =>
    (∀ coins : Drawable v (.drawn type :: rest), ¬ valid →
      Pr{let held ← ends coins final}[held] ≤ error) ∧
      ∀ value, Few valid error true rest fun values => final (value, values)
  | true, .drawn _ :: rest, final =>
    ∀ value, Few valid error true rest fun values => final (value, values)
  | false, .row count types :: rest, final =>
    (∃ round, types round ≠ []) ∧
      (∀ coins : Drawable v (.row count types :: rest), ¬ valid →
        Pr{let held ← ends coins final}[held] ≤ error) ∧
      ∀ drawn, Few valid error true rest fun values => final (drawn, values)
  | true, .row _ _ :: rest, final =>
    ∀ drawn, Few valid error true rest fun values => final (drawn, values)

/-- The chance of the condition after a block, where the claim is not valid. -/
theorem after_le {valid : Prop} {error : ENNReal} {wire : List Entry} (coins : Drawable v wire)
    {final : Values I At wire → Prop} (invalid : ¬ valid)
    (few : Pr{let held ← ends coins final}[held] ≤ error) :
    Pr{let held ← Points.after coins (lastPoints valid true wire final)}[held] ≤ error := by
  rw [after_lastPoints]
  exact ((prEvent_mono _ _ _ fun _ held => held.resolve_left invalid).trans_eq
    (congrArg prEvent (id_map _))).trans few

/-- **The conditions are sound**, where the bounds hold. -/
theorem sound_lastPoints {valid : Prop} {error : ENNReal} :
    ∀ (inside : Bool) (wire : List Entry) (final : Values I At wire → Prop),
      Few valid error inside wire final →
        (lastPoints valid inside wire final).Sound (sameErrors error inside wire)
  | _, [], _, _ => trivial
  | _, .said _ :: rest, _, few => fun value =>
    ⟨fun held => (open_of_here valid rest _ held).imp_right fun ends =>
        ⟨ends.1, (value, ends.2.choose), ends.2.choose_spec⟩,
      sound_lastPoints false rest _ (few value)⟩
  | _, .committed _ :: rest, _, few => fun payload =>
    ⟨fun held => (open_of_here valid rest _ held).imp_right fun ends =>
        ⟨ends.1, (payload, ends.2.choose), ends.2.choose_spec⟩,
      sound_lastPoints false rest _ (few payload)⟩
  | false, .drawn _ :: rest, _, few =>
    ⟨fun coins invalid => after_le coins invalid (few.1 coins invalid),
      fun value => sound_lastPoints true rest _ (few.2 value)⟩
  | true, .drawn _ :: rest, _, few => fun value =>
    sound_lastPoints true rest _ (few value)
  | false, .row _ _ :: rest, _, few =>
    ⟨few.1, fun coins invalid => after_le coins invalid (few.2.1 coins invalid),
      fun drawn => sound_lastPoints true rest _ (few.2.2 drawn)⟩
  | true, .row _ _ :: rest, _, few => fun drawn =>
    sound_lastPoints true rest _ (few drawn)

/-- **The author's part of a round whose last block decides**, for a wire with a challenge. The
author says when a claim is valid and when an output claim holds, and proves `Few` for the event
that the round gives an output claim that holds. -/
noncomputable def argumentOfLast (behind : Behind I At) (root : ResolvedDescription)
    (sizes : List Nat) (valid : El I.carrier (claimType root sizes) → Prop)
    (holds : El I.carrier (outputType root sizes) → Prop) (error : ENNReal)
    (draws : quiet (wire root sizes) = false)
    (few : ∀ claim, Few (valid claim) error false (wire root sizes) fun values =>
      ∃ output, gives behind root sizes claim values = some output ∧ holds output) :
    Argument behind root sizes valid holds where
  points claim := lastPoints (valid claim) false (wire root sizes) fun values =>
    ∃ output, gives behind root sizes claim values = some output ∧ holds output
  errors := sameErrors error false (wire root sizes)
  start _ held := valid_of_here draws held
  sound claim := sound_lastPoints false (wire root sizes) _ (few claim)
  finish claim values output gave held :=
    (last_lastPoints (valid claim) false (wire root sizes) _ values).mpr (.inr ⟨output, gave, held⟩)

/-- Its error at every block is at most the one given. -/
theorem argumentOfLast_within (behind : Behind I At) (root : ResolvedDescription)
    (sizes : List Nat) (valid : El I.carrier (claimType root sizes) → Prop)
    (holds : El I.carrier (outputType root sizes) → Prop) (error : ENNReal)
    (draws : quiet (wire root sizes) = false)
    (few : ∀ claim, Few (valid claim) error false (wire root sizes) fun values =>
      ∃ output, gives behind root sizes claim values = some output ∧ holds output) :
    (argumentOfLast behind root sizes valid holds error draws few).errors.Within error :=
  sameErrors_within error false (wire root sizes)

end

end Demonstrandum.Source.Law
