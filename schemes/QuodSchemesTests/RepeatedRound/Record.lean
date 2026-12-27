module

public import QuodSchemes.RepeatedRound.Published
public import QuodSchemes.RepeatedRound.Soundness
public import QuodSchemes.RepeatedRound.Completeness
public import QuodSchemes.Record.OverLine
public import QuodLibrary.Catalogue.Line
public import QuodLibrary.Provers
import QuodSchemes.EqualRatioLine.Datum
import QuodSchemes.OpenedEntry.Datum

/-!
# The repeated round, published from the record of its text

The two statements at two rounds and challenges of a whole byte, and soundness at eighty rounds,
from the record that the text gives (`Rounds.scheme`), the library's catalogue and the argument of
the author. The argument is one for every count of rounds and every top value at which a block has
one coin: the relation computes, the record of soundness round by round, and the honest run passes.
The instance and its prover are the ones that the record makes at the catalogue.

The check of the record refuses a top value that a slot of one byte does not reduce to, and static
naturals of another number than the text takes.
-/

namespace QuodSchemesTests.RepeatedRound.Record

open Demonstrandum Quod.Datum QuodSchemes.RepeatedRound
open QuodSchemes.OverLine (lineReady lineProves plainGoal Argues Honest sound_of_record
  complete_of_record published_sound published_complete blocks slotOf queriesOf
  resolved_of_lineProves overLine stageShape numbersFit)

set_option maxRecDepth 100000

public section

/-! ## The argument of the author -/

/-- The programs of the record's last protocol are the scheme's. -/
theorem programs : Rounds.scheme.hearer = QuodSchemes.RepeatedRound.hearer ∧
    Rounds.scheme.decision = QuodSchemes.RepeatedRound.decision ∧
    Rounds.scheme.speaker = QuodSchemes.RepeatedRound.speaker := by decide +kernel

section

variable {count top : Nat} {v : Vocabulary} {a : Assembly v}
  (one : Rounds.scheme.capacity [count, top] = 1)
  (means : QuodLibrary.catalogue.assembly Rounds.scheme.choices
    (Rounds.scheme.capacity [count, top]) = some ⟨v, a⟩)
  [samplers : ∀ type, SampleableType (CoinOf a.model.interpretation type)]
include one means

/-- **The argument for soundness**, at whatever assembly the catalogue means, at every count of
rounds and top value at which a block has one coin. -/
noncomputable def argued : Argues Rounds.scheme [count, top] a.model (types := plainCarriers)
    (claim := .bool) (witness := .bounded (Protocol.challengeSize top))
    (fun claim _ => claim = true) (1 / (Protocol.challengeSize top : ENNReal)) := by
  rw [one] at means
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans
    (deployment_choices.1 ▸ deployment_choices.2 ▸ meant)))
  obtain rfl := eq_of_heq same
  exact
    { computes := computes count top
      valid := QuodSchemes.RepeatedRound.valid
      related := related count top
      error := _
      below := fun _ path => Loop.repeatedEvidence_error_le Protocol.noAnswers count top _ path
      record := by
        rw [programs.1, programs.2.1]
        exact Soundness.sound count top }

/-- **The argument for completeness**, in the same way. The program that speaks asks no sample. -/
theorem honest
    (proving : lineProves QuodLibrary.catalogue QuodLibrary.provers Rounds.scheme [count, top] =
      true) :
    Honest Rounds.scheme [count, top] a.model (types := plainCarriers) (claim := .bool)
      (witness := .bounded (Protocol.challengeSize top)) (fun claim _ => claim = true) := by
  have quiet : Core.sample.key ∉ Rounds.scheme.speaker.signature.interface.keys := by
    decide +kernel
  have unsampled := resolved_of_lineProves proving means quiet
  rw [one] at means
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans
    (deployment_choices.1 ▸ deployment_choices.2 ▸ meant)))
  obtain rfl := eq_of_heq same
  refine ⟨computes count top, ?_⟩
  intro stated known related tape
  rw [unsampled, programs.1, programs.2.1, programs.2.2]
  exact (Completeness.speaker_passes _ count top stated known related).mono
    (fun _ _ _ _ both => both.2) le_rfl

end

/-! ## At two rounds and challenges of a whole byte -/

/-- **The record makes the published instance and its prover**, at the library's catalogue. -/
theorem made : Rounds.scheme.made [2, 255] QuodLibrary.catalogue QuodLibrary.provers =
    some (deployed 2 255, proverCode) := by decide +kernel

/-- The record passes the check for soundness. -/
theorem ready : (lineReady QuodLibrary.catalogue QuodLibrary.provers Rounds.scheme [2, 255] &&
    plainGoal Rounds.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Rounds.scheme.goals.length)]
      Property.soundness) = true := by decide +kernel

/-- The record passes the checks for completeness. -/
theorem proves : (lineReady QuodLibrary.catalogue QuodLibrary.provers Rounds.scheme [2, 255] &&
    lineProves QuodLibrary.catalogue QuodLibrary.provers Rounds.scheme [2, 255] &&
    plainGoal Rounds.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Rounds.scheme.goals.length)]
      Property.completeness) = true := by decide +kernel

/-- **Soundness as it is published**, from the record. -/
theorem sound_bytes : type_of% QuodSchemes.RepeatedRound.Published.sound_bytes :=
  ⟨deployed 2 255, Published.digest_bytes,
    sound_of_record (text := Rounds.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩ ready
      made rfl (argued (count := 2) (top := 255) (by decide +kernel))
      (Published.errorAt_sound 2 255)
      (fun budget => by
        have two : blocks Rounds.scheme [2, 255] = 2 := by decide +kernel
        have slot : slotOf Rounds.scheme.choices = 1 := by decide +kernel
        have queries : queriesOf Rounds.scheme.choices = key% "line.queries" := by decide +kernel
        rw [two, slot, queries, show Rounds.scheme.capacity [2, 255] = 1 by decide +kernel,
          slotRatio_one, pow_one, Nat.cast_add]
        exact le_refl _)
      ⟨false, fun _ => Bool.false_ne_true⟩ (Published.rounds_below (by decide))⟩

/-- **Completeness as it is published**, from the record. -/
theorem complete_bytes : type_of% QuodSchemes.RepeatedRound.Published.complete_bytes :=
  ⟨deployed 2 255, proverCode, Published.digest_bytes, Published.prover_number,
    complete_of_record (text := Rounds.scheme) QuodLibrary.catalogue_line rfl ⟨1, Nat.one_lt_two⟩
      proves made rfl
      (fun means => honest (count := 2) (top := 255) (by decide +kernel) means
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp proves).1).2)
      (Completeness.errorAt_complete 2 255)
      ⟨true, (⟨0, Protocol.challengeSize_pos 255⟩ : Fin (Protocol.challengeSize 255)), rfl⟩
      zero_lt_one⟩

/-! ## What the check refuses -/

-- A slot of one byte does not reduce to 251 values: no instance is made at that top value.
example : Rounds.scheme.made [2, 250] QuodLibrary.catalogue QuodLibrary.provers = none := by
  decide +kernel
example : lineReady QuodLibrary.catalogue QuodLibrary.provers Rounds.scheme [2, 250] = false := by
  decide +kernel

-- The text takes two static naturals.
example : lineReady QuodLibrary.catalogue QuodLibrary.provers Rounds.scheme [2] = false := by
  decide +kernel
example : lineReady QuodLibrary.catalogue QuodLibrary.provers Rounds.scheme [2, 255, 0] =
    false := by decide +kernel

-- The blocks of coins are the rounds: the record at eighty rounds draws eighty.
example : blocks Rounds.scheme [80, 255] = 80 := by decide +kernel

/-! ### Each part of the check, by itself

The check is a conjunction. Three of its parts are shown to refuse: the deployment, the form of the
protocol and the relation, and the numbers. The three on the verifier that the record makes (it
asks nothing of an interaction, asks for a message only by an issued name, and runs the code of the
model) have no record here that fails one of them: no text of this tree gives one. Each of the
three predicates refuses a program in a test of its own: a program of a role does not run alone
and one that asks an operation with no answer is not run by the model
(`QuodSchemesTests.RepeatedRound.Published`), and one that reads by a name that was not issued does
not read rightly (`DemonstrandumTests.Bridge.World.UnderProvider`). Each part of the form, of the
numbers and of the program that speaks stands in a list in `QuodSchemesTests.Record.Checks`, with a
record that fails it. -/

-- The deployment: over the line alone here, and not where the text commits to a vector.
example : overLine QuodLibrary.catalogue Rounds.scheme.choices = true := by decide +kernel
example : overLine QuodLibrary.catalogue QuodSchemes.OpenedEntry.Entry.scheme.choices = false := by
  decide +kernel
example : lineReady QuodLibrary.catalogue QuodLibrary.provers
    QuodSchemes.OpenedEntry.Entry.scheme [] = false := by
  decide +kernel

-- The form of the protocol and of the relation: one protocol, the relation over the claim of that
-- protocol, and as many static naturals as the protocol takes.
example : stageShape Rounds.scheme [2, 255] = true := by decide +kernel
example : stageShape Rounds.scheme [2] = false := by decide +kernel
example : stageShape { Rounds.scheme with stages := Rounds.stages ++ Rounds.stages } [2, 255] =
    false := by decide +kernel
example : stageShape { Rounds.scheme with relation := QuodSchemes.EqualRatioLine.Line.relation }
    [2, 255] = false := by decide +kernel

-- The numbers: a slot of one byte has room for a coin below 256 and not for one below 251, a
-- block of one coin does not fit a capacity of none, and at one static natural the blocks are not
-- counted.
example : numbersFit (fun _ => none) Rounds.scheme [2, 255] 1 1 = true := by decide +kernel
example : numbersFit (fun _ => none) Rounds.scheme [2, 250] 1 1 = false := by decide +kernel
example : numbersFit (fun _ => none) Rounds.scheme [2, 255] 1 0 = false := by decide +kernel
example : numbersFit (fun _ => none) Rounds.scheme [2] 1 1 = false := by decide +kernel

-- The prover: the program that speaks takes a witness of the relation's type. With the relation
-- of another text the check for completeness refuses.
example : lineProves QuodLibrary.catalogue QuodLibrary.provers
    { Rounds.scheme with relation := QuodSchemes.EqualRatioLine.Line.relation } [2, 255] =
      false := by decide +kernel

end

end QuodSchemesTests.RepeatedRound.Record
