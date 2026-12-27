module

public import QuodSchemes.EqualRatioLine.Published
public import QuodSchemes.EqualRatioLine.Soundness
public import QuodSchemes.EqualRatioLine.Completeness
public import QuodSchemes.Record.OverLine
public import QuodLibrary.Catalogue.Line
public import QuodLibrary.Provers

/-!
# Equal ratio over the line, published from the record of its text

The two statements over the integers modulo `2 ^ 255 - 19`, and the two goals of the text, from the
record that the text gives (`Line.scheme`), the library's catalogue and the argument of the author:
the relation computes, the record of soundness round by round, and the honest run passes. The
instance and its prover are the ones that the record makes at the catalogue, and no deployment, no
table and no assembly is written for them.

The check of the record refuses the text at static naturals that it does not take, a text whose
goal of soundness names an algorithm, and a text whose goal of completeness is checked as one of
soundness.
-/

namespace QuodSchemesTests.EqualRatioLine.Record

open Demonstrandum Quod.Datum QuodSchemes.EqualRatioLine
open QuodSchemes.OverLine (lineReady lineProves plainGoal Argues Honest sound_of_record
  complete_of_record published_sound published_complete blocks slotOf queriesOf)
open QuodSchemes.EqualRatioLine.Published
open QuodLibrary.Arithmetic (Primes.p25519 carrier)

set_option maxRecDepth 100000

public section

/-! ## The record -/

/-- **The record makes the published instance and its prover**, at the library's catalogue. -/
theorem made : Line.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers =
    some (deployed 64 Primes.p25519 32, proverCode 64) := by decide +kernel

/-- The record passes the check for soundness. -/
theorem ready : (lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    plainGoal Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.soundness) = true := by decide +kernel

/-- The record passes the checks for completeness. -/
theorem proves : (lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    lineProves QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    plainGoal Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.completeness) = true := by decide +kernel

/-- The programs of the record's last protocol are the scheme's. -/
theorem programs : Line.scheme.hearer = QuodSchemes.EqualRatioLine.hearer ∧
    Line.scheme.decision = QuodSchemes.EqualRatioLine.decision ∧
    Line.scheme.speaker = QuodSchemes.EqualRatioLine.speaker := by decide +kernel

/-! ## The argument of the author -/

section

variable {v : Vocabulary} {a : Assembly v}
  (means : QuodLibrary.catalogue.assembly Line.scheme.choices (Line.scheme.capacity []) =
    some ⟨v, a⟩)
  [samplers : ∀ type, SampleableType (CoinOf a.model.interpretation type)]
include means

omit samplers in
/-- The protocol of the record is in the class of the theorems of a round, at whatever vocabulary
the catalogue means: nothing is proved of it by hand. -/
theorem supported {stage : ResolvedDescription} (member : stage ∈ Line.scheme.stages) :
    Source.Supported v stage :=
  Scheme.supported_of_made made means member

/-- **The argument for soundness**, at whatever assembly the catalogue means. -/
noncomputable def argued : Argues Line.scheme [] a.model (types := carrier (ZMod (2 ^ 255 - 19)))
    (claim := claim) (witness := element) (Ratio (ZMod (2 ^ 255 - 19)))
    (1 / ((2 ^ 255 - 19 : Nat) : ENNReal)) := by
  let := uniform Primes.p25519
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj
    (means.symm.trans (meant takes_p25519 decided_wide (by decide))))
  obtain rfl := eq_of_heq same
  have at_model : ∀ m : Model (vocabulary 64), m = model 64 decided_wide.checked
      (ZMod Primes.p25519) (presented Primes.p25519 32 takes_p25519) →
      ∀ [∀ type, SampleableType (CoinOf m.interpretation type)],
        Argues Line.scheme [] m (types := carrier (ZMod (2 ^ 255 - 19))) (claim := claim)
          (witness := element) (Ratio (ZMod (2 ^ 255 - 19)))
          (1 / ((2 ^ 255 - 19 : Nat) : ENNReal)) := by
    rintro _ rfl drawn
    exact
      { computes := computes takes_p25519 decided_wide
        valid := _
        related := fun _ => Iff.rfl
        error := fun _ _ => 1 / ((2 ^ 255 - 19 : Nat) : ENNReal)
        below := fun _ _ => le_rfl
        record := by
          rw [programs.1, programs.2.1]
          let : ∀ type, SampleableType (CoinOf (interpretation 64 decided_wide.checked
              (ZMod Primes.p25519) (presented Primes.p25519 32 takes_p25519)) type) := drawn
          exact QuodSchemes.EqualRatioLine.record decided_wide.checked _
            (presented _ 32 takes_p25519) }
  exact at_model _ (model_eq takes_p25519 decided_wide)

/-- **The argument for completeness**, at whatever assembly the catalogue means. -/
theorem honest : Honest Line.scheme [] a.model (types := carrier (ZMod (2 ^ 255 - 19)))
    (claim := claim) (witness := element) (Ratio (ZMod (2 ^ 255 - 19))) := by
  let := uniform Primes.p25519
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj
    (means.symm.trans (meant takes_p25519 decided_wide (by decide))))
  obtain rfl := eq_of_heq same
  suffices at_model : ∀ m : Model (vocabulary 64), m = model 64 decided_wide.checked
      (ZMod Primes.p25519) (presented Primes.p25519 32 takes_p25519) →
      ∀ [∀ type, SampleableType (CoinOf m.interpretation type)],
        Honest Line.scheme [] m (types := carrier (ZMod (2 ^ 255 - 19))) (claim := claim)
          (witness := element) (Ratio (ZMod (2 ^ 255 - 19))) from
    at_model _ (model_eq takes_p25519 decided_wide)
  rintro _ rfl drawn
  refine ⟨computes takes_p25519 decided_wide, ?_⟩
  intro stated known related tape
  let : ∀ type, SampleableType (CoinOf (interpretation 64 decided_wide.checked
      (ZMod Primes.p25519) (presented Primes.p25519 32 takes_p25519)) type) := drawn
  rw [programs.1, programs.2.1, programs.2.2]
  have known : ∃ x : ZMod Primes.p25519, x = known := ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := known
  obtain ⟨g, h, rfl⟩ := (relates_claimAt decided_wide.checked _
    (presented _ 32 takes_p25519) stated x).mp related
  exact speaker_passes decided_wide.checked _ (presented _ 32 takes_p25519) _ g h x tape

end

/-! ## What is published -/

/-- **Soundness as it is published**, from the record. -/
theorem sound_p25519 : Sound QuodLibrary.catalogue
    0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
    (carrier (ZMod (2 ^ 255 - 19))) claim element (Ratio (ZMod (2 ^ 255 - 19)))
    fun budget => (budget key% "line.queries" + 1) *
      ((16 ^ 64 + 1 : Nat) / (16 ^ 64 : Nat) * (1 / (2 ^ 255 - 19 : Nat))) :=
  ⟨deployed 64 Primes.p25519 32, digest_p25519,
    sound_of_record (text := Line.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩ ready
      made rfl
      argued (errorAt_sound 64 (size := Primes.p25519) (by decide))
      (fun budget => by
        have one : blocks Line.scheme [] = 1 := by decide +kernel
        have slot : slotOf Line.scheme.choices = 64 := by decide +kernel
        have queries : queriesOf Line.scheme.choices = key% "line.queries" := by decide +kernel
        rw [one, slot, queries, show Line.scheme.capacity [] = 1 from rfl, pow_one,
          Nat.cast_add, Nat.cast_one]
        exact le_refl _)
      ⟨claimAt 1 1 0 1, fun (x : ZMod Primes.p25519) (related : 0 = x * 1 ∧ 1 = x * 1) =>
        zero_ne_one (related.1.trans related.2.symm)⟩
      (guess_below (by decide +kernel) (by decide))⟩

/-- **Completeness as it is published**, from the record. -/
theorem complete_p25519 : Complete QuodLibrary.catalogue
    0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
    0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a
    (carrier (ZMod (2 ^ 255 - 19))) claim element (Ratio (ZMod (2 ^ 255 - 19))) fun _ => 0 :=
  ⟨deployed 64 Primes.p25519 32, proverCode 64, digest_p25519, prover_number,
    complete_of_record (text := Line.scheme) QuodLibrary.catalogue_line rfl ⟨1, Nat.one_lt_two⟩
      proves made
      rfl honest errorAt_complete
      ⟨claimAt 1 1 1 1, (1 : ZMod Primes.p25519), (mul_one 1).symm, (mul_one 1).symm⟩
      zero_lt_one⟩

-- They are the statements that are published, as terms.
example : type_of% QuodSchemes.EqualRatioLine.Published.sound_p25519 := sound_p25519
example : type_of% QuodSchemes.EqualRatioLine.Published.complete_p25519 := complete_p25519

/-- **The goal of soundness of the text is published**, from the record, whatever the prover is. -/
theorem sound_goal (other : Resolved) : GoalPublished QuodLibrary.catalogue
    (deployed 64 Primes.p25519 32) other Line.relation Line.goals[0] :=
  published_sound (text := Line.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩ ready made
    rfl argued (errorAt_sound 64 (size := Primes.p25519) (by decide))
    (fun budget => by
      have one : blocks Line.scheme [] = 1 := by decide +kernel
      have slot : slotOf Line.scheme.choices = 64 := by decide +kernel
      have queries : queriesOf Line.scheme.choices = key% "line.queries" := by decide +kernel
      rw [one, slot, queries, show Line.scheme.capacity [] = 1 from rfl, pow_one,
        Nat.cast_add, Nat.cast_one]
      exact le_refl _)
    ⟨claimAt 1 1 0 1, fun (x : ZMod Primes.p25519) (related : 0 = x * 1 ∧ 1 = x * 1) =>
      zero_ne_one (related.1.trans related.2.symm)⟩
    (guess_below (by decide +kernel) (by decide)) other

/-- **The goal of completeness of the text is published**, from the record. -/
theorem complete_goal : GoalPublished QuodLibrary.catalogue (deployed 64 Primes.p25519 32)
    (proverCode 64) Line.relation Line.goals[1] :=
  published_complete (text := Line.scheme) QuodLibrary.catalogue_line rfl ⟨1, Nat.one_lt_two⟩ proves
    made rfl honest errorAt_complete
    ⟨claimAt 1 1 1 1, (1 : ZMod Primes.p25519), (mul_one 1).symm, (mul_one 1).symm⟩ zero_lt_one

/-! ## What the check refuses -/

-- The text takes no static natural: at one, no instance is made and the check refuses.
example : Line.scheme.made [7] QuodLibrary.catalogue QuodLibrary.provers = none := by decide +kernel
example : lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [7] = false := by
  decide +kernel

-- A goal is checked as the property that it names: the goal of completeness is no goal of
-- soundness, and the goal of soundness none of completeness.
example : plainGoal Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)]
    Property.soundness = false := by decide +kernel
example : plainGoal Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)]
    Property.completeness = false := by decide +kernel

-- A catalogue without the units that the text uses makes no instance of the record, and neither
-- does the library's with nothing that makes a prover beside it.
example : Line.scheme.made [] [] QuodLibrary.provers = none := by decide +kernel
example : lineReady [] QuodLibrary.provers Line.scheme [] = false := by decide +kernel
example : Line.scheme.made [] QuodLibrary.catalogue [] = none := by decide +kernel
example : lineReady QuodLibrary.catalogue [] Line.scheme [] = false := by decide +kernel

/-- What the line makes of the program that speaks, at another purpose than the one given. -/
def provesElsewhere (width capacity : Nat) : Proves where
  prover whole uses _ := QuodLibrary.Transport.wrappedProver width capacity whole uses [0]
  decodes sizes := coinReduces sizes width

/-- A unit under the line's name that makes the line's prover at another purpose. -/
def otherPurpose : ProvingUnit where
  record := QuodLibrary.Transport.record
  runs use capacity :=
    match use.arguments with
    | [width] =>
      if width = 0 then none else some { proves := some (provesElsewhere width capacity) }
    | _ => none
  lawful use capacity placed runs := by
    split at runs
    · next width given =>
      split at runs
      · cases runs
      · next positive =>
        cases runs
        exact
          { alone := by
              rintro _ ⟨⟩ _ _ _ _ _ _ _ _ makes key asked
              exact (QuodLibrary.Transport.asks_of_proves makes key asked).1
            asks := by
              rintro _ ⟨⟩ _ uses _ _ _ _ _ _ makes key asked
              rcases (QuodLibrary.Transport.asks_of_proves makes key asked).2 with
                rfl | committed | spoken
              · refine .inl ⟨QuodLibrary.Transport.declarations width capacity, ?_,
                  List.mem_cons_self⟩
                simp only [QuodLibrary.Transport.record, given]
                exact ite_eq_right positive
              · exact .inr (.inl (List.mem_flatMap.mp committed))
              · exact .inr (.inr spoken) }
    · cases runs

-- Completeness asks that what makes provers holds the line's unit under its name. With another
-- unit under that name the record makes the same instance and passes both checks, and its prover
-- is another program.
example : (Line.scheme.made [] QuodLibrary.catalogue [otherPurpose]).map (·.1) =
    some (deployed 64 Primes.p25519 32) := by decide +kernel
example : (lineReady QuodLibrary.catalogue [otherPurpose] Line.scheme [] &&
    lineProves QuodLibrary.catalogue [otherPurpose] Line.scheme []) = true := by decide +kernel
example : (Line.scheme.made [] QuodLibrary.catalogue [otherPurpose]).map (·.2) ≠
    some (proverCode 64) := by decide +kernel

end

end QuodSchemesTests.EqualRatioLine.Record
