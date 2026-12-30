module

public import Demonstrandum.Statement.Published.Goal
public import QuodLibrary.Arithmetic.Primes
public import QuodSchemes.EqualLogarithm.Instance
public import QuodSchemes.EqualLogarithm.Relation
import QuodLibrary.Catalogue.Line
import QuodLibrary.Catalogue.Placed
import QuodSchemes.EqualLogarithm.Argument
import QuodSchemes.Record.Round

/-!
# The equality of two logarithms, as it is published

The text says the scheme as one record (`Line.scheme`), and the two statements are of the instance
that the record makes at the library's catalogue (`deployed`), by the theorems of a record over the
line (`QuodSchemes.OverLine.sound_of_record`, `complete_of_record`) and of one whose protocol is one
round (`Argues.of_placed`, `Honest.of_placed`). They take the author's part of the round
(`QuodSchemes.EqualLogarithm.sound_round`, `complete_round`) at the units that the uses of the text
place (`placed`). What else is written here is about the numbers of the text: that the unit of the
group takes them, that the order is a prime, an element of the group that is not its zero, and the
two digests.

**The order is a prime** (`QuodLibrary.Arithmetic.Primes.below256_prime`), which soundness uses.
**Of the modulus nothing is asked** beyond what the unit takes: no theorem here says that it is a
prime, nor how many elements the group has.
-/

namespace QuodSchemes.EqualLogarithm.Published

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodLibrary.PrimeGroup (Element Takes power power_eq)
open QuodSchemes.OverLine

set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

@[expose] public section

/-- The use of the group, as the text writes it. -/
def groupUse : UnitUse := Line.choices.uses.head (by decide +kernel)

/-- **The modulus of the group**, as the text writes it: a number of 4,096 bits. -/
def modulus : Nat := groupUse.arguments.headD 0

/-- The order of the group. -/
abbrev order : Nat := QuodLibrary.Arithmetic.Primes.below256

end

public section

/-! ## The numbers of the text -/

/-- The unit of the group takes the numbers of the text. -/
theorem takes : Takes modulus order 512 32 := by decide +kernel

instance : NeZero modulus := ⟨Nat.ne_zero_of_lt takes.1⟩

instance : NeZero order := ⟨Nat.ne_zero_of_lt takes.2.2.1⟩

/-- **What the uses of the text place** at the library's catalogue: the transport of the line at
slots of 64 bytes, and the group at its four numbers. -/
private theorem placed : Line.scheme.choices.all.mapM
      (QuodLibrary.catalogue.place (Line.scheme.capacity [])) =
    some (units takes.2.1 takes.2.2.2 64 (Line.scheme.capacity []) key% "line") :=
  List.mapM_eq_some_iff_forall₂.mpr (.cons (QuodLibrary.place_line rfl rfl (by decide))
    (.cons (QuodLibrary.place_group rfl rfl takes) .nil))

/-- The record makes the instance and the prover. -/
theorem made : Line.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers =
    some (deployed.1, deployed.2) := by
  rw [Prod.mk.eta]
  exact (Option.some_get _).symm

/-- The deployment is over the line alone, and the first goal is one of soundness. -/
private theorem ready : (overLine QuodLibrary.catalogue Line.scheme.choices &&
    plainGoal Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.soundness) = true := by decide +kernel

/-- The program that speaks is one of the line's prover, and the second goal is one of
completeness. -/
private theorem proves :
    (overLine QuodLibrary.catalogue Line.scheme.choices && lineProves Line.scheme &&
    plainGoal Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.completeness) = true := by decide +kernel

/-! ## The premises about the numbers -/

/-- **An element of the group that is not its zero**: the power of two by the modulus less one over
the order. That its power by the order is one is computed. -/
@[expose] def other : Element modulus order where
  residue := power modulus 2 ((modulus - 1) / order)
  below := by decide +kernel
  member := by
    rw [← power_eq]
    decide +kernel

theorem other_ne : other ≠ 0 := by decide +kernel

/-- The claim of the zero twice, of this element and of the zero has no witness. -/
theorem unrelated : ∃ stated : Element modulus order × Element modulus order ×
    Element modulus order × Element modulus order × Unit,
    ∀ x : ZMod order, ¬ Multiple (ZMod order) (Element modulus order) stated x :=
  ⟨(0, 0, other, 0, ()), fun x related => other_ne (related.1.trans (smul_zero x))⟩

/-- The claim of the zero four times has the witness zero. -/
theorem related : ∃ (stated : Element modulus order × Element modulus order ×
    Element modulus order × Element modulus order × Unit) (x : ZMod order),
    Multiple (ZMod order) (Element modulus order) stated x :=
  ⟨(0, 0, 0, 0, ()), 0, (smul_zero 0).symm, (smul_zero 0).symm⟩

/-- **The bound of soundness**, as the text writes it: one more than the queries of the hash, times
the ratio of a slot of 64 bytes, over the order. -/
@[expose] noncomputable def bound (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + 1) *
    ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * (1 / (2 ^ 256 - 189 : Nat)))

/-- The ratio of a slot of 64 bytes, as the text writes it. -/
private theorem slot :
    slotRatio 64 = ((2 ^ 256 + 1 : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) := by
  rw [slotRatio, show (16 : Nat) ^ 64 = 2 ^ 256 by norm_num]

/-- **The error of soundness of the text** at a budget is the bound. -/
theorem error_sound (budget : Budget) :
    errorAt [] budget []
        Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)].error =
      some (bound budget) := by
  rw [show Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)].error =
    .mul (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 1)))
      (.mul (.ratio (.add (.pow (.literal 2) (.literal 256)) (.literal 1))
          (.pow (.literal 2) (.literal 256)))
        (.ratio (.literal 1) (.literal order))) by decide +kernel]
  simp [errorAt, ratioTerms, NatExpr.eval?, QuodLibrary.Arithmetic.Primes.below256, bound]

/-- The error of completeness of the text is zero at every budget. -/
theorem error_complete (budget : Budget) :
    errorAt [] budget []
        Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)].error =
      some 0 := by
  rw [show Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)].error =
    .ratio (.literal 0) (.literal 1) by decide +kernel]
  simp [errorAt, ratioTerms, NatExpr.eval?]

/-- The bound of the text is at least what the line gives of one block of one coin. -/
private theorem enough (budget : Budget) :
    ((budget (queriesOf Line.scheme.choices) + blocks Line.scheme [] : Nat) : ENNReal) *
        (slotRatio (slotOf Line.scheme.choices) ^ Line.scheme.capacity [] *
          (1 / (order : ENNReal))) ≤ bound budget := by
  have numbers : blocks Line.scheme [] = 1 ∧ slotOf Line.scheme.choices = 64 ∧
      queriesOf Line.scheme.choices = key% "line.queries" ∧ Line.scheme.capacity [] = 1 := by
    decide +kernel
  rw [numbers.1, numbers.2.1, numbers.2.2.1, numbers.2.2.2, pow_one, slot, Nat.cast_add,
    Nat.cast_one]
  exact le_refl _

/-- The bound of the text for a player that hashes nothing is below one. -/
theorem guess : bound (fun _ => 0) < 1 := by
  rw [bound, ← slot]
  exact guess_below (width := 64) (size := order) (by decide) (by decide +kernel)

/-! ## What is published -/

/-- The digest of the instance. -/
theorem digest : deployed.1.digest =
    0x3f2c3560ce68149eb871ed462806dc2c8602937d8722b6d3269e3401dd53b983 := by decide +kernel

/-- The digest of the prover. -/
theorem prover_number : deployed.2.digestNumber =
    0x88fcb5fb097e9819fb8315e61d039a4c2d2a234897f1c535a1cdef954b3eb273 := by decide +kernel

/-- **Soundness of the equality of two logarithms over the line, as it is published**, in the group
of the residues modulo the number of the text whose power by `2 ^ 256 - 189` is one: a player that
hashes `q` lines makes the verifier accept a claim with no witness with a chance of at most
`(q + 1) * (1 + 1 / 2 ^ 256) / (2 ^ 256 - 189)`. -/
theorem sound : Sound QuodLibrary.catalogue
    0x3f2c3560ce68149eb871ed462806dc2c8602937d8722b6d3269e3401dd53b983
    (QuodLibrary.PrimeGroup.carrier modulus (2 ^ 256 - 189)) claimType scalarType
    (Multiple (ZMod (2 ^ 256 - 189)) (Element modulus (2 ^ 256 - 189)))
    fun budget => (budget key% "line.queries" + 1) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * (1 / (2 ^ 256 - 189 : Nat))) :=
  ⟨deployed.1, digest,
    sound_of_record (text := Line.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩ ready
      made rfl (Argues.of_placed made rfl exchange_isPlain placed sound_round) error_sound
      enough unrelated guess⟩

/-- **Completeness of the equality of two logarithms over the line, as it is published**: the
verifier always accepts what the prover gives of a claim and its witness. -/
theorem complete : Complete QuodLibrary.catalogue
    0x3f2c3560ce68149eb871ed462806dc2c8602937d8722b6d3269e3401dd53b983
    0x88fcb5fb097e9819fb8315e61d039a4c2d2a234897f1c535a1cdef954b3eb273
    (QuodLibrary.PrimeGroup.carrier modulus (2 ^ 256 - 189)) claimType scalarType
    (Multiple (ZMod (2 ^ 256 - 189)) (Element modulus (2 ^ 256 - 189))) fun _ => 0 :=
  ⟨deployed.1, deployed.2, digest, prover_number,
    complete_of_record (text := Line.scheme) QuodLibrary.catalogue_line rfl ⟨1, Nat.one_lt_two⟩
      proves made rfl
      (Honest.of_placed made rfl exchange_isPlain placed exchange_isSpoken complete_round)
      error_complete related zero_lt_one⟩

/-- `sound` is the goal of soundness that the text states. -/
theorem sound_goal : GoalPublished QuodLibrary.catalogue deployed.1 deployed.2 Line.relation
    Line.goals[0] :=
  published_sound (text := Line.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩ ready made
    rfl (Argues.of_placed made rfl exchange_isPlain placed sound_round) error_sound enough
    unrelated guess deployed.2

/-- `complete` is the goal of completeness that the text states. -/
theorem complete_goal : GoalPublished QuodLibrary.catalogue deployed.1 deployed.2 Line.relation
    Line.goals[1] :=
  published_complete (text := Line.scheme) QuodLibrary.catalogue_line rfl ⟨1, Nat.one_lt_two⟩
    proves made rfl
    (Honest.of_placed made rfl exchange_isPlain placed exchange_isSpoken complete_round)
    error_complete related zero_lt_one

end

end QuodSchemes.EqualLogarithm.Published
