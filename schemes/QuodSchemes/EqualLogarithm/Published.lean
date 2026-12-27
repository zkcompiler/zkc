module

public import QuodLibrary.Arithmetic.Primes
public import QuodLibrary.Catalogue.Line
public import QuodLibrary.Provers
public import QuodSchemes.EqualLogarithm.Argument
public import QuodSchemes.Record.Round

/-!
# The equality of two logarithms, as it is published

The text says the scheme as one record (`Line.scheme`), and the two statements are of the instance
that the record makes at the library's catalogue, by the theorems of a record over the line
(`QuodSchemes.OverLine.sound_of_record`, `complete_of_record`). What is written here beside the
author's part (`QuodSchemes.EqualLogarithm.argument`, `completes`) is about the numbers of the
text: that the unit of the group takes them, that the order is a prime, an element of the group
that is not its zero, and the two digests.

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

/-- The use of the transport, as the text writes it. -/
def lineUse : UnitUse := Line.scheme.choices.carrier.transport?.get (by decide +kernel)

/-- The use of the group, as the text writes it. -/
def groupUse : UnitUse := Line.scheme.choices.uses.head (by decide +kernel)

/-- **The modulus of the group**, as the text writes it: a number of 4,096 bits. -/
def modulus : Nat := groupUse.arguments.headD 0

/-- The order of the group. -/
abbrev order : Nat := QuodLibrary.Arithmetic.Primes.below256

/-- **The instance and the prover that the record makes**, at the library's catalogue. -/
def deployed : Instance × Resolved :=
  (Line.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers).get (by decide +kernel)

end

public section

/-! ## The numbers of the text -/

/-- The unit of the group takes the numbers of the text. -/
theorem takes : Takes modulus order 512 32 := by decide +kernel

instance : NeZero modulus := ⟨Nat.ne_zero_of_lt takes.1⟩

instance : NeZero order := ⟨Nat.ne_zero_of_lt takes.2.2.1⟩

/-- The uses of the text: the transport at slots of 64 bytes, and the group at its four numbers. -/
theorem uses : Line.scheme.choices.all = [lineUse, groupUse] ∧
    lineUse.unit = QuodLibrary.Transport.record.name ∧ lineUse.arguments = [64] ∧
    groupUse.unit = QuodLibrary.PrimeGroup.record.name ∧
    groupUse.arguments = [modulus, order, 512, 32] := by decide +kernel

/-- **What the uses of the text place** at the library's catalogue. -/
theorem placed : Line.scheme.choices.all.mapM
      (QuodLibrary.catalogue.place (Line.scheme.capacity [])) =
    some (units takes.2.1 takes.2.2.2 64 (Line.scheme.capacity []) lineUse.key) := by
  have line : QuodLibrary.catalogue.place (Line.scheme.capacity []) lineUse =
      some (QuodLibrary.Transport.placed 64 (Line.scheme.capacity []) lineUse.key) := by
    rw [Catalogue.place, uses.2.1, QuodLibrary.catalogue_line]
    exact QuodLibrary.Transport.meaning_of_width uses.2.2.1 (by decide)
  have group : QuodLibrary.catalogue.place (Line.scheme.capacity []) groupUse =
      some (QuodLibrary.PrimeGroup.placed modulus order 512 32 takes.2.1 takes.2.2.2) := by
    rw [Catalogue.place, uses.2.2.2.1, show QuodLibrary.catalogue.find?
      (·.record.name = QuodLibrary.PrimeGroup.record.name) = some QuodLibrary.PrimeGroup.unit
      from rfl]
    exact QuodLibrary.PrimeGroup.meaning_of_takes (capacity := Line.scheme.capacity [])
      uses.2.2.2.2 takes
  rw [uses.1]
  simp only [List.mapM_cons, List.mapM_nil, line, group]
  rfl

/-- The record makes the instance and the prover. -/
theorem made : Line.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers =
    some (deployed.1, deployed.2) := by
  rw [Prod.mk.eta]
  exact (Option.some_get _).symm

/-- The record passes the check for soundness. -/
theorem ready : (lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    plainGoal Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.soundness) = true := by decide +kernel

/-- The record passes the checks for completeness. -/
theorem proves : (lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    lineProves QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    plainGoal Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.completeness) = true := by decide +kernel

/-! ## The author's part, at whatever assembly the catalogue means -/

section

variable {v : Vocabulary} {a : Assembly v}
  (means : QuodLibrary.catalogue.assembly Line.scheme.choices (Line.scheme.capacity []) =
    some ⟨v, a⟩)
  [samplers : ∀ type, SampleableType (CoinOf a.model.interpretation type)]
include means

/-- **The argument for soundness.** -/
noncomputable def argued : Argues Line.scheme [] a.model
    (types := QuodLibrary.PrimeGroup.carrier modulus order) (claim := claimType)
    (witness := scalarType) (Multiple (ZMod order) (Element modulus order))
    (1 / (order : ENNReal)) :=
  ofPlaced means placed
    (motive := fun v a => QuodLibrary.catalogue.assembly Line.scheme.choices
        (Line.scheme.capacity []) = some ⟨v, a⟩ →
      [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
      Argues Line.scheme [] a.model (types := QuodLibrary.PrimeGroup.carrier modulus order)
        (claim := claimType) (witness := scalarType) (Multiple (ZMod order) (Element modulus order))
        (1 / (order : ENNReal)))
    (by
      intro together services means samplers
      let : ∀ type, SampleableType (CoinOf (interpretation together) type) := samplers
      exact Argues.of_round (stage := Exchange.linked) (Bool.and_eq_true_iff.mp ready).1 made
        means (show Line.scheme.stages = [Exchange.linked] from rfl) exchange_isPlain
        (computes together) ⟨fun _ => ()⟩ (argument together _) (fun _ => Iff.rfl)
        (argument_within together _))
    means

/-- **The argument for completeness.** -/
theorem honest : Honest Line.scheme [] a.model
    (types := QuodLibrary.PrimeGroup.carrier modulus order) (claim := claimType)
    (witness := scalarType) (Multiple (ZMod order) (Element modulus order)) :=
  ofPlaced means placed
    (motive := fun v a => QuodLibrary.catalogue.assembly Line.scheme.choices
        (Line.scheme.capacity []) = some ⟨v, a⟩ →
      [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
      Honest Line.scheme [] a.model (types := QuodLibrary.PrimeGroup.carrier modulus order)
        (claim := claimType) (witness := scalarType) (Multiple (ZMod order) (Element modulus order)))
    (by
      intro together services means samplers
      let : ∀ type, SampleableType (CoinOf (interpretation together) type) := samplers
      have checked := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp proves).1
      refine Honest.of_round (stage := Exchange.linked) checked.1 checked.2 made means
        (show Line.scheme.stages = [Exchange.linked] from rfl) exchange_isPlain exchange_isSpoken
        (computes together) ?_
      rintro supported ⟨g, h, u, w, ⟨⟩⟩ (x : ZMod order) related
      obtain ⟨rfl, rfl⟩ := (relates_iff together g h u w x).mp related
      exact ⟨((x, ()) : ZMod order × Unit), rfl, completes together supported g h x⟩)
    means

end

/-! ## The premises about the numbers -/

/-- **An element of the group that is not its zero**: the power of two by the modulus less one over
the order. That its power by the order is one is computed. -/
def other : Element modulus order where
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
noncomputable def bound (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + 1) *
    ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * (1 / (2 ^ 256 - 189 : Nat)))

/-- The ratio of a slot of 64 bytes, as the text writes it. -/
theorem slot : slotRatio 64 = ((2 ^ 256 + 1 : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) := by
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
theorem enough (budget : Budget) :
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
    0xbc98dfb8276024fec1d9c61621fda02761ffd7ca788d596373d66e556f341b4f := by decide +kernel

/-- The digest of the prover. -/
theorem prover_number : deployed.2.number =
    0x88fcb5fb097e9819fb8315e61d039a4c2d2a234897f1c535a1cdef954b3eb273 := by decide +kernel

/-- **Soundness of the equality of two logarithms over the line, as it is published**, in the group
of the residues modulo the number of the text whose power by `2 ^ 256 - 189` is one: a player that
hashes `q` lines makes the verifier accept a claim with no witness with a chance of at most
`(q + 1) * (1 + 1 / 2 ^ 256) / (2 ^ 256 - 189)`. -/
theorem sound : Sound QuodLibrary.catalogue
    0xbc98dfb8276024fec1d9c61621fda02761ffd7ca788d596373d66e556f341b4f
    (QuodLibrary.PrimeGroup.carrier modulus (2 ^ 256 - 189)) claimType scalarType
    (Multiple (ZMod (2 ^ 256 - 189)) (Element modulus (2 ^ 256 - 189)))
    fun budget => (budget key% "line.queries" + 1) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * (1 / (2 ^ 256 - 189 : Nat))) :=
  ⟨deployed.1, digest,
    sound_of_record (text := Line.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩ ready
      made rfl argued error_sound enough unrelated guess⟩

/-- **Completeness of the equality of two logarithms over the line, as it is published**: the
verifier always accepts what the prover gives of a claim and its witness. -/
theorem complete : Complete QuodLibrary.catalogue
    0xbc98dfb8276024fec1d9c61621fda02761ffd7ca788d596373d66e556f341b4f
    0x88fcb5fb097e9819fb8315e61d039a4c2d2a234897f1c535a1cdef954b3eb273
    (QuodLibrary.PrimeGroup.carrier modulus (2 ^ 256 - 189)) claimType scalarType
    (Multiple (ZMod (2 ^ 256 - 189)) (Element modulus (2 ^ 256 - 189))) fun _ => 0 :=
  ⟨deployed.1, deployed.2, digest, prover_number,
    complete_of_record (text := Line.scheme) QuodLibrary.catalogue_line rfl ⟨1, Nat.one_lt_two⟩
      proves made rfl honest error_complete related zero_lt_one⟩

/-- `sound` is the goal of soundness that the text states, whatever the prover is. -/
theorem sound_goal (prover : Resolved) : GoalPublished QuodLibrary.catalogue deployed.1 prover
    Line.scheme.relation Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)] :=
  published_sound (text := Line.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩ ready made
    rfl argued error_sound enough unrelated guess prover

/-- `complete` is the goal of completeness that the text states. -/
theorem complete_goal : GoalPublished QuodLibrary.catalogue deployed.1 deployed.2
    Line.scheme.relation Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)] :=
  published_complete (text := Line.scheme) QuodLibrary.catalogue_line rfl ⟨1, Nat.one_lt_two⟩
    proves made rfl honest error_complete related zero_lt_one

end

end QuodSchemes.EqualLogarithm.Published
