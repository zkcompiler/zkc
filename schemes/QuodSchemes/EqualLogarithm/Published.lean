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
    (types := QuodLibrary.PrimeGroup.carrier modulus order) (claim := claimT)
    (witness := scalarT) (Multiple (ZMod order) (Element modulus order))
    (1 / (order : ENNReal)) :=
  ofPlaced means placed
    (motive := fun v a => QuodLibrary.catalogue.assembly Line.scheme.choices
        (Line.scheme.capacity []) = some ⟨v, a⟩ →
      [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
      Argues Line.scheme [] a.model (types := QuodLibrary.PrimeGroup.carrier modulus order)
        (claim := claimT) (witness := scalarT) (Multiple (ZMod order) (Element modulus order))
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
    (types := QuodLibrary.PrimeGroup.carrier modulus order) (claim := claimT)
    (witness := scalarT) (Multiple (ZMod order) (Element modulus order)) :=
  ofPlaced means placed
    (motive := fun v a => QuodLibrary.catalogue.assembly Line.scheme.choices
        (Line.scheme.capacity []) = some ⟨v, a⟩ →
      [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
      Honest Line.scheme [] a.model (types := QuodLibrary.PrimeGroup.carrier modulus order)
        (claim := claimT) (witness := scalarT) (Multiple (ZMod order) (Element modulus order)))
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

end

end QuodSchemes.EqualLogarithm.Published
