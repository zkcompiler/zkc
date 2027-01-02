module

public import Demonstrandum.Statement.Published.Goal
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.PrimeGroup.Module
public import QuodLibrary.Provers
public import QuodSchemes.Record.OverLine.Covers
public import QuodSchemesTests.Support.TwoRows.Author.Relations
public import QuodSchemesTests.Support.TwoRows.Datum
public import QuodSchemesTests.Support.TwoRows.Stated
import QuodSchemesTests.Support.TwoRows.Author.Given
import QuodSchemesTests.Support.TwoRows.SpokenRecords

/-!
# What is published of the records of the text `two_rows`

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

The goals of soundness and of completeness that the text states, each of the instance that its
record makes at sizes: in a reader's words, and as the goal of the text.

An author gives of each record `R` the relation in a reader's words, over those whose values it has
of any field `F` and any vector space `G` over it, as `Author.R.Related` (the module
`Author.Relations`), and with it `Author.R.soundness` and `Author.R.completeness`, of the types
`R.Soundness` and `R.Completeness` (the module `Author.Given`).

These are at the numbers that the statements have. One for which the library has no name has that of
its setting in the text behind `R`, and the module `Stated` has its value.
-/

namespace QuodSchemesTests.Support.TwoRows.Published

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes QuodSchemesTests.Support.TwoRowsRules
open QuodLibrary.Arithmetic hiding meaning

public section

/-! ## The record `Rows` of `Sums` -/

/-- **The instance of `Rows` is sound** at all sizes at which the record makes one and the numbers
of the goal cover its protocol; a program decides both. The bound is the one of the text. -/
theorem Rows.sound (n : Nat) (made : (Rows.scheme.made [n] catalogue provers).isSome = true)
    (covered : OverLine.covers Rows.scheme [n] (1 / Primes.mersenne)
      Rows.goals[0].error = true) :
    ((Rows.scheme.made [n] catalogue provers).get made).1.Sound catalogue
        (PrimeGroup.carrier Rows.modulus Primes.mersenne) (Rows.claim n) Rows.witness
        (Author.Rows.Related (G := PrimeGroup.Element Rows.modulus Primes.mersenne) n) Rows.bound :=
  (Author.Rows.soundness n).given.sound made ⟨0, by decide⟩ (by decide +kernel) covered fun _ => rfl

/-- **The goal of soundness of `Rows` is published** of the instance. -/
theorem Rows.sound_goal (n : Nat) (made : (Rows.scheme.made [n] catalogue provers).isSome = true)
    (covered : OverLine.covers Rows.scheme [n] (1 / Primes.mersenne)
      Rows.goals[0].error = true) (prover : Resolved) :
    GoalPublished catalogue ((Rows.scheme.made [n] catalogue provers).get made).1 prover
        Rows.relation Rows.goals[0] :=
  (Author.Rows.soundness n).given.published made ⟨0, by decide⟩ (by decide +kernel) covered prover

/-- **The instance of `Rows` is complete** with the prover that the record makes, with no error, at
all sizes at which it makes them. -/
theorem Rows.complete (n : Nat) (made : (Rows.scheme.made [n] catalogue provers).isSome = true) :
    ((Rows.scheme.made [n] catalogue provers).get made).1.Complete catalogue
        ((Rows.scheme.made [n] catalogue provers).get made).2
        (PrimeGroup.carrier Rows.modulus Primes.mersenne) (Rows.claim n) Rows.witness
        (Author.Rows.Related (G := PrimeGroup.Element Rows.modulus Primes.mersenne) n) fun _ => 0 :=
  (Author.Rows.completeness n).given.complete made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-- **The goal of completeness of `Rows` is published** of the instance and its prover. -/
theorem Rows.complete_goal (n : Nat) (made : (Rows.scheme.made [n] catalogue provers).isSome = true)
    :
    GoalPublished catalogue ((Rows.scheme.made [n] catalogue provers).get made).1
        ((Rows.scheme.made [n] catalogue provers).get made).2 Rows.relation Rows.goals[1] :=
  (Author.Rows.completeness n).given.published made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

end

end QuodSchemesTests.Support.TwoRows.Published
