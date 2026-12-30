module

public import Demonstrandum.Statement.Published.Goal
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Provers
public import QuodSchemes.Record.OverLine.Covers
public import QuodSchemesTests.Support.RandomMultiple.Author.Relations
public import QuodSchemesTests.Support.RandomMultiple.Datum
public import QuodSchemesTests.Support.RandomMultiple.Stated
import QuodSchemesTests.Support.RandomMultiple.Author.Given
import QuodSchemesTests.Support.RandomMultiple.SpokenRecords

/-!
# What is published of the records of the text `random_multiple`

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

The goals of soundness and of completeness that the text states, each of the instance that its
record makes at sizes: in a reader's words, and as the goal of the text.

An author gives of each record `R` the relation in a reader's words, over any field `F`, as
`Author.R.Related` (the module `Author.Relations`), and with it `Author.R.soundness` and
`Author.R.completeness`, of the types `R.Soundness` and `R.Completeness` (the module
`Author.Given`).
-/

namespace QuodSchemesTests.Support.RandomMultiple.Published

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes QuodSchemesTests.Support.RandomMultipleRules
open QuodLibrary.Arithmetic hiding meaning

public section

/-! ## The record `Line` of `Multiples` -/

/-- **The instance of `Line` is sound** at all sizes at which the record makes one and the numbers
of the goal cover its protocol; a program decides both. The bound is the one of the text. -/
theorem Line.sound (n : Nat) (made : (Line.scheme.made [n] catalogue provers).isSome = true)
    (covered : OverLine.covers Line.scheme [n] (1 / Primes.p25519)
      Line.goals[0].error = true) :
    ((Line.scheme.made [n] catalogue provers).get made).1.Sound catalogue
        (Arithmetic.carrier (ZMod Primes.p25519)) Line.claim Line.witness
        (Author.Line.Related (F := ZMod Primes.p25519) n) (Line.bound n) :=
  (Author.Line.soundness n).given.sound made ⟨0, by decide⟩ (by decide +kernel) covered fun _ => rfl

/-- **The goal of soundness of `Line` is published** of the instance. -/
theorem Line.sound_goal (n : Nat) (made : (Line.scheme.made [n] catalogue provers).isSome = true)
    (covered : OverLine.covers Line.scheme [n] (1 / Primes.p25519)
      Line.goals[0].error = true) (prover : Resolved) :
    GoalPublished catalogue ((Line.scheme.made [n] catalogue provers).get made).1 prover
        Line.relation Line.goals[0] :=
  (Author.Line.soundness n).given.published made ⟨0, by decide⟩ (by decide +kernel) covered prover

/-- **The instance of `Line` is complete** with the prover that the record makes, with no error, at
all sizes at which it makes them. -/
theorem Line.complete (n : Nat) (made : (Line.scheme.made [n] catalogue provers).isSome = true) :
    ((Line.scheme.made [n] catalogue provers).get made).1.Complete catalogue
        ((Line.scheme.made [n] catalogue provers).get made).2
        (Arithmetic.carrier (ZMod Primes.p25519)) Line.claim Line.witness
        (Author.Line.Related (F := ZMod Primes.p25519) n) fun _ => 0 :=
  (Author.Line.completeness n).given.complete made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-- **The goal of completeness of `Line` is published** of the instance and its prover. -/
theorem Line.complete_goal (n : Nat) (made : (Line.scheme.made [n] catalogue provers).isSome = true)
    :
    GoalPublished catalogue ((Line.scheme.made [n] catalogue provers).get made).1
        ((Line.scheme.made [n] catalogue provers).get made).2 Line.relation Line.goals[1] :=
  (Author.Line.completeness n).given.published made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

end

end QuodSchemesTests.Support.RandomMultiple.Published
