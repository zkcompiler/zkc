module

public import Demonstrandum.Statement.Published.Goal
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Provers
public import QuodSchemes.Record.OverLine.Covers
public import QuodSchemesTests.Support.Inverses.Author.Relations
public import QuodSchemesTests.Support.Inverses.Datum
public import QuodSchemesTests.Support.Inverses.Stated
import QuodSchemesTests.Support.Inverses.Author.Given
import QuodSchemesTests.Support.Inverses.SpokenRecords

/-!
# What is published of the records of the text `inverses`

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

The goals of soundness and of completeness that the text states, each of the instance that its
record makes at sizes: in a reader's words, and as the goal of the text.

An author gives of each record `R` the relation in a reader's words, over any field `F`, as
`Author.R.Related` (the module `Author.Relations`), and with it `Author.R.soundness` and
`Author.R.completeness`, of the types `R.Soundness` and `R.Completeness` (the module
`Author.Given`).
-/

namespace QuodSchemesTests.Support.Inverses.Published

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes QuodSchemesTests.Support.InversesRules
open QuodLibrary.Arithmetic hiding meaning

public section

/-! ## The record `Nonzero` of `Divides` -/

/-- **The instance of `Nonzero` is sound** at all sizes at which the record makes one and the
numbers of the goal cover its protocol; a program decides both. The bound is the one of the text. -/
theorem Nonzero.sound (made : (Nonzero.scheme.made [] catalogue provers).isSome = true)
    (covered : OverLine.covers Nonzero.scheme [] (1 / Primes.p25519)
      Nonzero.goals[0].error = true) :
    ((Nonzero.scheme.made [] catalogue provers).get made).1.Sound catalogue
        (Arithmetic.carrier (ZMod Primes.p25519)) Nonzero.claim Nonzero.witness
        (Author.Nonzero.Related (F := ZMod Primes.p25519)) Nonzero.bound :=
  Author.Nonzero.soundness.given.sound made ⟨0, by decide⟩ (by decide +kernel) covered fun _ => rfl

/-- **The goal of soundness of `Nonzero` is published** of the instance. -/
theorem Nonzero.sound_goal (made : (Nonzero.scheme.made [] catalogue provers).isSome = true)
    (covered : OverLine.covers Nonzero.scheme [] (1 / Primes.p25519)
      Nonzero.goals[0].error = true) (prover : Resolved) :
    GoalPublished catalogue ((Nonzero.scheme.made [] catalogue provers).get made).1 prover
        Nonzero.relation Nonzero.goals[0] :=
  Author.Nonzero.soundness.given.published made ⟨0, by decide⟩ (by decide +kernel) covered prover

/-- **The instance of `Nonzero` is complete** with the prover that the record makes, with no error,
at all sizes at which it makes them. -/
theorem Nonzero.complete (made : (Nonzero.scheme.made [] catalogue provers).isSome = true) :
    ((Nonzero.scheme.made [] catalogue provers).get made).1.Complete catalogue
        ((Nonzero.scheme.made [] catalogue provers).get made).2
        (Arithmetic.carrier (ZMod Primes.p25519)) Nonzero.claim Nonzero.witness
        (Author.Nonzero.Related (F := ZMod Primes.p25519)) fun _ => 0 :=
  Author.Nonzero.completeness.given.complete made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-- **The goal of completeness of `Nonzero` is published** of the instance and its prover. -/
theorem Nonzero.complete_goal (made : (Nonzero.scheme.made [] catalogue provers).isSome = true) :
    GoalPublished catalogue ((Nonzero.scheme.made [] catalogue provers).get made).1
        ((Nonzero.scheme.made [] catalogue provers).get made).2 Nonzero.relation Nonzero.goals[1] :=
  Author.Nonzero.completeness.given.published made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

end

end QuodSchemesTests.Support.Inverses.Published
