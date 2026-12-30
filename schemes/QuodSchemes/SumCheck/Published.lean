module

public import Demonstrandum.Statement.Published.Goal
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Provers
public import QuodSchemes.Record.OverLine.Covers
public import QuodSchemes.SumCheck.Author.Relations
public import QuodSchemes.SumCheck.Datum
public import QuodSchemes.SumCheck.Stated
import QuodSchemes.SumCheck.Author.Given
import QuodSchemes.SumCheck.SpokenRecords

/-!
# What is published of the records of the text `sum_check`

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

The goals of soundness and of completeness that the text states, each of the instance that its
record makes at sizes: in a reader's words, and as the goal of the text.

An author gives of each record `R` the relation in a reader's words, over any field `F`, as
`Author.R.Related` (the module `Author.Relations`), and with it `Author.R.soundness` and
`Author.R.completeness`, of the types `R.Soundness` and `R.Completeness` (the module
`Author.Given`).
-/

namespace QuodSchemes.SumCheck.Published

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic hiding meaning

public section

/-! ## The record `Table` of `Sum` -/

/-- **The instance of `Table` is sound** at all sizes at which the record makes one and the numbers
of the goal cover its protocol; a program decides both. The bound is the one of the text. -/
theorem Table.sound (d n : Nat) (made : (Table.scheme.made [d, n] catalogue provers).isSome = true)
    (covered : OverLine.covers Table.scheme [d, n] (d / Primes.p25519)
      Table.goals[0].error = true) :
    ((Table.scheme.made [d, n] catalogue provers).get made).1.Sound catalogue
        (Arithmetic.carrier (ZMod Primes.p25519)) (Table.claim d n) Table.witness
        (Author.Table.Related (F := ZMod Primes.p25519) d n) (Table.bound d n) :=
  (Author.Table.soundness d n).given.sound made ⟨0, by decide⟩ (by decide +kernel) covered fun _ =>
      rfl

/-- **The goal of soundness of `Table` is published** of the instance. -/
theorem Table.sound_goal (d n : Nat)
    (made : (Table.scheme.made [d, n] catalogue provers).isSome = true)
    (covered : OverLine.covers Table.scheme [d, n] (d / Primes.p25519)
      Table.goals[0].error = true) (prover : Resolved) :
    GoalPublished catalogue ((Table.scheme.made [d, n] catalogue provers).get made).1 prover
        Table.relation Table.goals[0] :=
  (Author.Table.soundness d n).given.published made ⟨0, by decide⟩ (by decide +kernel) covered
      prover

/-- **The instance of `Table` is complete** with the prover that the record makes, with no error, at
all sizes at which it makes them. -/
theorem Table.complete (d n : Nat)
    (made : (Table.scheme.made [d, n] catalogue provers).isSome = true) :
    ((Table.scheme.made [d, n] catalogue provers).get made).1.Complete catalogue
        ((Table.scheme.made [d, n] catalogue provers).get made).2
        (Arithmetic.carrier (ZMod Primes.p25519)) (Table.claim d n) Table.witness
        (Author.Table.Related (F := ZMod Primes.p25519) d n) fun _ => 0 :=
  (Author.Table.completeness d n).given.complete made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-- **The goal of completeness of `Table` is published** of the instance and its prover. -/
theorem Table.complete_goal (d n : Nat)
    (made : (Table.scheme.made [d, n] catalogue provers).isSome = true) :
    GoalPublished catalogue ((Table.scheme.made [d, n] catalogue provers).get made).1
        ((Table.scheme.made [d, n] catalogue provers).get made).2 Table.relation Table.goals[1] :=
  (Author.Table.completeness d n).given.published made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-! ## The record `Tree` of `Product` -/

/-- **The instance of `Tree` is sound** at all sizes at which the record makes one and the numbers
of the goal cover its protocol; a program decides both. The bound is the one of the text. -/
theorem Tree.sound (n : Nat) (made : (Tree.scheme.made [n] catalogue provers).isSome = true)
    (covered : OverLine.covers Tree.scheme [n] (3 / Primes.p25519)
      Tree.goals[0].error = true) :
    ((Tree.scheme.made [n] catalogue provers).get made).1.Sound catalogue
        (Arithmetic.carrier (ZMod Primes.p25519)) (Tree.claim n) Tree.witness
        (Author.Tree.Related (F := ZMod Primes.p25519) n) (Tree.bound n) :=
  (Author.Tree.soundness n).given.sound made ⟨0, by decide⟩ (by decide +kernel) covered fun _ => rfl

/-- **The goal of soundness of `Tree` is published** of the instance. -/
theorem Tree.sound_goal (n : Nat) (made : (Tree.scheme.made [n] catalogue provers).isSome = true)
    (covered : OverLine.covers Tree.scheme [n] (3 / Primes.p25519)
      Tree.goals[0].error = true) (prover : Resolved) :
    GoalPublished catalogue ((Tree.scheme.made [n] catalogue provers).get made).1 prover
        Tree.relation Tree.goals[0] :=
  (Author.Tree.soundness n).given.published made ⟨0, by decide⟩ (by decide +kernel) covered prover

/-- **The instance of `Tree` is complete** with the prover that the record makes, with no error, at
all sizes at which it makes them. -/
theorem Tree.complete (n : Nat) (made : (Tree.scheme.made [n] catalogue provers).isSome = true) :
    ((Tree.scheme.made [n] catalogue provers).get made).1.Complete catalogue
        ((Tree.scheme.made [n] catalogue provers).get made).2
        (Arithmetic.carrier (ZMod Primes.p25519)) (Tree.claim n) Tree.witness
        (Author.Tree.Related (F := ZMod Primes.p25519) n) fun _ => 0 :=
  (Author.Tree.completeness n).given.complete made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-- **The goal of completeness of `Tree` is published** of the instance and its prover. -/
theorem Tree.complete_goal (n : Nat) (made : (Tree.scheme.made [n] catalogue provers).isSome = true)
    :
    GoalPublished catalogue ((Tree.scheme.made [n] catalogue provers).get made).1
        ((Tree.scheme.made [n] catalogue provers).get made).2 Tree.relation Tree.goals[1] :=
  (Author.Tree.completeness n).given.published made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-! ## The record `CircuitAt` of `OutputAt` -/

/-- **The instance of `CircuitAt` is sound** at all sizes at which the record makes one and the
numbers of the goal cover its protocol; a program decides both. The bound is the one of the text. -/
theorem CircuitAt.sound (w n : Nat)
    (made : (CircuitAt.scheme.made [w, n] catalogue provers).isSome = true)
    (covered : OverLine.covers CircuitAt.scheme [w, n] (3 / Primes.p25519)
      CircuitAt.goals[0].error = true) :
    ((CircuitAt.scheme.made [w, n] catalogue provers).get made).1.Sound catalogue
        (Arithmetic.carrier (ZMod Primes.p25519)) (CircuitAt.claim w n) CircuitAt.witness
        (Author.CircuitAt.Related (F := ZMod Primes.p25519) w n) (CircuitAt.bound w n) :=
  (Author.CircuitAt.soundness w n).given.sound made ⟨0, by decide⟩ (by decide +kernel) covered fun _
      => rfl

/-- **The goal of soundness of `CircuitAt` is published** of the instance. -/
theorem CircuitAt.sound_goal (w n : Nat)
    (made : (CircuitAt.scheme.made [w, n] catalogue provers).isSome = true)
    (covered : OverLine.covers CircuitAt.scheme [w, n] (3 / Primes.p25519)
      CircuitAt.goals[0].error = true) (prover : Resolved) :
    GoalPublished catalogue ((CircuitAt.scheme.made [w, n] catalogue provers).get made).1 prover
        CircuitAt.relation CircuitAt.goals[0] :=
  (Author.CircuitAt.soundness w n).given.published made ⟨0, by decide⟩ (by decide +kernel) covered
      prover

/-- **The instance of `CircuitAt` is complete** with the prover that the record makes, with no
error, at all sizes at which it makes them. -/
theorem CircuitAt.complete (w n : Nat)
    (made : (CircuitAt.scheme.made [w, n] catalogue provers).isSome = true) :
    ((CircuitAt.scheme.made [w, n] catalogue provers).get made).1.Complete catalogue
        ((CircuitAt.scheme.made [w, n] catalogue provers).get made).2
        (Arithmetic.carrier (ZMod Primes.p25519)) (CircuitAt.claim w n) CircuitAt.witness
        (Author.CircuitAt.Related (F := ZMod Primes.p25519) w n) fun _ => 0 :=
  (Author.CircuitAt.completeness w n).given.complete made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-- **The goal of completeness of `CircuitAt` is published** of the instance and its prover. -/
theorem CircuitAt.complete_goal (w n : Nat)
    (made : (CircuitAt.scheme.made [w, n] catalogue provers).isSome = true) :
    GoalPublished catalogue ((CircuitAt.scheme.made [w, n] catalogue provers).get made).1
        ((CircuitAt.scheme.made [w, n] catalogue provers).get made).2 CircuitAt.relation
        CircuitAt.goals[1] :=
  (Author.CircuitAt.completeness w n).given.published made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-! ## The record `Circuit` of `Output` -/

/-- **The instance of `Circuit` is sound** at all sizes at which the record makes one and the
numbers of the goal cover its protocol; a program decides both. The bound is the one of the text. -/
theorem Circuit.sound (w n : Nat)
    (made : (Circuit.scheme.made [w, n] catalogue provers).isSome = true)
    (covered : OverLine.covers Circuit.scheme [w, n] ((w + 3 : Nat) / Primes.p25519)
      Circuit.goals[0].error = true) :
    ((Circuit.scheme.made [w, n] catalogue provers).get made).1.Sound catalogue
        (Arithmetic.carrier (ZMod Primes.p25519)) (Circuit.claim w n) Circuit.witness
        (Author.Circuit.Related (F := ZMod Primes.p25519) w n) (Circuit.bound w n) :=
  (Author.Circuit.soundness w n).given.sound made ⟨0, by decide⟩ (by decide +kernel) covered fun _
      => rfl

/-- **The goal of soundness of `Circuit` is published** of the instance. -/
theorem Circuit.sound_goal (w n : Nat)
    (made : (Circuit.scheme.made [w, n] catalogue provers).isSome = true)
    (covered : OverLine.covers Circuit.scheme [w, n] ((w + 3 : Nat) / Primes.p25519)
      Circuit.goals[0].error = true) (prover : Resolved) :
    GoalPublished catalogue ((Circuit.scheme.made [w, n] catalogue provers).get made).1 prover
        Circuit.relation Circuit.goals[0] :=
  (Author.Circuit.soundness w n).given.published made ⟨0, by decide⟩ (by decide +kernel) covered
      prover

/-- **The instance of `Circuit` is complete** with the prover that the record makes, with no error,
at all sizes at which it makes them. -/
theorem Circuit.complete (w n : Nat)
    (made : (Circuit.scheme.made [w, n] catalogue provers).isSome = true) :
    ((Circuit.scheme.made [w, n] catalogue provers).get made).1.Complete catalogue
        ((Circuit.scheme.made [w, n] catalogue provers).get made).2
        (Arithmetic.carrier (ZMod Primes.p25519)) (Circuit.claim w n) Circuit.witness
        (Author.Circuit.Related (F := ZMod Primes.p25519) w n) fun _ => 0 :=
  (Author.Circuit.completeness w n).given.complete made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

/-- **The goal of completeness of `Circuit` is published** of the instance and its prover. -/
theorem Circuit.complete_goal (w n : Nat)
    (made : (Circuit.scheme.made [w, n] catalogue provers).isSome = true) :
    GoalPublished catalogue ((Circuit.scheme.made [w, n] catalogue provers).get made).1
        ((Circuit.scheme.made [w, n] catalogue provers).get made).2 Circuit.relation
        Circuit.goals[1] :=
  (Author.Circuit.completeness w n).given.published made ⟨1, by decide⟩ (by decide +kernel)
      (by decide +kernel)

end

end QuodSchemes.SumCheck.Published
