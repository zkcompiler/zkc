module

import QuodSchemesTests.Support.Inverses.Author.Given
import QuodSchemesTests.Support.Inverses.Published
import QuodSchemesTests.Support.RandomMultiple.Author.Given
import QuodSchemesTests.Support.RandomMultiple.Published
import QuodSchemesTests.Support.TwoRows.Published
import QuodTests.Support.KernelRfl

/-!
# A record over the line and one unit

The scheme of random multiples is such a record over the arithmetic of a field
(`QuodSchemesTests.Support.RandomMultiple`), and that of two rows over a group with its scalars
(`QuodSchemesTests.Support.TwoRows`). That of two inverses has a witness and no size
(`QuodSchemesTests.Support.Inverses`). Their statements are published at every size at which two
programs pass: that the record makes an instance, and that the error of the goal covers the
protocol. Here both pass at one size of each, so the statements hold of an instance, and the
relation and the bound stand in a reader's words.

Then what the two programs refuse: a record that is not over the line and the unit (`overUnit`), and
an error that is too small, that counts other queries, or that is one for no query (`covers`).
-/

namespace QuodSchemesTests.Record.OverLine

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes
open QuodLibrary.Arithmetic hiding meaning
open QuodSchemesTests.Support QuodSchemesTests.Support.RandomMultiple

/-! ## At three rounds -/

/-- The record makes an instance and its prover at three rounds. -/
theorem made : (Line.scheme.made [3] catalogue provers).isSome = true := by kernel_rfl

/-- **The instance is sound**: a claim that is not zero is accepted with at most this chance. -/
example : ((Line.scheme.made [3] catalogue provers).get made).1.Sound catalogue
    (Arithmetic.carrier (ZMod Primes.p25519)) (.primitive key% "field") (.tuple [])
    (fun claim _ => claim = (0 : ZMod Primes.p25519)) fun budget =>
      (budget key% "line.queries" + (3 : Nat)) * ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) *
        ((1 : Nat) / (Primes.p25519 : Nat))) :=
  Published.Line.sound 3 made (by decide +kernel)

/-- **It is complete** with that prover: a claim of zero is accepted. -/
example : ((Line.scheme.made [3] catalogue provers).get made).1.Complete catalogue
    ((Line.scheme.made [3] catalogue provers).get made).2
    (Arithmetic.carrier (ZMod Primes.p25519)) (.primitive key% "field") (.tuple [])
    (fun claim _ => claim = (0 : ZMod Primes.p25519)) fun _ => 0 :=
  Published.Line.complete 3 made

/-! ## Over a group, at rows of three elements -/

/-- The elements of the group of `two_rows.quod`. -/
abbrev G : Type := PrimeGroup.Element 98784247763 Primes.mersenne

/-- The record makes an instance and its prover there. -/
theorem rows_made : (TwoRows.Rows.scheme.made [2] catalogue provers).isSome = true := by kernel_rfl

/-- The sum of the first element of each row and of the other two. -/
def Sums (claim : G × (G × (Fin 2 → G) × Unit) × (G × (Fin 2 → G) × Unit) × Unit) (_ : Unit) :
    Prop :=
  (claim.2.1.1 + ∑ place, claim.2.1.2.1 place) + (claim.2.2.1.1 + ∑ place, claim.2.2.1.2.1 place) =
    claim.1

/-- **The instance is sound**: an element that is not the sum of the two rows is accepted with at
most this chance. -/
example : ((TwoRows.Rows.scheme.made [2] catalogue provers).get rows_made).1.Sound catalogue
    (PrimeGroup.carrier 98784247763 Primes.mersenne) (TwoRowsRules.Rows.claim 2) (.tuple []) Sums
    fun budget => (budget key% "line.queries" + (1 : Nat)) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((1 : Nat) / (Primes.mersenne : Nat))) :=
  TwoRows.Published.Rows.sound 2 rows_made (by decide +kernel)

/-- **It is complete** with that prover, which samples a scalar: the sum is accepted, whatever that
scalar is. -/
example : ((TwoRows.Rows.scheme.made [2] catalogue provers).get rows_made).1.Complete catalogue
    ((TwoRows.Rows.scheme.made [2] catalogue provers).get rows_made).2
    (PrimeGroup.carrier 98784247763 Primes.mersenne) (TwoRowsRules.Rows.claim 2) (.tuple []) Sums
    fun _ => 0 :=
  TwoRows.Published.Rows.complete 2 rows_made

/-! ## With a witness -/

/-- The record makes an instance and its prover. -/
theorem nonzero_made : (Inverses.Nonzero.scheme.made [] catalogue provers).isSome = true := by
  kernel_rfl

/-- Two elements of the field of `inverses.quod`. -/
abbrev Two : Type := ZMod Primes.p25519 × ZMod Primes.p25519 × Unit

/-- The type of these in the language. -/
def two : GroundTy :=
  .tuple [.primitive key% "field", .primitive key% "field"]

/-- **The instance is sound**: two elements of which one has no inverse are accepted with at most
this chance, though the prover speaks after the coin too. -/
example : ((Inverses.Nonzero.scheme.made [] catalogue provers).get nonzero_made).1.Sound catalogue
    (Arithmetic.carrier (ZMod Primes.p25519)) two two
    (fun (values inverses : Two) => values.1 * inverses.1 = 1 ∧ values.2.1 * inverses.2.1 = 1)
    fun budget => (budget key% "line.queries" + (1 : Nat)) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((1 : Nat) / (Primes.p25519 : Nat))) :=
  Inverses.Published.Nonzero.sound nonzero_made (by decide +kernel)

/-- **It is complete** with that prover, which knows the inverses. -/
example : ((Inverses.Nonzero.scheme.made [] catalogue provers).get nonzero_made).1.Complete
    catalogue ((Inverses.Nonzero.scheme.made [] catalogue provers).get nonzero_made).2
    (Arithmetic.carrier (ZMod Primes.p25519)) two two
    (fun (values inverses : Two) => values.1 * inverses.1 = 1 ∧ values.2.1 * inverses.2.1 = 1)
    fun _ => 0 :=
  Inverses.Published.Nonzero.complete nonzero_made

/-- **The answers belong in the count.** With answers that are given before the coin, one coin at
the most passes for any two elements, those with inverses among them. But a prover that answers
after the coin passes at every coin for these. So a count with the answers before the coin would
bound the chance of a claim that always passes. -/
example {F : Type} [Field F] [DecidableEq F] (values : F × F × Unit) (shift : F) :
    (∀ answers,
        {coin : F | InversesRules.taken values answers (shift + coin) = true}.ncard ≤ 1) ∧
      ∀ inverses, InversesRules.Inverse values inverses = true → ∀ coin, ∃ answers,
        InversesRules.taken values answers (shift + coin) = true := by
  refine ⟨fun answers => ?_, fun inverses related coin => ⟨_, Inverses.Author.taken_product values
    inverses ((Inverses.Author.inverse_iff values inverses).mp related) (shift + coin)⟩⟩
  refine le_of_le_of_eq (Set.ncard_le_ncard (t := {values.1 * answers.1 - shift}) ?_
    (Set.finite_singleton _)) (Set.ncard_singleton _)
  exact fun coin right =>
    eq_sub_of_add_eq' ((Inverses.Author.taken_iff values answers _).mp right).1.symm

/-! ## The uses of a record -/

/-- The record with other choices. -/
def Line.withUses (uses : List UnitUse) : Scheme :=
  { Line.scheme with choices := { Line.choices with uses } }

/-- The record is over the line at 64 bytes and the residues of this prime, of which an element has
32 bytes, and it is not at another slot, another prime or other bytes, nor over a group. -/
example : OverLine.overUnit Line.scheme 64 (Arithmetic.unitAt Primes.p25519 32) = true ∧
    OverLine.overUnit Line.scheme 32 (Arithmetic.unitAt Primes.p25519 32) = false ∧
    OverLine.overUnit Line.scheme 64 (Arithmetic.unitAt Primes.below256 32) = false ∧
    OverLine.overUnit Line.scheme 64 (Arithmetic.unitAt Primes.p25519 33) = false ∧
    OverLine.overUnit Line.scheme 64 (PrimeGroup.unitAt Primes.p25519 Primes.p25519 32 32) =
      false := by decide +kernel

/-- Refused are a record whose elements have no room for every residue, one that uses a second unit
beside the line, one that uses none, and one that the verifier hears as it is spoken. -/
example : OverLine.overUnit (Line.withUses
      [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩, [Primes.p25519, 31], []⟩])
      64 (Arithmetic.unitAt Primes.p25519 31) = false ∧
    OverLine.overUnit (Line.withUses (Line.choices.uses ++ Line.choices.uses))
      64 (Arithmetic.unitAt Primes.p25519 32) = false ∧
    OverLine.overUnit (Line.withUses []) 64 (Arithmetic.unitAt Primes.p25519 32) = false ∧
    OverLine.overUnit { Line.scheme with choices := { Line.choices with carrier := .channel } }
      64 (Arithmetic.unitAt Primes.p25519 32) = false := by decide +kernel

/-- Whether the record of two rows is over the line at 64 bytes and a group at four numbers. -/
noncomputable def overGroup (modulus order bytes scalarBytes : Nat) [NeZero modulus]
    [NeZero order] : Bool :=
  OverLine.overUnit TwoRows.Rows.scheme 64 (PrimeGroup.unitAt modulus order bytes scalarBytes)

/-- **Each number of a unit counts.** That record is over the group at its own four numbers, and not
where one of them is another, nor over the arithmetic of the residues of its order. -/
example : overGroup 98784247763 Primes.mersenne 5 4 = true ∧
    overGroup 98784247764 Primes.mersenne 5 4 = false ∧
    overGroup 98784247763 46 5 4 = false ∧
    overGroup 98784247763 Primes.mersenne 6 4 = false ∧
    overGroup 98784247763 Primes.mersenne 5 5 = false ∧
    OverLine.overUnit TwoRows.Rows.scheme 64 (Arithmetic.unitAt Primes.mersenne 4) = false := by
  decide +kernel

/-- The unit takes each of those numbers, so it is for the record that they are refused. -/
example : PrimeGroup.Takes 98784247764 Primes.mersenne 5 4 ∧ PrimeGroup.Takes 98784247763 46 5 4 ∧
    PrimeGroup.Takes 98784247763 Primes.mersenne 6 4 ∧
    PrimeGroup.Takes 98784247763 Primes.mersenne 5 5 ∧ Arithmetic.Takes Primes.mersenne 4 := by
  decide +kernel

/-! ## The error of a goal -/

/-- The verifier draws a coin in each round, so the blocks that the error is about are as many as
the rounds. -/
example : [0, 3, 80].map (OverLine.blocks Line.scheme [·]) = [0, 3, 80] := by decide +kernel

/-- The error of the goal of soundness covers one element of the field at each coin, and not two.
That of the goal of completeness is zero and covers nothing. -/
example : OverLine.covers Line.scheme [3] (1 / Primes.p25519) Line.goals[0].error = true ∧
    OverLine.covers Line.scheme [3] (2 / Primes.p25519) Line.goals[0].error = false ∧
    OverLine.covers Line.scheme [3] (1 / Primes.p25519) Line.goals[1].error = false := by
  decide +kernel

/-- Over the group a coin is a scalar, and there are as many of these as the order says. -/
example : OverLine.covers TwoRows.Rows.scheme [2] (1 / Primes.mersenne)
      TwoRows.Rows.goals[0].error = true ∧
    OverLine.covers TwoRows.Rows.scheme [2] (2 / Primes.mersenne)
      TwoRows.Rows.goals[0].error = false := by decide +kernel

/-- An error of a query and a half covers it. Each of the next three errors is that one with one
thing otherwise, and is refused for this alone: a query adds nothing, no coin of the verifier is
counted beside the queries, or the error is one for no query. The last one counts the queries of
another class. -/
example : let covered := OverLine.covers Line.scheme [3] (1 / Primes.p25519)
    covered (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 2))) = true ∧
    covered (.ratio (.literal 1) (.literal 2)) = false ∧
    covered (.count key% "line.queries") = false ∧
    covered (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 1))) = false ∧
    covered (.add (.count key% "other.queries") (.ratio (.literal 1) (.literal 2))) = false := by
  decide +kernel

/-- **A relation that holds of every claim is not what the text says**, so no author gives it: the
record's own relation leaves some claim without a witness. -/
example : ¬ RandomMultipleRules.Line.Says Primes.p25519 3 fun _ _ => True := fun author =>
  one_ne_zero ((Author.is_zero_iff (1 : ZMod Primes.p25519)).mp
    ((author.same 1 ()).mpr trivial))

end QuodSchemesTests.Record.OverLine
