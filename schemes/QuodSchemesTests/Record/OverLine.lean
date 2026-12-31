module

import QuodSchemesTests.Support.RandomMultiple.Author.Given
import QuodSchemesTests.Support.RandomMultiple.Published
import QuodTests.Support.KernelRfl

/-!
# A record over the line and one field

The scheme of random multiples is such a record (`QuodSchemesTests.Support.RandomMultiple`), and its
statements are published at every number of rounds at which two programs pass: that the record makes
an instance, and that the error of the goal covers the protocol. Here both pass at three rounds, so
the statements hold of an instance, and the relation and the bound stand in a reader's words.

Then what the two programs refuse: a record that is not over the line and one field (`overField`),
and an error that is too small, that counts other queries, or that is one for no query (`covers`).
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

/-! ## The uses of a record -/

/-- The record with other choices. -/
def Line.withUses (uses : List UnitUse) : Scheme :=
  { Line.scheme with choices := { Line.choices with uses } }

/-- The record is over the line at 64 bytes and the residues of this prime, of which an element has
32 bytes, and it is not at another slot, another prime or other bytes. -/
example : OverLine.overField Line.scheme 64 Primes.p25519 32 = true ∧
    OverLine.overField Line.scheme 32 Primes.p25519 32 = false ∧
    OverLine.overField Line.scheme 64 Primes.below256 32 = false ∧
    OverLine.overField Line.scheme 64 Primes.p25519 33 = false := by decide +kernel

/-- Refused are a record whose elements have no room for every residue, one that uses a second unit
beside the line, one that uses none, and one that the verifier hears as it is spoken. -/
example : OverLine.overField (Line.withUses
      [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩, [Primes.p25519, 31], []⟩])
      64 Primes.p25519 31 = false ∧
    OverLine.overField (Line.withUses (Line.choices.uses ++ Line.choices.uses))
      64 Primes.p25519 32 = false ∧
    OverLine.overField (Line.withUses []) 64 Primes.p25519 32 = false ∧
    OverLine.overField { Line.scheme with choices := { Line.choices with carrier := .channel } }
      64 Primes.p25519 32 = false := by decide +kernel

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
