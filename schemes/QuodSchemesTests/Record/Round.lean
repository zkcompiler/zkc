module

import Demonstrandum.Statement.Published.Laws
import QuodSchemes.EqualLogarithm.Argument
import QuodSchemes.EqualRatioLine.Datum
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.Record.Round
import QuodSchemes.RepeatedRound.Datum

/-!
# What is asked of a record whose protocol is one round

The author of such a record proves one statement of the round for each of the two arguments, at the
units that the uses of its text place, and has the arguments from it at whatever assembly the
catalogue means (`QuodSchemes.OverLine.Argues.of_placed`, `Honest.of_placed`). The two published
statements of the equality of two logarithms are made so, and the argument for soundness of the
equal ratio is made so in `QuodSchemesTests.EqualRatioLine.Round`.

**Of the record** the two theorems ask that its one protocol is a round that commits to nothing
(`oneRound`). The records of the equal ratio and of the equality of two logarithms have such a
protocol. That of the opened entry commits, that of the repeated round calls its round in a loop,
and a record may have two protocols: at each of the three the premises of both theorems are false
(`apart`). Completeness asks beside it that the roles that speak only say, compute and sample; a
round that commits to nothing and whose prover asks an operation is no such round
(`DemonstrandumTests.Source.Round.Spoken`).

**Of the author** the two statements ask that the code of the relation computes the published one.
So neither is had at another relation (`sound_apart`, `complete_apart`).
-/

namespace QuodSchemesTests.Record.Round

open Demonstrandum Demonstrandum.Source Quod.Datum QuodSchemes QuodSchemes.OverLine
open QuodSchemes.EqualLogarithm (units interpretation claimType scalarType Multiple Exchange.linked
  SameLogarithm.linked)
open QuodLibrary.PrimeGroup (Element)

set_option maxRecDepth 100000

/-! ## The record -/

/-- Whether a record has one protocol, and this protocol is a round that commits to nothing. -/
def oneRound (text : Scheme) : Bool :=
  match text.stages with
  | [stage] => Round.isPlain stage
  | _ => false

/-- It is what the two theorems ask of a record. -/
theorem oneRound_iff {text : Scheme} : oneRound text = true ↔
    ∃ stage, text.stages = [stage] ∧ Round.isPlain stage = true := by
  unfold oneRound
  split
  next stage one => simp [one]
  next several =>
    exact ⟨fun no => absurd no Bool.false_ne_true, fun ⟨_, one, _⟩ => absurd one (several _)⟩

example : [EqualRatioLine.Line.scheme, EqualLogarithm.Line.scheme].map oneRound = [true, true] := by
  decide +kernel

/-- A record with the protocol of the equality of two logarithms twice. -/
def twice : Scheme :=
  { EqualLogarithm.Line.scheme with
    stages := EqualLogarithm.Line.scheme.stages ++ EqualLogarithm.Line.scheme.stages }

/-- **At a record that commits, at one whose protocol calls a round in a loop and at one with two
protocols, no protocol has the two premises.** -/
theorem apart : ∀ text ∈ [OpenedEntry.Entry.scheme, RepeatedRound.Rounds.scheme, twice],
    ¬ ∃ stage, text.stages = [stage] ∧ Round.isPlain stage = true := by
  have refused : ∀ text ∈ [OpenedEntry.Entry.scheme, RepeatedRound.Rounds.scheme, twice],
      oneRound text = false := by decide +kernel
  exact fun text among asked => Bool.false_ne_true
    ((refused text among).symm.trans (oneRound_iff.mpr asked))

/-! ## The author's part -/

instance : NeZero 23 := ⟨by decide⟩

instance : NeZero 11 := ⟨by decide⟩

/-- The line at slots of 64 bytes and the squares modulo 23, placed together. -/
theorem together : PlacedUnit.Together []
    (units (modulus := 23) (order := 11) (bytes := 1) (scalarBytes := 1) (by decide) (by decide) 64
      1 key% "line") := .of_found (by decide +kernel)

/-- The relation that holds of every claim and every witness. -/
def always (_ : Element 23 11 × Element 23 11 × Element 23 11 × Element 23 11 × Unit)
    (_ : ZMod 11) : Prop := True

/-- The square of two. -/
def four : Element 23 11 := ⟨4, by decide, by decide⟩

/-- The relation of the text does not compute it: the claim of the zero twice and of a square that
is not the zero has no witness. -/
theorem uncomputed : ¬ Computes (interpretation together) EqualLogarithm.Line.scheme.relation []
    (types := QuodLibrary.PrimeGroup.carrier 23 11) (claim := claimType) (witness := scalarType)
    always := fun computes => by
  obtain ⟨_, _, both⟩ := computes.unique (EqualLogarithm.computes together)
  have related : four = (0 : ZMod 11) • (0 : Element 23 11) :=
    ((both ((0, 0, four, 0, ()) : Element 23 11 × Element 23 11 × Element 23 11 × Element 23 11 ×
      Unit) (0 : ZMod 11)).mp trivial).1
  exact absurd (related.trans (smul_zero _)) (by decide)

/-- **The author's part for soundness is of the relation that the text's computes**, whatever the
draws of the coins are and at every number. -/
theorem sound_apart (samplers : ∀ type, SampleableType (CoinOf (interpretation together) type))
    (largest : ENNReal) : ¬ RoundSound (interpretation together) SameLogarithm.linked []
      Exchange.linked (types := QuodLibrary.PrimeGroup.carrier 23 11) (witness := scalarType) always
      largest := fun author => uncomputed author.1

/-- **The author's part for completeness is of the relation that the text's computes.** -/
theorem complete_apart : ¬ RoundComplete (interpretation together) SameLogarithm.linked []
    Exchange.linked (types := QuodLibrary.PrimeGroup.carrier 23 11) (witness := scalarType)
    always := fun author => uncomputed author.1

/-- At the relation that it computes, the round completes in this group too. -/
example : RoundComplete (interpretation together) SameLogarithm.linked [] Exchange.linked
    (types := QuodLibrary.PrimeGroup.carrier 23 11) (witness := scalarType)
    (Multiple (ZMod 11) (Element 23 11)) :=
  EqualLogarithm.complete_round together

end QuodSchemesTests.Record.Round
