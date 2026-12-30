module

public import QuodSchemes.Record.OverLine.Completeness
public import QuodSchemesTests.Support.RandomMultiple.Records
public import QuodSchemesTests.Support.RandomMultiple.SpokenRules

/-!
# What is asked for the completeness of the records of the text `random_multiple`

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

Of each is what an author gives for its goal of completeness.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

/-! ## The record `Line` of `Multiples` -/

/-- **What an author gives for the completeness of `Line`**: that the relation gives some claim a
witness, and that the speaking roles of `Multiples` pass wherever the arithmetic is, at a claim and
a witness that the text relates. -/
structure Line.Completeness (modulus : Nat) [Fact modulus.Prime] (n : Nat)
    (relation : ZMod modulus → Unit → Prop) : Prop
    extends Line.Says modulus n relation where
  related : ∃ claim known, relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [∀ type, SampleableType (CoinOf I type)] (answers : QueryImpl (Asks I) Id)
      (claim : Element I),
      Zero (F := Element I) n claim () = true →
      Multiples.Spoken answers n claim () fun _ _ => True

/-- It is what a record is asked. -/
noncomputable def Line.Completeness.given {modulus : Nat} [prime : Fact modulus.Prime] {n : Nat}
    {relation : ZMod modulus → Unit → Prop}
    (author : Line.Completeness modulus n relation) :
    OverLine.Completeness Line.scheme 64 modulus 32 [n] (claim := Line.claim)
        (witness := Line.witness) relation where
  toOverField := Line.overField author.toSays
  quiet := by decide +kernel
  silent := by decide +kernel
  spoken together _ _ stated known related :=
      have passed := author.proof (I := OverLine.meant together) (OverLine.noAnswers together)
          stated
      (passed ((author.same stated known).mpr related)).at_record rfl
  related := author.related

end

end QuodSchemesTests.Support.RandomMultipleRules
