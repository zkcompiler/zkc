module

public import QuodSchemes.Record.OverLine.Completeness
public import QuodSchemesTests.Support.Inverses.Records
public import QuodSchemesTests.Support.Inverses.SpokenRules

/-!
# What is asked for the completeness of the records of the text `inverses`

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

Of each is what an author gives for its goal of completeness.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

/-! ## The record `Nonzero` of `Divides` -/

/-- **What an author gives for the completeness of `Nonzero`**: that the relation gives some claim a
witness, and that the speaking roles of `Divides` pass wherever the arithmetic is, at a claim and a
witness that the text relates. -/
structure Nonzero.Completeness (modulus : Nat) [Fact modulus.Prime]
    (relation : ZMod modulus × ZMod modulus × Unit → ZMod modulus × ZMod modulus × Unit → Prop) :
        Prop
    extends Nonzero.Says modulus relation where
  related : ∃ claim known, relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [∀ type, SampleableType (CoinOf I type)] (answers : QueryImpl (Asks I) Id)
      (claim : Element I × Element I × Unit) (known : Element I × Element I × Unit),
      Inverse (F := Element I) (claim.1, claim.2.1, ()) (known.1, known.2.1, ()) = true →
      Divides.Spoken answers claim (known.1, known.2.1, ()) fun _ _ => True

/-- It is what a record is asked. -/
noncomputable def Nonzero.Completeness.given {modulus : Nat} [prime : Fact modulus.Prime]
    {relation : ZMod modulus × ZMod modulus × Unit → ZMod modulus × ZMod modulus × Unit → Prop}
    (author : Nonzero.Completeness modulus relation) :
    OverLine.Completeness Nonzero.scheme 64 (Arithmetic.unitAt modulus 32) []
        (claim := Nonzero.claim) (witness := Nonzero.witness) relation where
  toOverUnit := Nonzero.overUnit author.toSays
  silent := by decide +kernel
  spoken together _ _ stated known related :=
      have passed := author.proof (I := OverLine.meant together) (OverLine.noAnswers together)
          stated known
      (passed ((author.same stated known).mpr related)).at_record rfl
  related := author.related

end

end QuodSchemesTests.Support.InversesRules
