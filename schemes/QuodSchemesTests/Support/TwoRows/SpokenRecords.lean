module

public import QuodSchemes.Record.OverLine.Completeness
public import QuodSchemesTests.Support.TwoRows.Records
public import QuodSchemesTests.Support.TwoRows.SpokenRules

/-!
# What is asked for the completeness of the records of the text `two_rows`

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

Of each is what an author gives for its goal of completeness.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemesTests.Support.TwoRows
open QuodLibrary.PrimeGroup hiding meaning

@[expose] public section

/-! ## The record `Rows` of `Sums` -/

/-- **What an author gives for the completeness of `Rows`**: that the relation gives some claim a
witness, and that the speaking roles of `Sums` pass wherever the group is, at a claim and a witness
that the text relates. -/
structure Rows.Completeness (modulus order : Nat) [NeZero modulus] [Fact order.Prime] (n : Nat)
    (relation : PrimeGroup.Element modulus order ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        Unit → Unit → Prop) : Prop
    extends Rows.Says modulus order n relation where
  related : ∃ claim known, relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Scalar I)]
      [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]
      [∀ type, SampleableType (CoinOf I type)] (answers : QueryImpl (Asks I) Id)
      (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
          (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit),
      Totals (G := GroupElement I) n (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()),
          (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), ()) () = true →
      Sums.Spoken answers n claim () fun _ _ => True

/-- It is what a record is asked. -/
noncomputable def Rows.Completeness.given {modulus order : Nat} [NeZero modulus]
    [prime : Fact order.Prime] {n : Nat}
    {relation : PrimeGroup.Element modulus order ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        Unit → Unit → Prop}
    (author : Rows.Completeness modulus order n relation) :
    OverLine.Completeness Rows.scheme 64 (PrimeGroup.unitAt modulus order 5 4) [n]
        (claim := Rows.claim n) (witness := Rows.witness) relation where
  toOverUnit := Rows.overUnit author.toSays
  silent := by decide +kernel
  spoken together _ _ stated known related :=
      have passed := author.proof (I := OverLine.meant together) (OverLine.noAnswers together)
          stated
      (passed ((author.same stated known).mpr related)).at_record rfl
  related := author.related

end

end QuodSchemesTests.Support.TwoRowsRules
