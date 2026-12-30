module

public import QuodSchemes.Record.OverLine.Completeness
public import QuodSchemes.SumCheck.Records
public import QuodSchemes.SumCheck.SpokenRules

/-!
# What is asked for the completeness of the records of the text `sum_check`

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

Of each is what an author gives for its goal of completeness.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

/-! ## The record `Table` of `Sum` -/

/-- **What an author gives for the completeness of `Table`**: that the relation gives some claim a
witness, and that the speaking roles of `Sum` pass wherever the arithmetic is, at a claim and a
witness that the text relates. -/
structure Table.Completeness (modulus : Nat) [Fact modulus.Prime] (d n : Nat)
    (relation : (Fin (2 ^ n) → Fin d → ZMod modulus) × ZMod modulus × Unit → Unit → Prop) : Prop
    extends Table.Says modulus d n relation where
  related : ∃ claim known, relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [∀ type, SampleableType (CoinOf I type)] (answers : QueryImpl (Asks I) Id)
      (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit),
      Adds (F := Element I) d n (nth fun j => nth (claim.1 j), claim.2.1, ()) () = true →
      Sum.Spoken answers d n claim () fun _ _ => True

/-- It is what a record is asked. -/
noncomputable def Table.Completeness.given {modulus : Nat} [prime : Fact modulus.Prime] {d n : Nat}
    {relation : (Fin (2 ^ n) → Fin d → ZMod modulus) × ZMod modulus × Unit → Unit → Prop}
    (author : Table.Completeness modulus d n relation) :
    OverLine.Completeness Table.scheme 64 modulus 32 [d, n] (claim := Table.claim d n)
        (witness := Table.witness) relation where
  toOverField := Table.overField author.toSays
  quiet := by decide +kernel
  silent := by decide +kernel
  spoken together _ _ stated known related :=
      have passed := author.proof (I := OverLine.meant together) (OverLine.noAnswers together)
          stated
      (passed ((author.same stated known).mpr related)).at_record rfl
  related := author.related

/-! ## The record `Tree` of `Product` -/

/-- **What an author gives for the completeness of `Tree`**: that the relation gives some claim a
witness, and that the speaking roles of `Product` pass wherever the arithmetic is, at a claim and a
witness that the text relates. -/
structure Tree.Completeness (modulus : Nat) [Fact modulus.Prime] (n : Nat)
    (relation : (Fin (2 ^ n) → ZMod modulus) × ZMod modulus × Unit → Unit → Prop) : Prop
    extends Tree.Says modulus n relation where
  related : ∃ claim known, relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [∀ type, SampleableType (CoinOf I type)] (answers : QueryImpl (Asks I) Id)
      (claim : (Fin (2 ^ n) → Element I) × Element I × Unit),
      Multiplies (F := Element I) n (nth claim.1, claim.2.1, ()) () = true →
      Product.Spoken answers n claim () fun _ _ => True

/-- It is what a record is asked. -/
noncomputable def Tree.Completeness.given {modulus : Nat} [prime : Fact modulus.Prime] {n : Nat}
    {relation : (Fin (2 ^ n) → ZMod modulus) × ZMod modulus × Unit → Unit → Prop}
    (author : Tree.Completeness modulus n relation) :
    OverLine.Completeness Tree.scheme 64 modulus 32 [n] (claim := Tree.claim n)
        (witness := Tree.witness) relation where
  toOverField := Tree.overField author.toSays
  quiet := by decide +kernel
  silent := by decide +kernel
  spoken together _ _ stated known related :=
      have passed := author.proof (I := OverLine.meant together) (OverLine.noAnswers together)
          stated
      (passed ((author.same stated known).mpr related)).at_record rfl
  related := author.related

end

end QuodSchemes.SumCheckRules
