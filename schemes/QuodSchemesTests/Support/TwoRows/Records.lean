module

public import QuodSchemes.Record.OverLine.Soundness
public import QuodSchemesTests.Support.TwoRows.Rules
public import QuodSchemesTests.Support.TwoRows.Stated

/-!
# What is asked for the soundness of the records of the text `two_rows`

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

Of each is what its relation says of typed values, and what an author gives for its goal of
soundness.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemesTests.Support.TwoRows
open QuodLibrary.PrimeGroup hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Scalar I)]
    [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]

omit [Declared v] [OfModule I] in
/-- The value of `Totals` as typed code is its function. -/
theorem Totals_value (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Nat → GroupElement I) × Unit) ×
    (GroupElement I × (Nat → GroupElement I) × Unit) × Unit) (witness : Unit) :
    Totals.typed.value (operations I.carrier) I.equal [n] (claim, witness, ()) = Totals n claim
        witness :=
  (rfl)

/-! ## The record `Rows` of `Sums` -/

/-- **What the relation of `Rows` says of typed values**, wherever the group is. -/
theorem Rows.relates (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) (known : Unit) :
    Demonstrandum.relates I Rows.relation [n]
        [encode I.carrier (Rows.claim n) claim, encode I.carrier Rows.witness known] ↔
      Totals (G := GroupElement I) n (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()),
          (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), ()) () = true :=
  OverLine.relates_of_means (PrimeGroup.means I (function := Totals.typed)
      (program := Totals.linked) (by decide +kernel) [n] rfl (claim, known, ())
      (.typed (.typed .nil))) (Totals_value I n _ _)

/-- **What an author says of the record `Rows`** at sizes, over the residues modulo a number whose
power by a prime order is one: that a relation in a reader's words is what the text says. -/
structure Rows.Says (modulus order : Nat) [NeZero modulus] [Fact order.Prime] (n : Nat)
    (relation : PrimeGroup.Element modulus order ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        Unit → Unit → Prop) : Prop where
  same : ∀ (claim : PrimeGroup.Element modulus order ×
      (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
      (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) × Unit)
      (known : Unit),
      Totals (G := PrimeGroup.Element modulus order) n
          (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) () = true ↔
        relation claim known
  /-- The text uses the unit at these numbers. -/
  over : OverLine.overUnit Rows.scheme 64 (PrimeGroup.unitAt modulus order 5 4) = true :=
      by decide +kernel

/-- The record `Rows` with the relation of an author. -/
def Rows.overUnit {modulus order : Nat} [NeZero modulus] [prime : Fact order.Prime] {n : Nat}
    {relation : PrimeGroup.Element modulus order ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        Unit → Unit → Prop}
    (author : Rows.Says modulus order n relation) :
    OverLine.OverUnit Rows.scheme 64 (PrimeGroup.unitAt modulus order 5 4) [n]
        (claim := Rows.claim n) (witness := Rows.witness) relation where
  over := author.over
  takes := (OverLine.parametersAt_tidy _ _).trans rfl
  described := Sums.linked
  last := rfl
  computes together stated known :=
      (Rows.relates (OverLine.meant together) n stated known).trans (author.same stated known)

/-- **What an author gives for the soundness of `Rows`**: that the relation leaves some claim
without a witness, and evidence of `Sums` wherever the group is, for the claims that the text
relates, with a number of elements of the field that pass at each coin. -/
structure Rows.Soundness (modulus order : Nat) [NeZero modulus] [Fact order.Prime] (n : Nat)
    (relation : PrimeGroup.Element modulus order ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        Unit → Unit → Prop)
    (count : Nat)
    extends Rows.Says modulus order n relation where
  unrelated : ∃ claim, ∀ known, ¬ relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Scalar I)]
      [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]
      [Finite (Scalar I)] [∀ type, SampleableType (CoinOf I type)]
      (answers : QueryImpl (Asks I) Id),
      Sums.Evidence answers n (fun claim => Totals (G := GroupElement I) n
          (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) () = true)
        (fun _ => True) ((count : ENNReal) / (Nat.card (Scalar I) : ENNReal))

/-- It is what a record is asked. -/
noncomputable def Rows.Soundness.given {modulus order : Nat} [NeZero modulus]
    [prime : Fact order.Prime] {n : Nat}
    {relation : PrimeGroup.Element modulus order ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        (PrimeGroup.Element modulus order × (Fin n → PrimeGroup.Element modulus order) × Unit) ×
        Unit → Unit → Prop}
    {count : Nat}
    (author : Rows.Soundness modulus order n relation count) :
    OverLine.Soundness Rows.scheme 64 (PrimeGroup.unitAt modulus order 5 4) [n]
        (claim := Rows.claim n) (witness := Rows.witness) relation (count / order) where
  toOverUnit := Rows.overUnit author.toSays
  output := .tuple []
  proof together _ _ := ((author.proof (OverLine.noAnswers together)).change
      (fun stated related => ⟨(), (author.same stated ()).mp related⟩) fun _ held => held).mono
      (OverLine.share together _).le
  unrelated := author.unrelated

end

end QuodSchemesTests.Support.TwoRowsRules
