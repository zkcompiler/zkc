module

public import QuodSchemes.Record.OverLine.Soundness
public import QuodSchemesTests.Support.RandomMultiple.Rules
public import QuodSchemesTests.Support.RandomMultiple.Stated

/-!
# What is asked for the soundness of the records of the text `random_multiple`

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

Of each is what its relation says of typed values, and what an author gives for its goal of
soundness.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

omit [Declared v] [OfRing I] in
/-- The value of `Zero` as typed code is its function. -/
theorem Zero_value (n : Nat) (claim : Element I) (witness : Unit) :
    Zero.typed.value (ring I.carrier) I.equal [n] (claim, witness, ()) = Zero n claim witness :=
  (rfl)

/-! ## The record `Line` of `Multiples` -/

/-- **What the relation of `Line` says of typed values**, wherever the arithmetic is. -/
theorem Line.relates (n : Nat) (claim : Element I) (known : Unit) :
    Demonstrandum.relates I Line.relation [n]
        [encode I.carrier Line.claim claim, encode I.carrier Line.witness known] ↔
      Zero (F := Element I) n claim () = true :=
  OverLine.relates_of_means (Arithmetic.means I (function := Zero.typed) (program := Zero.linked)
      (by decide +kernel) [n] rfl (claim, known, ()) (.typed (.typed .nil))) (Zero_value I n _ _)

/-- **What an author says of the record `Line`** at sizes, over the residues of a prime: that a
relation in a reader's words is what the text says. -/
structure Line.Says (modulus : Nat) [Fact modulus.Prime] (n : Nat)
    (relation : ZMod modulus → Unit → Prop) : Prop where
  same : ∀ (claim : ZMod modulus) (known : Unit),
      Zero (F := ZMod modulus) n claim () = true ↔
        relation claim known
  /-- The text uses the unit at these numbers. -/
  over : OverLine.overUnit Line.scheme 64 (Arithmetic.unitAt modulus 32) = true := by decide +kernel

/-- The record `Line` with the relation of an author. -/
def Line.overUnit {modulus : Nat} [prime : Fact modulus.Prime] {n : Nat}
    {relation : ZMod modulus → Unit → Prop}
    (author : Line.Says modulus n relation) :
    OverLine.OverUnit Line.scheme 64 (Arithmetic.unitAt modulus 32) [n] (claim := Line.claim)
        (witness := Line.witness) relation where
  over := author.over
  takes := (OverLine.parametersAt_tidy _ _).trans rfl
  described := Multiples.linked
  last := rfl
  computes together stated known :=
      (Line.relates (OverLine.meant together) n stated known).trans (author.same stated known)

/-- **What an author gives for the soundness of `Line`**: that the relation leaves some claim
without a witness, and evidence of `Multiples` wherever the arithmetic is, for the claims that the
text relates, with a number of elements of the field that pass at each coin. -/
structure Line.Soundness (modulus : Nat) [Fact modulus.Prime] (n : Nat)
    (relation : ZMod modulus → Unit → Prop)
    (count : Nat)
    extends Line.Says modulus n relation where
  unrelated : ∃ claim, ∀ known, ¬ relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [Finite (Element I)] [∀ type, SampleableType (CoinOf I type)]
      (answers : QueryImpl (Asks I) Id),
      Multiples.Evidence answers n (fun claim => Zero (F := Element I) n claim () = true)
        (fun _ => True) ((count : ENNReal) / (Nat.card (Element I) : ENNReal))

/-- It is what a record is asked. -/
noncomputable def Line.Soundness.given {modulus : Nat} [prime : Fact modulus.Prime] {n : Nat}
    {relation : ZMod modulus → Unit → Prop}
    {count : Nat}
    (author : Line.Soundness modulus n relation count) :
    OverLine.Soundness Line.scheme 64 (Arithmetic.unitAt modulus 32) [n] (claim := Line.claim)
        (witness := Line.witness) relation (count / modulus) where
  toOverUnit := Line.overUnit author.toSays
  output := .tuple []
  proof together _ _ := ((author.proof (OverLine.noAnswers together)).change
      (fun stated related => ⟨(), (author.same stated ()).mp related⟩) fun _ held => held).mono
      (OverLine.share together _).le
  unrelated := author.unrelated

end

end QuodSchemesTests.Support.RandomMultipleRules
