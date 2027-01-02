module

public import QuodSchemes.Record.OverLine.Soundness
public import QuodSchemesTests.Support.Inverses.Rules
public import QuodSchemesTests.Support.Inverses.Stated

/-!
# What is asked for the soundness of the records of the text `inverses`

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

Of each is what its relation says of typed values, and what an author gives for its goal of
soundness.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

omit [Declared v] [OfRing I] in
/-- The value of `Inverse` as typed code is its function. -/
theorem Inverse_value (claim : Element I × Element I × Unit)
    (witness : Element I × Element I × Unit) :
    Inverse.typed.value (ring I.carrier) I.equal [] (claim, witness, ()) = Inverse claim witness :=
  (rfl)

/-! ## The record `Nonzero` of `Divides` -/

/-- **What the relation of `Nonzero` says of typed values**, wherever the arithmetic is. -/
theorem Nonzero.relates (claim : Element I × Element I × Unit)
    (known : Element I × Element I × Unit) :
    Demonstrandum.relates I Nonzero.relation []
        [encode I.carrier Nonzero.claim claim, encode I.carrier Nonzero.witness known] ↔
      Inverse (F := Element I) (claim.1, claim.2.1, ()) (known.1, known.2.1, ()) = true :=
  OverLine.relates_of_means (Arithmetic.means I (function := Inverse.typed)
      (program := Inverse.linked) (by decide +kernel) [] rfl (claim, known, ())
      (.typed (.typed .nil))) (Inverse_value I _ _)

/-- **What an author says of the record `Nonzero`** at sizes, over the residues of a prime: that a
relation in a reader's words is what the text says. -/
structure Nonzero.Says (modulus : Nat) [Fact modulus.Prime]
    (relation : ZMod modulus × ZMod modulus × Unit → ZMod modulus × ZMod modulus × Unit → Prop) :
        Prop where
  same : ∀ (claim : ZMod modulus × ZMod modulus × Unit)
      (known : ZMod modulus × ZMod modulus × Unit),
      Inverse (F := ZMod modulus) (claim.1, claim.2.1, ()) (known.1, known.2.1, ()) = true ↔
        relation claim known
  /-- The text uses the unit at these numbers. -/
  over : OverLine.overUnit Nonzero.scheme 64 (Arithmetic.unitAt modulus 32) = true :=
      by decide +kernel

/-- The record `Nonzero` with the relation of an author. -/
def Nonzero.overUnit {modulus : Nat} [prime : Fact modulus.Prime]
    {relation : ZMod modulus × ZMod modulus × Unit → ZMod modulus × ZMod modulus × Unit → Prop}
    (author : Nonzero.Says modulus relation) :
    OverLine.OverUnit Nonzero.scheme 64 (Arithmetic.unitAt modulus 32) [] (claim := Nonzero.claim)
        (witness := Nonzero.witness) relation where
  over := author.over
  takes := (OverLine.parametersAt_tidy _ _).trans rfl
  described := Divides.linked
  last := rfl
  computes together stated known :=
      (Nonzero.relates (OverLine.meant together) stated known).trans (author.same stated known)

/-- **What an author gives for the soundness of `Nonzero`**: that the relation leaves some claim
without a witness, and evidence of `Divides` wherever the arithmetic is, for the claims that the
text relates, with a number of elements of the field that pass at each coin. -/
structure Nonzero.Soundness (modulus : Nat) [Fact modulus.Prime]
    (relation : ZMod modulus × ZMod modulus × Unit → ZMod modulus × ZMod modulus × Unit → Prop)
    (count : Nat)
    extends Nonzero.Says modulus relation where
  unrelated : ∃ claim, ∀ known, ¬ relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [Finite (Element I)] [∀ type, SampleableType (CoinOf I type)]
      (answers : QueryImpl (Asks I) Id),
      Divides.Evidence answers (fun claim => ∃ known : Element I × Element I × Unit, Inverse
          (F := Element I) (claim.1, claim.2.1, ()) (known.1, known.2.1, ()) = true)
        (fun _ => True) ((count : ENNReal) / (Nat.card (Element I) : ENNReal))

/-- It is what a record is asked. -/
noncomputable def Nonzero.Soundness.given {modulus : Nat} [prime : Fact modulus.Prime]
    {relation : ZMod modulus × ZMod modulus × Unit → ZMod modulus × ZMod modulus × Unit → Prop}
    {count : Nat}
    (author : Nonzero.Soundness modulus relation count) :
    OverLine.Soundness Nonzero.scheme 64 (Arithmetic.unitAt modulus 32) [] (claim := Nonzero.claim)
        (witness := Nonzero.witness) relation (count / modulus) where
  toOverUnit := Nonzero.overUnit author.toSays
  output := .tuple []
  proof together _ _ := ((author.proof (OverLine.noAnswers together)).change
      (fun stated related => related.imp fun known holds => (author.same stated known).mp holds)
          fun _ held => held).mono
      (OverLine.share together _).le
  unrelated := author.unrelated

end

end QuodSchemesTests.Support.InversesRules
