module

public import QuodSchemes.Record.OverLine.Soundness
public import QuodSchemes.SumCheck.Rules
public import QuodSchemes.SumCheck.Stated

/-!
# What is asked for the soundness of the records of the text `sum_check`

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

Of each is what its relation says of typed values, and what an author gives for its goal of
soundness.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary QuodSchemes
    OracleSpec OracleComp QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

omit [Declared v] [OfRing I] in
/-- The value of `Adds` as typed code is its function. -/
theorem Adds_value (d n : Nat) (claim : (Nat → Nat → Element I) × Element I × Unit) (witness : Unit)
    :
    Adds.typed.value (ring I.carrier) I.equal [d, n] (claim, witness, ()) = Adds d n claim witness
        :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `Multiplies` as typed code is its function. -/
theorem Multiplies_value (n : Nat) (claim : (Nat → Element I) × Element I × Unit) (witness : Unit) :
    Multiplies.typed.value (ring I.carrier) I.equal [n] (claim, witness, ()) = Multiplies n claim
        witness :=
  (rfl)

/-! ## The record `Table` of `Sum` -/

/-- **What the relation of `Table` says of typed values**, wherever the arithmetic is. -/
theorem Table.relates (d n : Nat) (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit)
    (known : Unit) :
    Demonstrandum.relates I Table.relation [d, n]
        [encode I.carrier (Table.claim d n) claim, encode I.carrier Table.witness known] ↔
      Adds (F := Element I) d n (nth fun j => nth (claim.1 j), claim.2.1, ()) () = true :=
  OverLine.relates_of_means (Arithmetic.means I (function := Adds.typed) (program := Adds.linked)
      (by decide +kernel) [d, n] rfl (claim, known, ()) (.typed (.typed .nil)))
      (Adds_value I d n _ _)

/-- **What an author says of the record `Table`** at sizes, over the residues of a prime: that a
relation in a reader's words is what the text says. -/
structure Table.Says (modulus : Nat) [Fact modulus.Prime] (d n : Nat)
    (relation : (Fin (2 ^ n) → Fin d → ZMod modulus) × ZMod modulus × Unit → Unit → Prop) : Prop
        where
  same : ∀ (claim : (Fin (2 ^ n) → Fin d → ZMod modulus) × ZMod modulus × Unit) (known : Unit),
      Adds (F := ZMod modulus) d n (nth fun j => nth (claim.1 j), claim.2.1, ()) () = true ↔
        relation claim known
  /-- The field of the text is that of these residues. -/
  over : OverLine.overField Table.scheme 64 modulus 32 = true := by decide +kernel

/-- The record `Table` with the relation of an author. -/
def Table.overField {modulus : Nat} [prime : Fact modulus.Prime] {d n : Nat}
    {relation : (Fin (2 ^ n) → Fin d → ZMod modulus) × ZMod modulus × Unit → Unit → Prop}
    (author : Table.Says modulus d n relation) :
    OverLine.OverField Table.scheme 64 modulus 32 [d, n] (claim := Table.claim d n)
        (witness := Table.witness) relation where
  over := author.over
  takes := (OverLine.parametersAt_tidy _ _).trans rfl
  described := Sum.linked
  last := rfl
  computes together stated known :=
      (Table.relates (OverLine.meant together) d n stated known).trans (author.same stated known)

/-- **What an author gives for the soundness of `Table`**: that the relation leaves some claim
without a witness, and evidence of `Sum` wherever the arithmetic is, for the claims that the text
relates, with a number of elements of the field that pass at each coin. -/
structure Table.Soundness (modulus : Nat) [Fact modulus.Prime] (d n : Nat)
    (relation : (Fin (2 ^ n) → Fin d → ZMod modulus) × ZMod modulus × Unit → Unit → Prop)
    (count : Nat)
    extends Table.Says modulus d n relation where
  unrelated : ∃ claim, ∀ known, ¬ relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [Finite (Element I)] [∀ type, SampleableType (CoinOf I type)]
      (answers : QueryImpl (Asks I) Id),
      Sum.Evidence answers d n (fun claim => Adds (F := Element I) d n
          (nth fun j => nth (claim.1 j), claim.2.1, ()) () = true)
        (fun _ => True) ((count : ENNReal) / (Nat.card (Element I) : ENNReal))

/-- It is what a record is asked. -/
noncomputable def Table.Soundness.given {modulus : Nat} [prime : Fact modulus.Prime] {d n : Nat}
    {relation : (Fin (2 ^ n) → Fin d → ZMod modulus) × ZMod modulus × Unit → Unit → Prop}
    {count : Nat}
    (author : Table.Soundness modulus d n relation count) :
    OverLine.Soundness Table.scheme 64 modulus 32 [d, n] (claim := Table.claim d n)
        (witness := Table.witness) relation (count / modulus) where
  toOverField := Table.overField author.toSays
  output := .tuple []
  proof together _ _ := ((author.proof (OverLine.noAnswers together)).change
      (fun stated related => ⟨(), (author.same stated ()).mp related⟩) fun _ held => held).mono
      (OverLine.share together _).le
  unrelated := author.unrelated

/-! ## The record `Tree` of `Product` -/

/-- **What the relation of `Tree` says of typed values**, wherever the arithmetic is. -/
theorem Tree.relates (n : Nat) (claim : (Fin (2 ^ n) → Element I) × Element I × Unit) (known : Unit)
    :
    Demonstrandum.relates I Tree.relation [n]
        [encode I.carrier (Tree.claim n) claim, encode I.carrier Tree.witness known] ↔
      Multiplies (F := Element I) n (nth claim.1, claim.2.1, ()) () = true :=
  OverLine.relates_of_means (Arithmetic.means I (function := Multiplies.typed)
      (program := Multiplies.linked) (by decide +kernel) [n] rfl (claim, known, ())
      (.typed (.typed .nil))) (Multiplies_value I n _ _)

/-- **What an author says of the record `Tree`** at sizes, over the residues of a prime: that a
relation in a reader's words is what the text says. -/
structure Tree.Says (modulus : Nat) [Fact modulus.Prime] (n : Nat)
    (relation : (Fin (2 ^ n) → ZMod modulus) × ZMod modulus × Unit → Unit → Prop) : Prop where
  same : ∀ (claim : (Fin (2 ^ n) → ZMod modulus) × ZMod modulus × Unit) (known : Unit),
      Multiplies (F := ZMod modulus) n (nth claim.1, claim.2.1, ()) () = true ↔
        relation claim known
  /-- The field of the text is that of these residues. -/
  over : OverLine.overField Tree.scheme 64 modulus 32 = true := by decide +kernel

/-- The record `Tree` with the relation of an author. -/
def Tree.overField {modulus : Nat} [prime : Fact modulus.Prime] {n : Nat}
    {relation : (Fin (2 ^ n) → ZMod modulus) × ZMod modulus × Unit → Unit → Prop}
    (author : Tree.Says modulus n relation) :
    OverLine.OverField Tree.scheme 64 modulus 32 [n] (claim := Tree.claim n)
        (witness := Tree.witness) relation where
  over := author.over
  takes := (OverLine.parametersAt_tidy _ _).trans rfl
  described := Product.linked
  last := rfl
  computes together stated known :=
      (Tree.relates (OverLine.meant together) n stated known).trans (author.same stated known)

/-- **What an author gives for the soundness of `Tree`**: that the relation leaves some claim
without a witness, and evidence of `Product` wherever the arithmetic is, for the claims that the
text relates, with a number of elements of the field that pass at each coin. -/
structure Tree.Soundness (modulus : Nat) [Fact modulus.Prime] (n : Nat)
    (relation : (Fin (2 ^ n) → ZMod modulus) × ZMod modulus × Unit → Unit → Prop)
    (count : Nat)
    extends Tree.Says modulus n relation where
  unrelated : ∃ claim, ∀ known, ¬ relation claim known
  proof : ∀ {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
      [Finite (Element I)] [∀ type, SampleableType (CoinOf I type)]
      (answers : QueryImpl (Asks I) Id),
      Product.Evidence answers n (fun claim => Multiplies (F := Element I) n
          (nth claim.1, claim.2.1, ()) () = true)
        (fun _ => True) ((count : ENNReal) / (Nat.card (Element I) : ENNReal))

/-- It is what a record is asked. -/
noncomputable def Tree.Soundness.given {modulus : Nat} [prime : Fact modulus.Prime] {n : Nat}
    {relation : (Fin (2 ^ n) → ZMod modulus) × ZMod modulus × Unit → Unit → Prop}
    {count : Nat}
    (author : Tree.Soundness modulus n relation count) :
    OverLine.Soundness Tree.scheme 64 modulus 32 [n] (claim := Tree.claim n)
        (witness := Tree.witness) relation (count / modulus) where
  toOverField := Tree.overField author.toSays
  output := .tuple []
  proof together _ _ := ((author.proof (OverLine.noAnswers together)).change
      (fun stated related => ⟨(), (author.same stated ()).mp related⟩) fun _ held => held).mono
      (OverLine.share together _).le
  unrelated := author.unrelated

end

end QuodSchemes.SumCheckRules
