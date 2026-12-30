module

import QuodSchemes.SumCheck.Published

/-!
# What is published of sum-check and of the tree of products

The two statements of each scheme in a reader's words, with the relation and the bound written out
(`QuodSchemes.SumCheck.Published`): at every size at which the record makes an instance, and for
soundness its error covers the protocol. A program decides both, here at a few sizes.

Every goal that the text states of a scheme is published, of one instance and the prover of its
record (`table`, `tree`).
-/

namespace QuodSchemesTests.SumCheck.Published

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes
open QuodSchemes.SumCheck
open QuodSchemes.SumCheck.Published
open QuodLibrary.Arithmetic hiding meaning

/-- An element of the field. -/
abbrev field : GroundTy := .primitive key% "field"

/-- The residues of the prime of the text. -/
abbrev Number : Type := ZMod Primes.p25519

/-! ## In a reader's words -/

section

variable (d n : Nat) (made : (Table.scheme.made [d, n] catalogue provers).isSome = true)

/-- **Sum-check of a table is sound.** A claim is a table of `2 ^ n` rows and `d` columns with a
number. If the number is not the sum over the rows of the products of their entries, a player with
so many queries is accepted with at most this chance. -/
example (covered : OverLine.covers Table.scheme [d, n] (d / Primes.p25519)
      Table.goals[0].error = true) :
    ((Table.scheme.made [d, n] catalogue provers).get made).1.Sound catalogue
      (Arithmetic.carrier Number)
      (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => field, field]) (.tuple [])
      (fun (claim : (Fin (2 ^ n) → Fin d → Number) × Number × Unit) _ =>
        claim.2.1 = ∑ row, ∏ column, claim.1 row column)
      fun budget => (budget key% "line.queries" + n) *
        ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * (d / (Primes.p25519 : Nat))) :=
  Table.sound d n made covered

/-- **It is complete** with the prover of its record, with no error. -/
example : ((Table.scheme.made [d, n] catalogue provers).get made).1.Complete catalogue
      ((Table.scheme.made [d, n] catalogue provers).get made).2 (Arithmetic.carrier Number)
      (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => field, field]) (.tuple [])
      (fun (claim : (Fin (2 ^ n) → Fin d → Number) × Number × Unit) _ =>
        claim.2.1 = ∑ row, ∏ column, claim.1 row column) fun _ => 0 :=
  Table.complete d n made

end

section

variable (n : Nat) (made : (Tree.scheme.made [n] catalogue provers).isSome = true)

/-- **A tree of products is sound.** A claim is `2 ^ n` inputs with an output. If the output is not
the product of the inputs, a player with so many queries is accepted with at most this chance. -/
example (covered : OverLine.covers Tree.scheme [n] (3 / Primes.p25519)
      Tree.goals[0].error = true) :
    ((Tree.scheme.made [n] catalogue provers).get made).1.Sound catalogue
      (Arithmetic.carrier Number) (.tuple [.sequence (2 ^ n) fun _ => field, field]) (.tuple [])
      (fun (claim : (Fin (2 ^ n) → Number) × Number × Unit) _ =>
        ∏ input, claim.1 input = claim.2.1)
      fun budget => (budget key% "line.queries" + (n * (n + 1) : Nat) / (2 : Nat)) *
        ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((3 : Nat) / (Primes.p25519 : Nat))) :=
  Tree.sound n made covered

/-- **It is complete** with the prover of its record, with no error. -/
example : ((Tree.scheme.made [n] catalogue provers).get made).1.Complete catalogue
      ((Tree.scheme.made [n] catalogue provers).get made).2 (Arithmetic.carrier Number)
      (.tuple [.sequence (2 ^ n) fun _ => field, field]) (.tuple [])
      (fun (claim : (Fin (2 ^ n) → Number) × Number × Unit) _ =>
        ∏ input, claim.1 input = claim.2.1) fun _ => 0 :=
  Tree.complete n made

end

/-! ## Every goal of the text -/

/-- **Every goal that the text states of `Table` is published** of its instance and prover. -/
theorem table (d n : Nat) (made : (Table.scheme.made [d, n] catalogue provers).isSome = true)
    (covered : OverLine.covers Table.scheme [d, n] (d / Primes.p25519)
      Table.goals[0].error = true) :
    ∀ goal ∈ Table.goals, GoalPublished catalogue
      ((Table.scheme.made [d, n] catalogue provers).get made).1
      ((Table.scheme.made [d, n] catalogue provers).get made).2 Table.relation goal :=
  List.forall_mem_cons.mpr ⟨Table.sound_goal d n made covered _,
    List.forall_mem_singleton.mpr (Table.complete_goal d n made)⟩

/-- **Every goal that the text states of `Tree` is published** of its instance and prover. -/
theorem tree (n : Nat) (made : (Tree.scheme.made [n] catalogue provers).isSome = true)
    (covered : OverLine.covers Tree.scheme [n] (3 / Primes.p25519)
      Tree.goals[0].error = true) :
    ∀ goal ∈ Tree.goals, GoalPublished catalogue
      ((Tree.scheme.made [n] catalogue provers).get made).1
      ((Tree.scheme.made [n] catalogue provers).get made).2 Tree.relation goal :=
  List.forall_mem_cons.mpr ⟨Tree.sound_goal n made covered _,
    List.forall_mem_singleton.mpr (Tree.complete_goal n made)⟩

/-! ## At sizes -/

/-- A table with no column, one with one row, and one with eight rows of three columns. -/
example := table 0 1 (by decide +kernel) (by decide +kernel)
example := table 2 0 (by decide +kernel) (by decide +kernel)
example := table 3 3 (by decide +kernel) (by decide +kernel)

/-- One input, and eight. -/
example := tree 0 (by decide +kernel) (by decide +kernel)
example := tree 3 (by decide +kernel) (by decide +kernel)

/-- The error of the goal of `Table` covers as many elements of the field at each coin as the table
has columns, and no element more. That of `Tree` covers three, and not four. -/
example : OverLine.covers Table.scheme [3, 3] (3 / Primes.p25519) Table.goals[0].error = true ∧
    OverLine.covers Table.scheme [3, 3] (4 / Primes.p25519) Table.goals[0].error = false ∧
    OverLine.covers Tree.scheme [2] (3 / Primes.p25519) Tree.goals[0].error = true ∧
    OverLine.covers Tree.scheme [2] (4 / Primes.p25519) Tree.goals[0].error = false := by
  decide +kernel

end QuodSchemesTests.SumCheck.Published
