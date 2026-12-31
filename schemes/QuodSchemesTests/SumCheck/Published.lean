module

import Demonstrandum.Statement.Published.Laws
import QuodSchemes.SumCheck.Published

/-!
# What is published of sum-check, of the tree of products and of a circuit

The two statements of each scheme in a reader's words, with the relation and the bound written out
(`QuodSchemes.SumCheck.Published`): at every size at which the record makes an instance, and for
soundness its error covers the protocol. A program decides both, here at a few sizes.

**A statement tells the field.** The claim names the type of a number, so an instance that is sound
over the integers modulo the prime of the text is sound and complete over no other field, whatever
the relation and the bound are (`elsewhere`, of a table).

Every goal that the text states of a scheme is published, of one instance and the prover of its
record (`table`, `tree`, `circuitAt`, `circuit`).
-/

namespace QuodSchemesTests.SumCheck.Published

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes
open QuodSchemes.SumCheck
open QuodSchemes.SumCheck.Published
open QuodLibrary.Arithmetic hiding meaning
open QuodSchemes.SumCheck.Author (extension outputs)

/-- An element of the field. -/
abbrev field : GroundTy := .primitive key% "field"

/-- The residues of the prime of the text. -/
abbrev Number : Type := ZMod Primes.p25519

/-- The layers of gates of a circuit, from the inputs up. A layer has `2 ^ w` gates, and a gate has
a kind and two places, each of `w` coordinates. -/
abbrev layered (w n : Nat) : GroundTy := .sequence n fun _ => .sequence (2 ^ w) fun _ =>
  .tuple [field, .sequence w fun _ => field, .sequence w fun _ => field]

/-- The layers in a claim. -/
abbrev Layered (w n : Nat) : Type :=
  Fin n → Fin (2 ^ w) → Number × (Fin w → Number) × (Fin w → Number) × Unit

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

section

variable (w n : Nat) (made : (CircuitAt.scheme.made [w, n] catalogue provers).isSome = true)

/-- **The value of a circuit's outputs at a point is sound.** A claim is a circuit of `n` layers of
`2 ^ w` gates with its inputs, a point and a number. If the number is not the value of the extension
of its outputs at the point, a player with so many queries is accepted with at most this chance. -/
example (covered : OverLine.covers CircuitAt.scheme [w, n] (3 / Primes.p25519)
      CircuitAt.goals[0].error = true) :
    ((CircuitAt.scheme.made [w, n] catalogue provers).get made).1.Sound catalogue
      (Arithmetic.carrier Number)
      (.tuple [layered w n, .sequence (2 ^ w) fun _ => field, .sequence w fun _ => field, field])
      (.tuple [])
      (fun (claim : Layered w n × (Fin (2 ^ w) → Number) × (Fin w → Number) × Number × Unit) _ =>
        extension w (outputs w n claim.1 claim.2.1) claim.2.2.1 = claim.2.2.2.1)
      fun budget => (budget key% "line.queries" + (n * (2 * w + 2) : Nat)) *
        ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((3 : Nat) / (Primes.p25519 : Nat))) :=
  CircuitAt.sound w n made covered

/-- **It is complete** with the prover of its record, with no error. -/
example : ((CircuitAt.scheme.made [w, n] catalogue provers).get made).1.Complete catalogue
      ((CircuitAt.scheme.made [w, n] catalogue provers).get made).2 (Arithmetic.carrier Number)
      (.tuple [layered w n, .sequence (2 ^ w) fun _ => field, .sequence w fun _ => field, field])
      (.tuple [])
      (fun (claim : Layered w n × (Fin (2 ^ w) → Number) × (Fin w → Number) × Number × Unit) _ =>
        extension w (outputs w n claim.1 claim.2.1) claim.2.2.1 = claim.2.2.2.1) fun _ => 0 :=
  CircuitAt.complete w n made

end

section

variable (w n : Nat) (made : (Circuit.scheme.made [w, n] catalogue provers).isSome = true)

/-- **The outputs of a circuit are sound.** A claim is a circuit with its inputs and `2 ^ w`
numbers. If these are not all outputs of the circuit, a player with so many queries is accepted with
at most this chance. -/
example (covered : OverLine.covers Circuit.scheme [w, n] ((w + 3 : Nat) / Primes.p25519)
      Circuit.goals[0].error = true) :
    ((Circuit.scheme.made [w, n] catalogue provers).get made).1.Sound catalogue
      (Arithmetic.carrier Number)
      (.tuple [layered w n, .sequence (2 ^ w) fun _ => field, .sequence (2 ^ w) fun _ => field])
      (.tuple [])
      (fun (claim : Layered w n × (Fin (2 ^ w) → Number) × (Fin (2 ^ w) → Number) × Unit) _ =>
        outputs w n claim.1 claim.2.1 = claim.2.2.1)
      fun budget => (budget key% "line.queries" + (1 + n * (2 * w + 2) : Nat)) *
        (((2 ^ 256 + 1) ^ (w + 1) : Nat) / (2 ^ (256 * (w + 1)) : Nat) *
          ((w + 3 : Nat) / (Primes.p25519 : Nat))) :=
  Circuit.sound w n made covered

/-- **It is complete** with the prover of its record, with no error. -/
example : ((Circuit.scheme.made [w, n] catalogue provers).get made).1.Complete catalogue
      ((Circuit.scheme.made [w, n] catalogue provers).get made).2 (Arithmetic.carrier Number)
      (.tuple [layered w n, .sequence (2 ^ w) fun _ => field, .sequence (2 ^ w) fun _ => field])
      (.tuple [])
      (fun (claim : Layered w n × (Fin (2 ^ w) → Number) × (Fin (2 ^ w) → Number) × Unit) _ =>
        outputs w n claim.1 claim.2.1 = claim.2.2.1) fun _ => 0 :=
  Circuit.complete w n made

end

/-! ## The field that a statement tells -/

section

variable (d n : Nat) (made : (Table.scheme.made [d, n] catalogue provers).isSome = true)
  (covered : OverLine.covers Table.scheme [d, n] (d / Primes.p25519) Table.goals[0].error = true)
include covered

/-- **Where a statement takes the type of a number for another it does not hold**, at any witness,
any relation and any bound, nor does one of completeness, with any prover. -/
theorem elsewhere {others : Carriers} (apart : others key% "field" ≠ Number) {witness : GroundTy}
    (relation : Relates others
      (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => field, field]) witness)
    (bound : Budget → ENNReal) :
    ¬ ((Table.scheme.made [d, n] catalogue provers).get made).1.Sound catalogue others _ witness
        relation bound ∧
      ∀ prover, ¬ ((Table.scheme.made [d, n] catalogue provers).get made).1.Complete catalogue
        prover others _ witness relation bound := by
  obtain ⟨_, _, runs, _, ⟨here, -⟩, -⟩ := (Table.sound d n made covered).bounded
  refine ⟨fun holds => ?_, fun prover holds => ?_⟩
  · obtain ⟨-, _, ⟨there, -⟩, -⟩ := holds.at_meant runs.meant
    exact apart (here.symm.of_both there.symm).2.1.symm
  · obtain ⟨-, -, _, ⟨there, -⟩, -⟩ := holds.at_meant runs.meant
    exact apart (here.symm.of_both there.symm).2.1.symm

/-- As the same statement over the integers modulo another number. -/
example {other : Nat} (apart : other ≠ Primes.p25519) (bound : Budget → ENNReal) :
    ¬ ((Table.scheme.made [d, n] catalogue provers).get made).1.Sound catalogue
      (Arithmetic.carrier (ZMod other))
      (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => field, field]) (.tuple [])
      (fun (claim : (Fin (2 ^ n) → Fin d → ZMod other) × ZMod other × Unit) _ =>
        claim.2.1 = ∑ row, ∏ column, claim.1 row column) bound := by
  refine (elsewhere d n made covered (others := Arithmetic.carrier (ZMod other))
    (fun same => apart ?_) _ _).1
  have card : Nat.card (ZMod other) = Nat.card Number := congrArg Nat.card same
  rwa [Nat.card_zmod, Nat.card_zmod] at card

/-- **What a statement takes another primitive type for says nothing**: it holds at every reading
that gives the type of a number these residues. -/
example {others : Carriers} (same : Number = others key% "field") :
    let agree : AgreeOn (Arithmetic.carrier Number) others
        (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => field, field]) :=
      ⟨fun _ _ => same, same, trivial⟩
    ((Table.scheme.made [d, n] catalogue provers).get made).1.Sound catalogue others _ (.tuple [])
      (fun stated _ =>
        let claim : (Fin (2 ^ n) → Fin d → Number) × Number × Unit := cast agree.el_eq.symm stated
        claim.2.1 = ∑ row, ∏ column, claim.1 row column)
      fun budget => (budget key% "line.queries" + n) *
        ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * (d / (Primes.p25519 : Nat))) :=
  (Table.sound d n made covered).at_types ⟨fun _ _ => same, same, trivial⟩ trivial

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

/-- **Every goal that the text states of `CircuitAt` is published** of its instance and prover. -/
theorem circuitAt (w n : Nat)
    (made : (CircuitAt.scheme.made [w, n] catalogue provers).isSome = true)
    (covered : OverLine.covers CircuitAt.scheme [w, n] (3 / Primes.p25519)
      CircuitAt.goals[0].error = true) :
    ∀ goal ∈ CircuitAt.goals, GoalPublished catalogue
      ((CircuitAt.scheme.made [w, n] catalogue provers).get made).1
      ((CircuitAt.scheme.made [w, n] catalogue provers).get made).2 CircuitAt.relation goal :=
  List.forall_mem_cons.mpr ⟨CircuitAt.sound_goal w n made covered _,
    List.forall_mem_singleton.mpr (CircuitAt.complete_goal w n made)⟩

/-- **Every goal that the text states of `Circuit` is published** of its instance and prover. -/
theorem circuit (w n : Nat) (made : (Circuit.scheme.made [w, n] catalogue provers).isSome = true)
    (covered : OverLine.covers Circuit.scheme [w, n] ((w + 3 : Nat) / Primes.p25519)
      Circuit.goals[0].error = true) :
    ∀ goal ∈ Circuit.goals, GoalPublished catalogue
      ((Circuit.scheme.made [w, n] catalogue provers).get made).1
      ((Circuit.scheme.made [w, n] catalogue provers).get made).2 Circuit.relation goal :=
  List.forall_mem_cons.mpr ⟨Circuit.sound_goal w n made covered _,
    List.forall_mem_singleton.mpr (Circuit.complete_goal w n made)⟩

/-! ## At sizes -/

/-- A table with no column, one with one row, and one with eight rows of three columns. -/
example := table 0 1 (by decide +kernel) (by decide +kernel)
example := table 2 0 (by decide +kernel) (by decide +kernel)
example := table 3 3 (by decide +kernel) (by decide +kernel)

/-- One input, and eight. -/
example := tree 0 (by decide +kernel) (by decide +kernel)
example := tree 3 (by decide +kernel) (by decide +kernel)

/-- A circuit with one input and no layer, one with two layers of four gates, and one with three
layers of two. -/
example := circuitAt 0 0 (by decide +kernel) (by decide +kernel)
example := circuitAt 2 2 (by decide +kernel) (by decide +kernel)
example := circuitAt 1 3 (by decide +kernel) (by decide +kernel)
example := circuit 0 0 (by decide +kernel) (by decide +kernel)
example := circuit 2 2 (by decide +kernel) (by decide +kernel)
example := circuit 1 3 (by decide +kernel) (by decide +kernel)

/-- The error of the goal of `Table` covers as many elements of the field at each coin as the table
has columns, and no element more. That of `Tree` covers three, and not four. -/
example : OverLine.covers Table.scheme [3, 3] (3 / Primes.p25519) Table.goals[0].error = true ∧
    OverLine.covers Table.scheme [3, 3] (4 / Primes.p25519) Table.goals[0].error = false ∧
    OverLine.covers Tree.scheme [2] (3 / Primes.p25519) Tree.goals[0].error = true ∧
    OverLine.covers Tree.scheme [2] (4 / Primes.p25519) Tree.goals[0].error = false := by
  decide +kernel

/-- That of `CircuitAt` covers three at each coin, and not four. That of `Circuit` covers three more
than a place has coordinates, and not four more. -/
example : OverLine.covers CircuitAt.scheme [2, 2] (3 / Primes.p25519) CircuitAt.goals[0].error =
      true ∧
    OverLine.covers CircuitAt.scheme [2, 2] (4 / Primes.p25519) CircuitAt.goals[0].error = false ∧
    OverLine.covers Circuit.scheme [2, 2] ((2 + 3 : Nat) / Primes.p25519) Circuit.goals[0].error =
      true ∧
    OverLine.covers Circuit.scheme [2, 2] ((2 + 4 : Nat) / Primes.p25519) Circuit.goals[0].error =
      false := by
  decide +kernel

end QuodSchemesTests.SumCheck.Published
