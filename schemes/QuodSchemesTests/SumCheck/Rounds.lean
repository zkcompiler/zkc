module

import Demonstrandum.Source.Round.Means
import QuodSchemes.SumCheck.Datum
import QuodTests.Support.KernelRfl

/-!
# The rounds of sum-check and of the tree of products

Two protocols of the text call no other: `Round`, one round of sum-check, and `Join`, which brings
the two values that end a layer of the tree to one claim. Each is a round that commits to nothing
(`round_isPlain`, `join_isPlain`). So what it puts on the transcript and the types of its claims are
read off its description, and they are stated here at every size, as the text writes them.

What everyone holds of the results of `Round` is the next claim alone: the rows that it returns as
well are the prover's.

A length such as `d + 1` is an equation here and no computation. A size is kept as a sum of products
with their units, and where a natural is free the units do not compute away: in every text the
length `n` is `1 * (n * 1) * 2 ^ 0 + 0`. `Size.value_eq` drops them.
-/

namespace QuodSchemesTests.SumCheck.Rounds

open Demonstrandum.Source Quod.Datum
open QuodSchemes.SumCheck

theorem round_isPlain : Round.isPlain Round.linked = true := by decide +kernel

theorem join_isPlain : Round.isPlain Join.linked = true := by decide +kernel

/-- Sum-check calls its round, and is none. -/
example : Round.isRound SumCheck.linked = false := by decide +kernel

/-- Of what everyone holds at the end, the latest is the nothing that the verifier returns, and the
one before it is the next claim, which is the one result. -/
example : (Round.publicView Round.linked).body.results = [1] := by kernel_rfl

example : (Round.publicView Join.linked).body.results = [1] := by kernel_rfl

/-- An element of the field. -/
abbrev field : GroundTy := .primitive key% "field"

/-- A sequence of elements of the field. -/
abbrev elements (count : Nat) : GroundTy := .sequence count fun _ => field

/-- What a written length is where a natural is free. -/
example (n : Nat) : (Size.parameter 0).eval [n] [] = 1 * (n * 1) * 2 ^ 0 + 0 := by kernel_rfl

/-- A sequence of a written length is one of the length's value in the form that an author
writes. -/
theorem elements_eq (sizes : List Nat) (length : Size) {count : Nat}
    (value : length.value sizes = count) :
    GroundTy.sequence (length.eval sizes []) (fun _ => field) = elements count := by
  rw [← value, Size.value_eq]

variable (d i m : Nat)

/-- **The wire of a round of sum-check**: the coefficients of a polynomial of degree at most `d`,
and a coin. -/
theorem round_wire :
    Round.wire Round.linked [d, i, m] = [.said (elements (d + 1)), .drawn field] := by
  rw [← elements_eq [d, i, m] (.add (.parameter 0) (.literal 1)) (Nat.add_comm 1 d)]
  kernel_rfl

/-- Its claim is about a point of `i` coordinates and a value there, -/
theorem round_claim : Round.claimType Round.linked [d, i, m] = .tuple [elements i, field] := by
  rw [← elements_eq (count := i) [d, i, m] (.parameter 1) rfl]
  kernel_rfl

/-- and the next one about a point with a coordinate more. -/
theorem round_output :
    Round.outputType Round.linked [d, i, m] = .tuple [elements (i + 1), field] := by
  rw [← elements_eq [d, i, m] (.add (.parameter 1) (.literal 1)) (Nat.add_comm 1 i)]
  kernel_rfl

/-- **The wire of the end of a layer**: the two values that are left, and a coin. -/
theorem join_wire : Round.wire Join.linked [i] = [.said field, .said field, .drawn field] := by
  kernel_rfl

/-- Its claim has the point of the layer, and the one at which sum-check ends with its value. -/
theorem join_claim :
    Round.claimType Join.linked [i] = .tuple [elements i, .tuple [elements i, field]] := by
  rw [← elements_eq (count := i) [i] (.parameter 0) rfl]
  kernel_rfl

/-- The next one is about the next layer, whose point has a coordinate more. -/
theorem join_output :
    Round.outputType Join.linked [i] = .tuple [elements (i + 1), field] := by
  rw [← elements_eq [i] (.add (.parameter 0) (.literal 1)) (Nat.add_comm 1 i)]
  kernel_rfl

end QuodSchemesTests.SumCheck.Rounds
