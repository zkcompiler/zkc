module

import QuodLibrary.Transport.Unit
import QuodSchemes.SumCheck.Records
import QuodSchemes.SumCheck.SpokenRules

/-!
# The functions of the text of sum-check

The functions of the text are functions on sequences without their lengths. Here they are computed
at small tables of integers and at a circuit of two gates, and each decision accepts at one wire and
rejects at another. A prover that says another polynomial, or a claim that is another number, does
not pass.

A function of the text is no other's typed code, and a decision is no other protocol's. Which
protocols are rounds is of the text too, and so is what a round gives.

What is said of the text holds wherever the arithmetic of a ring is. Three of these facts are read
at the unit of the arithmetic alone, over any ring: what the relation of a scheme says, what a round
gives, and what a step of it computes.
-/

namespace QuodSchemesTests.SumCheck.Functions

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
open QuodLibrary.Arithmetic hiding meaning
open QuodSchemes.SumCheck QuodSchemes.SumCheckRules

/-! ## Values -/

/-- The items of a list, and zero past its end. -/
def items (values : List Int) (place : Nat) : Int := values.getD place 0

/-- The polynomial `3 + 4 x + 5 x ^ 2`: its value at two, and the sum of its values at zero and at
one. -/
example : value 2 (items [3, 4, 5]) 2 = 31 ∧ ends 2 (items [3, 4, 5]) = 15 := by decide

/-- A table of one column with the values 1, 2, 3 and 4 in its rows. -/
def table (row _ : Nat) : Int := items [1, 2, 3, 4] row

/-- Its sum, and its extension at two corners and on the line through two of them. The first number
of a point is that of the last bit of a row. -/
example : total 1 4 table = 10 ∧ product 1 2 table (items [1, 0]) = 2 ∧
    product 1 2 table (items [0, 1]) = 3 ∧ product 1 2 table (items [2, 0]) = 3 := by decide

/-- A round at the claim that the sum is 15, with the coin two: the next claim is the value there,
and at the claim 16 the round rejects. -/
example : (Round.decision 2 0 1 (items [], 15, ()) (items [3, 4, 5], 2, ())).map (·.2.1) = some 31 ∧
    (Round.decision 2 0 1 (items [], 16, ()) (items [3, 4, 5], 2, ())).map (·.2.1) = none := by
  decide

/-- The coins of two rounds come to the point in their order. -/
example : ((Round.decision 2 1 1 (items [7], 15, ()) (items [3, 4, 5], 2, ())).map
    fun out => (out.1 0, out.1 1)) = some (7, 2) := by decide

/-- The messages and the coins of two rounds, of polynomials of degree one. -/
def rounds (first second : List Int) (round : Nat) : ((Nat → Int) × Int × Unit) × Unit :=
  ((items (if round = 0 then first else second), items [2, 3] round, ()), ())

/-- Whether the sum of the table is accepted at them. -/
def accepted (sum : Int) (first second : List Int) : Bool :=
  (Sum.decision 1 2 (table, sum, ()) ((rounds first second, ()), ())).isSome

/-- The messages of an honest prover are `4 + 2 x` and, at the coin two, `3 + 2 x`. With another sum
the first round rejects, with another first message the second does, and where both rounds pass the
last check does. -/
example : accepted 10 [4, 2] [3, 2] = true ∧ accepted 11 [4, 2] [3, 2] = false ∧
    accepted 10 [3, 4] [3, 2] = false ∧ accepted 10 [3, 4] [3, 5] = false := by decide

/-! ## Who passes -/

/-- The rows of the table in pairs, as the prover holds them in the first round. -/
def pairs (row half column : Nat) : Int := table (row * 2 + half) column

/-- The first message of the prover is `4 + 2 x`. -/
example : summed 1 2 pairs 0 = 4 ∧ summed 1 2 pairs 1 = 2 := by decide

/-- So its first round passes at the sum of the table, and the next claim is the value of the
message, whatever the coin is. -/
example : Round.Passes (F := Int) 1 0 2 (Fin.elim0, 10, ()) pairs
    fun next _ => next.2.1 = value 1 (summed 1 2 pairs) (next.1 0) :=
  ⟨by decide, fun _ => rfl⟩

/-- It does not pass at another sum, whatever is asked of what comes after. -/
example (after : (Fin 1 → Int) × Int × Unit → (Nat → Nat → Int) → Prop) :
    ¬ Round.Passes (F := Int) 1 0 2 (Fin.elim0, 11, ()) pairs after :=
  fun passes => absurd passes.1 (by decide)

/-! ## A circuit -/

/-- Two gates that read the values at the places zero and one: the first adds them, and the second
multiplies them. -/
def gates (gate : Nat) : Int × (Nat → Int) × (Nat → Int) × Unit :=
  (items [0, 1] gate, items [0], items [1], ())

/-- The first two values of a layer. -/
def two (values : Nat → Int) : Int × Int := (values 0, values 1)

/-- Of three and four the gates compute seven and twelve, and a second layer of them nineteen and
84. -/
example : two (computed 1 gates (items [3, 4])) = (7, 12) ∧
    two (through 1 2 (fun _ => gates) (items [3, 4])) = (19, 84) := by decide

/-- The prover has the values below each layer, those below the outputs first. -/
example : two (below 1 2 (fun _ => gates) (items [3, 4]) 0) = (7, 12) ∧
    two (below 1 2 (fun _ => gates) (items [3, 4]) 1) = (3, 4) := by decide

/-- The sum of twice the seven and five times the twelve is that of the table which the prover makes
for the layer. -/
example : weighed 2 (items [2, 5]) (items [7, 12]) = 74 ∧
    total 3 8 (wires 1 gates (items [2, 5]) (items [3, 4])) = 74 := by decide

/-- In the last point of its sum-check the places of the two inputs come first, and then the kind.
The extension of three and four is five at two, and six at three. -/
example : inputs_at 1 (items [2, 3, 5]) 0 0 = 2 ∧ inputs_at 1 (items [2, 3, 5]) 1 0 = 3 ∧
    evaluate 1 (items [3, 4]) (items [2]) = 5 ∧ evaluate 1 (items [3, 4]) (items [3]) = 6 := by
  decide

/-- From these two values the verifier computes the product of the table at the point, and from
another value it computes another number. -/
example : product 3 3 (wires 1 gates (items [2, 5]) (items [3, 4])) (items [2, 3, 5]) = 14994 ∧
    closed 1 gates (items [2, 5]) (items [2, 3, 5]) (items [5, 6]) = 14994 ∧
    closed 1 gates (items [2, 5]) (items [2, 3, 5]) (items [5, 7]) ≠ 14994 := by decide

/-- So it takes the two values, and at the coin seven the next claim is `5 + 7 * 6`. It rejects
another value. -/
example :
    (Below.decision 1 (gates, items [2, 5], (items [2, 3, 5], 14994, ()), ())
      (items [5, 6], 7, ())).map (·.2.1) = some 47 ∧
    (Below.decision 1 (gates, items [2, 5], (items [2, 3, 5], 14994, ()), ())
      (items [5, 7], 7, ())).map (·.2.1) = none := by decide

/-- Where a circuit has no layer, its outputs are the inputs, and no message is said. At the place
two their value is five, and the verifier rejects six. -/
example :
    (OutputAt.decision 1 0 (fun _ => gates, items [3, 4], items [2], 5, ()) default).isSome = true ∧
    (OutputAt.decision 1 0 (fun _ => gates, items [3, 4], items [2], 6, ()) default).isSome =
      false := by decide

/-- Two lists are compared as far as is said. -/
example : agree 2 (items [1, 2]) (items [1, 2, 3]) = true ∧
    agree 3 (items [1, 2]) (items [1, 2, 3]) = false := by decide

/-- The coins of a place come in their order. -/
example : ((Pick.decision 1 (items [7]) (2, ())).map fun out => (out 0, out 1)) = some (7, 2) := by
  decide

/-! ## Which code they are -/

/-- Two functions of the same types are not one another's code. -/
example : value.typed.is value.linked = true ∧ value.typed.is ends.linked = false ∧
    Adds.typed.is Multiplies.linked = false := by decide +kernel

/-- Nor are the decisions of two rounds. -/
example : Round.judged.decides Arithmetic.vocabulary Round.linked = true ∧
    Round.judged.decides Arithmetic.vocabulary Join.linked = false ∧
    Join.judged.decides Arithmetic.vocabulary Round.linked = false := by
  decide +kernel

/-! ## The rounds -/

/-- The four protocols that call no other are rounds that commit to nothing, and one that calls a
round is none. -/
example : [Round.linked, Join.linked, Below.linked, Pick.linked].all Source.Round.isPlain = true ∧
    [SumCheck.linked, Sum.linked, Layer.linked, Product.linked, Gates.linked, OutputAt.linked,
      Output.linked].any Source.Round.isRound = false := by decide +kernel

/-- Of what everyone holds at the end of a round, the latest is the nothing that the verifier
returns, and the one before it is the next claim, which is the one result. -/
example : [Round.linked, Join.linked, Below.linked, Pick.linked].map
    (fun round => (Source.Round.publicView round).body.results) = [[1], [1], [1], [1]] := by
  decide +kernel

/-! ## At the arithmetic alone -/

section

variable (F : Type) [Ring F] [DecidableEq F] (inverses : Inverses F) (presented : Presented F)

/-- What the unit means alone. -/
abbrev alone : Interpretation (PlacedUnit.vocabulary [] [placed F inverses presented]) :=
  interpretation F inverses presented

/-- The relation of `Table` holds just where the table has the claimed sum. -/
example (d n : Nat) (table : Fin (2 ^ n) → Fin d → F) (sum : F) :
    relates (alone F inverses presented) Table.relation [d, n]
        [encode (alone F inverses presented).carrier (Table.claim d n) (table, sum, ()),
          .tuple []] ↔ total d (2 ^ n) (nth fun row => nth (table row)) = sum :=
  (Table.relates (alone F inverses presented) d n (table, sum, ()) ()).trans decide_eq_true_iff

/-- A round rejects where the values of its message do not add to the claimed one. -/
example {At : Demonstrandum.OracleLabel → Type}
    (behind : Source.Round.Behind (alone F inverses presented) At) (d i m : Nat)
    (point : Fin i → F) (sum : F) (message : Fin (d + 1) → F) (coin : F)
    (other : ends d (nth message) ≠ sum) :
    givesAt behind (Round.claimType d i m) (Round.wireType d i m) (Round.outputType d i m)
      (point, sum, ()) (message, coin, ()) = none :=
  (Round.gives (alone F inverses presented) behind d i m _ _).trans
    (congrArg (Option.map _) (ite_eq_right (mt of_decide_eq_true other)))

/-- At its place 7 a round computes the value of the message at the coin. -/
example (d i m : Nat) (message : Fin (d + 1) → F) (coin : F)
    {held : List (Val (alone F inverses presented).carrier)}
    (values : valuesAt held [4, 3] =
      some [.sequence (Array.ofFn fun j => .primitive key% "field" (message j)),
        .primitive key% "field" coin]) :
    actionMeaning (benchOf (alone F inverses presented) Round.linked [d, i, m]) [] held
        (.call (.primitive key% "field") 2 [.parameter 0] [4, 3]) =
      pure (.primitive key% "field" (value d (nth message) coin : F)) :=
  Round.step7 (alone F inverses presented) d i m message coin values

/-- The text needs the arithmetic: in the vocabulary of a line alone its protocols are not in the
class that the laws are of. -/
example : Supported Arithmetic.vocabulary Sum.linked ∧
    ¬ Supported (Transport.vocabulary 64 1) Sum.linked := by decide +kernel

end

end QuodSchemesTests.SumCheck.Functions
