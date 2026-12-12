module

import Demonstrandum.Semantics.Spec.Cost
import Quod.Datum.Check.Code
import QuodTests.Description.Thread

/-!
The cost of code in hand: of checked code first, the programs and the decision of the Schnorr
description and the loop of halvings, and then of bodies that are written for the cost alone,
one for each thing that the cost has to get right. Those bodies have no types worth reading:
the cost reads none.
-/

namespace DemonstrandumTests.Semantics.Cost

open Demonstrandum Quod.Datum
open QuodTests.Description.Thread (iterate halve tables check proverProgram verifierProgram
  schnorrDecision)

/-! ## Checked code -/

/-- A program or a decision of the Schnorr description in hand: its one slot is the check. -/
def linked (code : Def) : Resolved := .mk code 0 [] [] [(.mk check 0 [] [] [] [], [])] []

example : [proverProgram, verifierProgram, schnorrDecision].all (linked · |>.checked QuodTests.Description.Thread.vocabulary) = true := by
  decide +kernel

/-- How many of each operation of a list. -/
def operations (code : Resolved) (naturals : List Nat) (keys : List OperationDecl) : List Nat :=
  keys.map fun declaration => cost code naturals (.operation declaration.key)

/-- How many calls of each function of a list. -/
def functions (code : Resolved) (naturals : List Nat) (keys : List Key) : List Nat :=
  keys.map fun key => cost code naturals (.function key)

-- The verifier draws one coin and hears two messages; the prover says two messages, hears
-- one coin and samples once. Neither performs an operation of the other.
example : operations (linked verifierProgram) [0, 1]
    [Core.coin, Core.receive, Core.send, Core.getCoin, Core.sample] = [1, 2, 0, 0, 0] := by
  decide +kernel
example : operations (linked proverProgram) [0, 1]
    [Core.coin, Core.receive, Core.send, Core.getCoin, Core.sample] = [0, 0, 2, 1, 1] := by
  decide +kernel
-- The decision is the check, which is called: two exponentiations, a product and an
-- equality. The prover exponentiates once, for its commitment, and answers with a product
-- and a sum.
example : functions (linked schnorrDecision) [0, 1]
    [key% "group.exp", key% "group.mul", key% "group.eq", key% "field.add", key% "field.mul"] =
      [2, 1, 1, 0, 0] := by decide +kernel
example : functions (linked proverProgram) [0, 1]
    [key% "group.exp", key% "group.mul", key% "group.eq", key% "field.add", key% "field.mul"] =
      [1, 0, 0, 1, 1] := by decide +kernel

/-- The loop of halvings: its step is the slot, called once a round. -/
def halving : Resolved := .mk iterate 0 [tables] [] [(.mk halve 0 [] [] [] [], [])] []

example : halving.checked halve.vocabulary = true := by decide +kernel
-- As many folds as rounds: the step is called once a round, and the table that it halves is
-- the one of the rounds left.
example : functions halving [2] [key% "table.fold"] = [2] := by decide +kernel
example : functions halving [3] [key% "table.fold"] = [3] := by decide +kernel

/-! ## Bodies for the cost alone -/

def unit : Ty := .tuple []

/-- A definition of statements, with nothing else. -/
def of (statements : List Statement) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [], unit, ⟨[], []⟩⟩
  body := .mk statements 0

/-- Statements in hand, with what fills their slots and their packages. -/
def hand (statements : List Statement) (slots : List (Resolved × List Size) := [])
    (packages : List (ResolvedPackage × List Size) := []) (naturals : Nat := 0) : Resolved :=
  .mk (of statements) naturals [] [] slots packages

/-- An operation performed, at static naturals. -/
def performs (operation : OperationDecl) (naturals : List Size := []) : Statement :=
  .op unit operation.key ⟨naturals, []⟩ []

/-- Statements in each round of a loop. -/
def rounds (bound : Size) (statements : List Statement) : Statement :=
  .loop unit bound unit 0 [] unit (.mk statements 0)

/-- How many of an operation. -/
def count (code : Resolved) (naturals : List Nat) (operation : OperationDecl) : Nat :=
  cost code naturals (.operation operation.key)

-- Statements in order are summed, and a loop counts each round.
example : count (hand [performs Core.send, rounds (.parameter 0) [performs Core.send]]) [5]
    Core.send = 6 := by decide
-- A bound that names the round of the loop around it is counted as written: in round `i`
-- of four, `i` rounds, the rounds done before it; and with `j` rounds after it, `j` rounds.
example : count (hand [rounds (.parameter 0) [rounds (.index 0) [performs Core.send]]]) [4]
    Core.send = 0 + 1 + 2 + 3 := by decide
example : count (hand [rounds (.parameter 0) [rounds (.index 1) [performs Core.send]]]) [4]
    Core.send = 3 + 2 + 1 + 0 := by decide
-- A search counts every round that it may make.
example : count (hand [.search unit (.literal 5) unit 0 [] unit (.mk [performs Core.sample] 0)])
    [] Core.sample = 5 := by decide
-- A branch counts, of each operation, the most in one arm: no arm performs both counts.
def branching : Resolved :=
  hand [.branch unit .boolean 0
    [.mk [performs Core.send, performs Core.sample, performs Core.sample] 0,
     .mk [performs Core.send, performs Core.send, performs Core.send] 0]]
example : (count branching [] Core.send, count branching [] Core.sample) = (3, 2) := by decide
-- A static natural of an operation that is out of scope ends the run with a fault: nothing is
-- counted for the operation. A size has a value wherever it is in scope, so a size out of
-- scope is the one natural with no value.
example : count (hand [performs Core.send, performs Core.send [.index 0]]) []
    Core.send = 1 := by decide
-- So does a bound out of scope: the run ends before the first round, and no round is counted.
-- The bound names a round where there is none, and as a number it would be one.
example : count (hand [performs Core.send,
    rounds ((Size.index 0).add (.literal 1)) [performs Core.send]]) [] Core.send = 1 := by decide
example : count (hand [.search unit ((Size.index 0).add (.literal 1)) unit 0 [] unit
    (.mk [performs Core.sample] 0)]) [] Core.sample = 0 := by decide

/-- What fills a slot: at its first natural, that many coins heard. -/
def hearer : Resolved := hand [rounds (.parameter 0) [performs Core.getCoin]]

-- A filler is counted at its leading naturals, written over the instance's own, and then at
-- the naturals of the call: under `j`, at twice `j`.
example : count (hand [.call unit 0 [] []] [(hearer, [.mul (.literal 2) (.parameter 0)])] []
    1) [3] Core.getCoin = 6 := by decide
example : count (hand [.call unit 0 [.parameter 0] []] [(hearer, [])]) [4] Core.getCoin = 4 := by
  decide

/-- A package in hand that provides operations by bodies, with one natural. -/
def providing (operations : List (OperationDecl × List Statement)) : ResolvedPackage :=
  .mk { vocabulary := ⟨[], [], [], []⟩, families := [], interfaces := [], slots := [],
        packages := [], naturals := 1, parameters := [], state := unit, uses := ⟨[], []⟩,
        operations := operations.map fun entry => (entry.1.key, .mk entry.2 0) } 0 [] [] [] []

/-- The hearing of a coin answered by a sample. -/
def sampling : ResolvedPackage := providing [(Core.getCoin, [performs Core.sample])]

/-- A private send answered by public ones: as many as the receiver's address, which is the
operation's second natural and follows the package's. -/
def publishing : ResolvedPackage :=
  providing [(Core.sendTo, [rounds (.parameter 2) [performs Core.send]])]

/-- The hearing of a coin answered by a private send to the address 3. -/
def forwarding : ResolvedPackage :=
  providing [(Core.getCoin, [performs Core.sendTo [.literal 0, .literal 3]])]

/-- Statements under the package at a position, at one natural. -/
def under (package : Nat) (statements : List Statement) : Statement :=
  .run unit (.mk statements 0) package [.literal 0] [] 0

/-- How many of each of the four operations. -/
def counts (code : Resolved) : List Nat :=
  operations code [] [Core.getCoin, Core.sample, Core.sendTo, Core.send]

-- Under a package, an operation that it provides is not performed outside: it costs what
-- its body costs. An operation that it does not provide is counted as it is.
example : counts (hand [under 0 [performs Core.getCoin, performs Core.getCoin, performs Core.send]]
    [] [(sampling, [])]) = [0, 2, 0, 1] := by decide
-- Outside the body that runs under it, the package answers nothing.
example : counts (hand [performs Core.getCoin, under 0 [performs Core.getCoin]]
    [] [(sampling, [])]) = [1, 1, 0, 0] := by decide
-- Code that is called under a package is counted under it: the callee hears three coins,
-- and under the caller's package it samples three times.
example : counts (hand [under 0 [.call unit 0 [.literal 3] []]] [(hearer, [])] [(sampling, [])]) =
    [0, 3, 0, 0] := by decide
example : counts (hand [.call unit 0 [.literal 3] []] [(hearer, [])] [(sampling, [])]) =
    [3, 0, 0, 0] := by decide
-- The body of an operation is counted at the operation's static naturals: a private send to
-- the address 4 is four public ones, and to the address 2 two.
example : counts (hand [under 0 [performs Core.sendTo [.literal 1, .literal 4],
    performs Core.sendTo [.literal 1, .literal 2]]] [] [(publishing, [])]) = [0, 0, 0, 6] := by
  decide
-- What the body of an operation performs is counted where its package is installed. With
-- the forwarding package inside the publishing one, a coin heard is a private send, which
-- the outer package answers: three public sends.
example : counts (hand [under 1 [under 0 [performs Core.getCoin]]]
    [] [(forwarding, []), (publishing, [])]) = [0, 0, 0, 3] := by decide
-- With the publishing package inside, the forwarding one's private send is performed
-- outside it, and is one private send.
example : counts (hand [under 0 [under 1 [performs Core.getCoin]]]
    [] [(forwarding, []), (publishing, [])]) = [0, 0, 1, 0] := by decide

end DemonstrandumTests.Semantics.Cost
