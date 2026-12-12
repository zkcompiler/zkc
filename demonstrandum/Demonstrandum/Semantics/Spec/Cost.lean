module

public import Quod.Datum.Resolved

/-!
# The cost of code

The cost of code in hand is a bound read off the code at naturals, with no interpretation
and no value: for each thing counted, an operation by its key or a call of a function by its
key, the most of it on any path through the code. A loop and a search count each round up to
their bound, a round at its own public natural, so a bound that names an outer round is
counted as written. A branch counts the larger of its arms, thing by thing. So the cost of a
search is that of every round it may make; how many it makes is a fact about its meaning. The
cost cannot be a function of the meaning: two definitions with one meaning may differ in the
work that they do without an operation.

An operation is counted where it is performed, and by what it is answered. Under a package,
an operation that the package provides is not performed outside: it costs what the body of
that operation costs, at the package's naturals and the operation's, and what that body
performs is counted where the package is installed. So the cost of a body is a function of
what performing an operation costs where the body stands, and code that is called under a
package is counted under it.

Where a natural that code gives has no value (a bound, a static argument, a leading natural)
the run ends there, and nothing is counted for the statement.

SKELETON: real. The law that a meaning performs at most what the cost counts is
`Demonstrandum.meaning_within_cost` (`Demonstrandum.Semantics.Spends`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- What a cost counts: an operation, or a call of a primitive function. -/
inductive Counted where
  | operation (key : OperationKey)
  | function (key : Key)
  deriving DecidableEq

/-- A cost: how many of each thing that is counted. -/
abbrev Cost := Counted → Nat

/-- One of a thing, and nothing else. -/
def Cost.one (counted : Counted) : Cost :=
  fun other => if other = counted then 1 else 0

/-- What performing an operation costs where code stands: at the operation's key and its
static naturals. With no package installed it is one of the operation. -/
abbrev Performing := OperationKey → List Nat → Cost

/-- The cost of what fills a slot: where it is called, at the naturals of the call. -/
abbrev SlotCost := Performing → List Nat → Cost

/-- The cost of what fills a package: where it is installed, at the naturals that it is
given, what answering an operation costs; none for an operation that it does not provide. -/
abbrev PackageCost := Performing → List Nat → OperationKey → List Nat → Option Cost

/-- The values of the sizes that code gives, where each is in scope. -/
def sizesAt (naturals indices : List Nat) (written : List Size) : Option (List Nat) :=
  written.mapM fun size =>
    if size.wellScoped naturals.length indices.length then some (size.eval naturals indices)
    else none

/-- The sum of a count over the rounds below a bound. -/
def overRounds (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | bound + 1 => overRounds count bound + count bound

mutual

/-- The cost of a statement where it stands. -/
def costStatement (slots : List SlotCost) (packages : List PackageCost) (naturals : List Nat) :
    Statement → Performing → List Nat → Cost
  | .compute _ (.function key _ _), _, _ => .one (.function key)
  | .compute _ _, _, _ => fun _ => 0
  | .call _ slot written _, performing, indices =>
    match slots[slot]?, sizesAt naturals indices written with
    | some callee, some sizes => callee performing sizes
    | _, _ => fun _ => 0
  | .op _ key statics _, performing, indices =>
    match sizesAt naturals indices statics.naturals with
    | some sizes => performing key sizes
    | none => fun _ => 0
  | .exit _, _, _ => fun _ => 0
  | .branch _ _ _ arms, performing, indices => costArms slots packages naturals arms performing indices
  | .loop _ bound _ _ _ _ body, performing, indices => fun counted =>
    if bound.wellScoped naturals.length indices.length then
      overRounds
        (fun round =>
          costBody slots packages naturals body performing
            (round :: (bound.eval naturals indices - round - 1) :: indices) counted)
        (bound.eval naturals indices)
    else 0
  | .search _ bound _ _ _ _ body, performing, indices => fun counted =>
    if bound.wellScoped naturals.length indices.length then
      overRounds
        (fun round =>
          costBody slots packages naturals body performing
            (round :: (bound.eval naturals indices - round - 1) :: indices) counted)
        (bound.eval naturals indices)
    else 0
  | .run _ body package written _ _, performing, indices =>
    match packages[package]?, sizesAt naturals indices written with
    | some installed, some sizes =>
      costBody slots packages naturals body
        (fun key own => (installed performing sizes key own).getD (performing key own)) indices
    | _, _ => fun _ => 0
termination_by structural statement => statement

/-- The cost of a body where it stands: of its statements, in order. -/
def costBody (slots : List SlotCost) (packages : List PackageCost) (naturals : List Nat) :
    Body → Performing → List Nat → Cost
  | .mk statements _, performing, indices =>
    costStatements slots packages naturals statements performing indices
termination_by structural body => body

/-- The cost of statements in order: the sum. -/
def costStatements (slots : List SlotCost) (packages : List PackageCost) (naturals : List Nat) :
    List Statement → Performing → List Nat → Cost
  | [], _, _ => fun _ => 0
  | statement :: rest, performing, indices => fun counted =>
    costStatement slots packages naturals statement performing indices counted +
      costStatements slots packages naturals rest performing indices counted
termination_by structural statements => statements

/-- The cost of the arms of a branch: of each thing, the most in one arm. -/
def costArms (slots : List SlotCost) (packages : List PackageCost) (naturals : List Nat) :
    List Body → Performing → List Nat → Cost
  | [], _, _ => fun _ => 0
  | arm :: rest, performing, indices => fun counted =>
    max (costBody slots packages naturals arm performing indices counted)
      (costArms slots packages naturals rest performing indices counted)
termination_by structural arms => arms

end

mutual

/-- The cost of code in hand where it is called, at the naturals that it is given: the
instance's own and then the definition's. -/
def costIn : Resolved → SlotCost
  | .mk code naturals _ _ slots packages => fun performing given =>
    costBody (costsOf (given.take naturals) slots) (packageCostsOf (given.take naturals) packages)
      (given.drop naturals) code.body performing []

/-- The cost of a package in hand where it is installed: what the body of an operation that
it provides costs, at the package's naturals and then the operation's. -/
def packageCostIn : ResolvedPackage → PackageCost
  | .mk code naturals _ _ slots packages => fun performing given key own =>
    (code.body? key).map fun body =>
      costBody (costsOf (given.take naturals) slots)
        (packageCostsOf (given.take naturals) packages) (given.drop naturals ++ own) body
        performing []

/-- The costs of what fills the slots of an instance at the naturals `own`: each filler's,
at its leading naturals there and then the naturals of the call. -/
def costsOf (own : List Nat) : List (Resolved × List Size) → List SlotCost
  | [] => []
  | (filler, leading) :: rest =>
    (fun performing given =>
      match sizesAt own [] leading with
      | some sizes => costIn filler performing (sizes ++ given)
      | none => fun _ => 0) :: costsOf own rest

/-- The costs of what fills the packages of an instance at the naturals `own`. -/
def packageCostsOf (own : List Nat) : List (ResolvedPackage × List Size) → List PackageCost
  | [] => []
  | (filler, leading) :: rest =>
    (fun performing given key operation =>
      (sizesAt own [] leading).bind fun sizes =>
        packageCostIn filler performing (sizes ++ given) key operation) ::
      packageCostsOf own rest

end

/-- The cost of code in hand at naturals, with no package installed around it: an operation
that no package under the code answers is one of itself. -/
def cost (code : Resolved) (naturals : List Nat) : Cost :=
  costIn code (fun key _ => .one (.operation key)) naturals

end

end Demonstrandum
