module

public import Quod.Description.Tally

/-!
# The demand of coins of the public verifiers

A tally of the public verifiers (`demandTally`, by the fold of `Quod.Description.Tally`): how many
coins of which type they draw in each maximal run of coins, at the naturals of a run, with no
program and no hearing. A run is closed by what the verifiers hear; a call continues the run that
is open, since a child's first coin is drawn where its parent's are and the child hears in the
parent's place; a branch is read at each of its arms and the arms are joined, each count at its
most of the arms'; a public computation and a told check draw nothing. So the demand is a bound of
every path of the verifiers at those naturals: on each path, each run has at most `each` coins of
a type and at most `widest` coins, and there are at most `runs` runs. It is exact on a view with
no branch.

The demand is none where the verifiers of the description or of one that it links do not only hear
(`ResolvedDescription.passive`), and where the fold is none, since the tally refuses nothing.
-/

namespace Quod.Datum

@[expose] public section

/-- How many coins of each ground type: each type once, with its count. -/
abbrev CoinCount := List (GroundTy × Nat)

/-- One coin more of a type. -/
def CoinCount.add (type : GroundTy) : CoinCount → CoinCount
  | [] => [(type, 1)]
  | (other, count) :: rest =>
    if other.same type then (other, count + 1) :: rest
    else (other, count) :: CoinCount.add type rest

/-- A type at least at a count. -/
def CoinCount.raise (type : GroundTy) (count : Nat) : CoinCount → CoinCount
  | [] => [(type, count)]
  | (other, held) :: rest =>
    if other.same type then (other, max held count) :: rest
    else (other, held) :: CoinCount.raise type count rest

/-- Each count at its most of two. -/
def CoinCount.join (first second : CoinCount) : CoinCount :=
  second.foldl (fun joined (type, count) => joined.raise type count) first

/-- The count of a type. -/
def CoinCount.of (type : GroundTy) : CoinCount → Nat
  | [] => 0
  | (other, count) :: rest => if other.same type then count else CoinCount.of type rest

/-- The number of coins of every type. -/
def CoinCount.total (coins : CoinCount) : Nat :=
  coins.foldl (fun sum (_, count) => sum + count) 0

/-- The demand of coins of the public verifiers so far. -/
structure Demand where
  /-- The coins of the run still open: drawn since the verifiers last heard. -/
  current : CoinCount := []
  /-- For each type, the most coins of it in one run closed so far. -/
  each : CoinCount := []
  /-- The most coins in one run closed so far. -/
  widest : Nat := 0
  /-- The most runs closed so far on one path. -/
  runs : Nat := 0

/-- The open run closed, where it has a coin. -/
def Demand.close (demand : Demand) : Demand :=
  match demand.current with
  | [] => demand
  | current =>
    { current := [], each := demand.each.join current,
      widest := max demand.widest (CoinCount.total current), runs := demand.runs + 1 }

/-- One coin more of a type in the open run. -/
def Demand.draw (type : GroundTy) (demand : Demand) : Demand :=
  { demand with current := demand.current.add type }

/-- The demand after one of two paths: each count at its most of the two. -/
def Demand.join (first second : Demand) : Demand :=
  { current := first.current.join second.current, each := first.each.join second.each,
    widest := max first.widest second.widest, runs := max first.runs second.runs }

/-- **The demand as a tally**: what is heard closes the open run, a coin is one more in it, and a
branch is each count at its most of the arms'. -/
def demandTally : Tally Demand where
  hear _ demand := some demand.close
  draw type demand := some (demand.draw type)
  join first second := some (first.join second)

/-- **The demand of coins** of the public verifiers of a linked description at its naturals, the
instance's and then its own: the fold from no coin, with the last run closed. None where the
verifiers do not only hear. -/
def ResolvedDescription.demand (root : ResolvedDescription) (naturals : List Nat) :
    Option Demand :=
  if root.passive then (root.tally demandTally naturals {}).map Demand.close else none

end

end Quod.Datum
