module

public import Quod.Description.Hears
public import Quod.Description.Linked
public import Quod.Datum.Ground

/-!
# The demand of coins of a hearer

A fold of the hearer (`Hears.demands`): how many coins of which type the public verifier draws
in each maximal run of coins, at the naturals of a run, with no program and no hearing. A run
is closed by what the hearer hears; a call continues the run that is open, since a child's
first coin is drawn where its parent's are and the child hears in the parent's place; a branch
is read at each of its arms and the arms are joined, each count at its most of the arms'; a
loop is read at each of its rounds, at the naturals of the round. So the demand is a bound of
every path of the hearer at those naturals: on each path, each run has at most `each` coins of
a type and at most `widest` coins, and there are at most `runs` runs. It is exact on a hearer
with no branch.

The fold is none where the hearer does not stand at the naturals: a loop bound or a natural of
a call out of scope, a protocol slot with no linked child, a child with no hearer. Its hearing
rejects there.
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

/-- The demand of coins of a hearer so far. -/
structure Demand where
  /-- The coins of the run still open: drawn since the hearer last heard. -/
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

/-- The value of a size at naturals in a loop's indices; none where it is out of scope. -/
def Size.at? (naturals indices : List Nat) (size : Size) : Option Nat :=
  if size.wellScoped naturals.length indices.length then some (size.eval naturals indices)
  else none

/-- What a linked child's hearer does to the demand, at its naturals (the instance's, then the
description's own); none where it does not stand at them. -/
abbrev ChildDemand := List Nat → Demand → Option Demand

/-- Where the demand of a hearer is read: its naturals, its families at the naturals of its
instance, and the demand of each linked child's hearer, in the order of the protocol slots. -/
structure DemandPlace where
  naturals : List Nat
  families : List (List Nat → GroundTy)
  children : List ChildDemand

mutual

/-- The demand after a step of a hearer. -/
def Hears.demandOne (place : DemandPlace) : Hears → List Nat → Demand → Option Demand
  | .hear _, _, demand => some demand.close
  | .hearHandle _ _, _, demand => some demand.close
  | .draw type, indices, demand =>
    some (demand.draw (type.eval place.naturals place.families indices))
  | .branch _ _ arms, indices, demand => Hears.demandArms place arms indices demand
  | .loop bound body, indices, demand => do
    let count ← Size.at? place.naturals indices bound
    (List.range count).foldlM (init := demand) fun before round =>
      Hears.demands place body (round :: (count - round - 1) :: indices) before
  | .call protocol naturals _ _ _, indices, demand => do
    let child ← place.children[protocol]?
    let sizes ← naturals.mapM (Size.at? place.naturals indices)
    child sizes demand

/-- The demand after steps in order. -/
def Hears.demands (place : DemandPlace) : List Hears → List Nat → Demand → Option Demand
  | [], _, demand => some demand
  | step :: rest, indices, demand => do
    let after ← Hears.demandOne place step indices demand
    Hears.demands place rest indices after

/-- The demand after a branch: each arm read from the same demand, and the arms joined. A
branch with no arm rejects, and draws nothing more. -/
def Hears.demandArms (place : DemandPlace) :
    List (List Hears) → List Nat → Demand → Option Demand
  | [], _, demand => some demand
  | [arm], indices, demand => Hears.demands place arm indices demand
  | arm :: rest, indices, demand => do
    let first ← Hears.demands place arm indices demand
    let others ← Hears.demandArms place rest indices demand
    pure (first.join others)

end

/-! ## The demand of a linked description -/

mutual

/-- What the hearer of a linked description does to the demand, at its naturals (the
instance's, then the description's own), where each call is read at the linked child's
hearer. None where the description has no hearer. -/
def linkedDemand : ResolvedDescription → ChildDemand
  | .mk d n families _ _ _ protocols => fun given demand =>
    let own := given.take n
    let place : DemandPlace :=
      ⟨given.drop n, families.map (Ty.family own [] []), linkedDemands own protocols⟩
    match d.hearer with
    | .ok steps => Hears.demands place steps [] demand
    | .error _ => none

/-- The demand of the linked children's hearers, each with its leading naturals at the
naturals of the instance that links it. -/
def linkedDemands (own : List Nat) :
    List (ResolvedDescription × List Size) → List ChildDemand
  | [] => []
  | (child, leading) :: rest =>
    (fun given demand => do
      let sizes ← leading.mapM (Size.at? own [])
      linkedDemand child (sizes ++ given) demand) ::
      linkedDemands own rest

end

/-- **The demand of coins** of the public verifier of a linked description at its naturals:
the fold of its hearer from no coin, with the last run closed. -/
def ResolvedDescription.demand (root : ResolvedDescription) (naturals : List Nat) :
    Option Demand :=
  (linkedDemand root naturals ⟨[], [], 0, 0⟩).map Demand.close

end

end Quod.Datum
