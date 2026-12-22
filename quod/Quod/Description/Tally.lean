module

public import Quod.Description.Hearer
public import Quod.Datum.Ground

/-!
# A fold of what the public verifiers hear and draw

A tally (`Quod.Datum.Tally`) keeps something of the values that the public verifiers of a
description hear and of the coins that they draw, step by step, at the naturals of a run and with
no program and no hearing. What is kept is the tally's own; the walk over the view is one for
every tally (`Quod.Datum.ResolvedDescription.tally`). A loop is read at each of its rounds, a call
at the linked child, in the parent's place, and a branch at each arm, whose tallies the tally
joins; a public computation and a told check keep what was kept. The demand of coins that
admission reads is one such tally (`Quod.Description.Demand`), and so are the bounds of the
hearing (`Demonstrandum.Source.Tally.Bounds`).

The fold is none where the tally refuses a type or a join, and at these places:

- a step that says a value or a handle, sends or passes one in private, or receives one in
  private; a coin of a role outside the group; and an action or an operation of the group's own;
- a natural of a heard handle, a bound of a loop, a natural of a call or a leading natural of a
  linked child that is out of scope;
- a call in public of a slot that is not filled or whose filler may perform an operation;
- a call of a child that is not linked, or of which the group does not play exactly the public
  verifiers;
- naturals that are not as many as the instance's and the description's, and a description that
  gives the public verifiers no view.

It does not judge whether the group only hears: a witness of a public verifier, and a branch of
the group's roles alone, are walked. `Quod.Datum.ResolvedDescription.passive` refuses both.

What a tally says of the hearing of a description is one theorem, in
`Demonstrandum.Source.Tally.Tells`.
-/

namespace Quod.Datum

@[expose] public section

/-- What a fold of a view keeps: of a value heard at a type, of a coin drawn of a type, and of
two paths of a branch. None is a refusal. -/
structure Tally (S : Type) where
  hear : GroundTy → S → Option S
  draw : GroundTy → S → Option S
  join : S → S → Option S

/-- A linked child: its public verifiers, and its tally at its naturals. -/
structure ChildTally (S : Type) where
  verifiers : List Nat
  tally : List Nat → S → Option S

/-- Where a view is read: the naturals, the families at the instance's naturals, the public
verifiers, whether what fills each slot performs nothing, and the linked children. -/
structure TallyPlace (S : Type) where
  naturals : List Nat
  families : List (List Nat → GroundTy)
  group : List Nat
  quiet : List Bool
  children : List (ChildTally S)

variable {S : Type} (t : Tally S)

mutual

/-- The tally after a local step. -/
def Local.tally (place : TallyPlace S) : Local → List Nat → S → Option S
  | .hear type, indices, s => t.hear (type.eval place.naturals place.families indices) s
  | .hearHandle kind statics, indices, s => do
    let sizes ← statics.naturals.mapM (Size.at? place.naturals indices)
    t.hear (.handle kind sizes
      (statics.families.map (·.eval place.naturals place.families indices))) s
  | .draw type, indices, s => t.draw (type.eval place.naturals place.families indices) s
  | .shared (.compute _ _), _, s => some s
  | .shared (.call _ slot _ _), _, s => if place.quiet[slot]? = some true then some s else none
  | .check _ _ _, _, s => some s
  | .branch _ _ _ _ arms, indices, s => LocalBlock.tallyArms place arms indices s
  | .loop bound _ _ (.mk body _), indices, s => do
    let count ← Size.at? place.naturals indices bound
    (List.range count).foldlM (init := s) fun before round =>
      Local.tallies place body (round :: (count - round - 1) :: indices) before
  | .invoke protocol naturals players _ _ _ _ _ _, indices, s => do
    let child ← place.children[protocol]?
    let sizes ← naturals.mapM (Size.at? place.naturals indices)
    if groupBelow place.group players = child.verifiers then child.tally sizes s else none
  | .given _, _, _ | .say _ _, _, _ | .sayHandle _ _ _, _, _ | .sendTo _ _ _ _, _, _
  | .receiveFrom _ _ _, _, _ | .pass _, _, _ | .own _, _, _ | .perform _ _ _ _, _, _ => none

/-- The tally after local steps in order. -/
def Local.tallies (place : TallyPlace S) : List Local → List Nat → S → Option S
  | [], _, s => some s
  | step :: rest, indices, s => do
    let after ← step.tally place indices s
    Local.tallies place rest indices after

/-- The tally after a branch: each arm from the same tally, and the arms joined. -/
def LocalBlock.tallyArms (place : TallyPlace S) : List LocalBlock → List Nat → S → Option S
  | [], _, s => some s
  | [.mk arm _], indices, s => Local.tallies place arm indices s
  | .mk arm _ :: rest, indices, s => do
    let first ← Local.tallies place arm indices s
    let others ← LocalBlock.tallyArms place rest indices s
    t.join first others

end

mutual

/-- **The tally of a linked description** at its naturals, the instance's and then its own. -/
def ResolvedDescription.tally : ResolvedDescription → List Nat → S → Option S
  | .mk d n families _ slots _ protocols => fun given s =>
    if n ≤ given.length ∧ (given.drop n).length = d.signature.naturals then
      match d.view d.signature.verifiers with
      | .ok view => Local.tallies t
          ⟨given.drop n, families.map (Ty.family (given.take n) [] []), d.signature.verifiers,
            slots.map (·.1.signature.interface.keys.isEmpty),
            childTallies (given.take n) protocols⟩ view.body.steps [] s
      | .error _ => none
    else none

/-- The tallies of the linked children, each with its leading naturals at the instance's. -/
def childTallies (own : List Nat) : List (ResolvedDescription × List Size) → List (ChildTally S)
  | [] => []
  | (child, leading) :: rest =>
    ⟨child.source.signature.verifiers, fun given s => do
      let sizes ← leading.mapM (Size.at? own [])
      child.tally (sizes ++ given) s⟩ :: childTallies own rest

end

/-- The tally of a description at the view of its public verifiers. -/
theorem ResolvedDescription.tally_of_view {d : Description} {n : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)} {view : View}
    (viewed : d.view d.signature.verifiers = .ok view) {given : List Nat}
    (fits : n ≤ given.length ∧ (given.drop n).length = d.signature.naturals) (s : S) :
    (ResolvedDescription.mk d n families interfaces slots packages protocols).tally t given s =
      Local.tallies t
        ⟨given.drop n, families.map (Ty.family (given.take n) [] []), d.signature.verifiers,
          slots.map (·.1.signature.interface.keys.isEmpty), childTallies t (given.take n) protocols⟩
        view.body.steps [] s := by
  rw [ResolvedDescription.tally]
  simp only [fits, viewed, and_self, ↓reduceIte]

end

end Quod.Datum
