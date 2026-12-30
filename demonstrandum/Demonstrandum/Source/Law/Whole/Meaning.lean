module

public import Demonstrandum.Source.Law.Whole.Rounds

/-!
# The joint meaning of a typed layout

`meaning` gives each node of a typed layout its whole over one scope, `meaningAll` nodes in turn and
`meaningBlock` a block. No group is in it: it reads what the called protocols are (`Children`) and
the site, and is the same for every group that runs a part of the description.

`Fits` says that two groups stand at a scope: their levels are numbered as binding numbers them, and
each has a level for each joint value.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- A called protocol as its caller meets it: from the claim and what is kept, a hearing to its
packet. -/
abbrev Child (I : Interpretation vocabulary) (Message Kept : Type) :=
  Part I Message (Val I.carrier × Kept) (Val I.carrier × Kept) (Val I.carrier × Kept)

/-- What the called protocols are where a description stands: for a slot and its sizes, the
interaction and which of its roles are its public verifiers. -/
abbrev Children (I : Interpretation vocabulary) (Message Kept : Type) :=
  Nat → List Nat → Option (Child I Message Kept × List Bool)

/-- The results of the roles that are played in the places of all roles, any value elsewhere. -/
def spread {α : Type} (other : α) : List Bool → List α → List α
  | [], _ => []
  | true :: marks, value :: rest => value :: spread other marks rest
  | true :: marks, [] => other :: spread other marks []
  | false :: marks, values => other :: spread other marks values

/-- **A call**: the child's hearing at the claim; the scope after has the results of each role,
the output and the wire; it holds where the child accepts its packet. -/
def Whole.called (child : Child I Message Kept) (played : List Bool) (claimAt : Nat) :
    Whole I Message Kept :=
  fun scope =>
    match scope.1[claimAt]? with
    | none => .reject
    | some claim => (child.hearing (claim, scope.2)).map fun packet =>
      ⟨((spread (.tuple []) played (resultsAt (played.count true) packet.1)).reverse ++
          outputOf packet.1 :: wireOf packet.1 :: scope.1, packet.2),
        ∃ output, child.accepts (claim, scope.2) packet output, [wireOf packet.1]⟩

/-- The positions of what a block yields. -/
def yields : LayoutBlock → List Nat
  | .mk _ results => results

mutual

/-- **The joint meaning of a node** at the public naturals in scope. -/
def meaning (site : Site I Inner Message Kept) (children : Children I Message Kept) :
    LayoutNode → List Nat → Whole I Message Kept
  | .node step _ _ blocks, indices =>
    match step with
    | .shared action => sharedWhole fun scope =>
      (judgedBy I (site.keeping.answers scope.2)
        (actionMeaning site.bench indices scope.1 action)).run.join
    | .send _ type _ =>
      match nodeAt (I := I) site.place.environment.families site.place.naturals indices
        Core.receive.key ⟨[], [type]⟩ with
      | some operation =>
        heardWhole fun kept => site.keeping.hearing kept (nodeHearing site.read operation)
      | none => fun _ => .reject
    | .coin _ type =>
      match nodeAt (I := I) site.place.environment.families site.place.naturals indices
        Core.coin.key ⟨[], [type]⟩ with
      | some operation =>
        heardWhole fun kept => site.keeping.hearing kept (nodeHearing site.read operation)
      | none => fun _ => .reject
    | .tell check naturals arguments => checkWhole fun scope =>
      judgedBy I (site.keeping.answers scope.2)
        (callMeaning site.bench.environment site.bench.naturals indices scope.1 check naturals
          arguments >>= checked) = pure ()
    | .own _ _ => otherWhole (.tuple [])
    | .perform _ _ _ _ _ => otherWhole (.tuple [])
    | .loop bound carried over _ =>
      match blocks, sized site.bench.naturals indices bound with
      | [body], .ok count =>
        Whole.rounds
          (fun round => meaningBlock site children body (round :: (count - round - 1) :: indices))
          count over (fun scope => (valuesAt scope.1 (carried.map (·.initial))).getD [])
          (fun last => (valuesAt last.1 (yields body)).getD [])
      | _, _ => fun _ => .reject
    | .invoke protocol naturals _ claim _ _ _ _ =>
      match naturals.mapM (sized site.bench.naturals indices) with
      | .ok sizes =>
        match children protocol sizes with
        | some (child, played) => Whole.called child played claim
        | none => fun _ => .reject
      | .error _ => fun _ => .reject
    | _ => fun _ => .reject
termination_by structural node => node

/-- The joint meaning of nodes in turn. -/
def meaningAll (site : Site I Inner Message Kept) (children : Children I Message Kept) :
    List LayoutNode → List Nat → Whole I Message Kept
  | [], _ => fun scope => .done ⟨scope, True, []⟩
  | node :: rest, indices =>
    (meaning site children node indices).andThen (meaningAll site children rest indices)
termination_by structural nodes => nodes

/-- The joint meaning of a block. -/
def meaningBlock (site : Site I Inner Message Kept) (children : Children I Message Kept) :
    LayoutBlock → List Nat → Whole I Message Kept
  | .mk nodes _, indices => meaningAll site children nodes indices
termination_by structural block => block

end

/-- The two groups stand at a scope: their levels are numbered as binding numbers them and have
a level for each joint value. -/
def Fits (names reader : GroupLevels) (scope : Scope I Kept) : Prop :=
  Numbered names.levels names.depth ∧ names.levels.length = scope.1.length ∧
    Numbered reader.levels reader.depth ∧ reader.levels.length = scope.1.length

end

end Demonstrandum.Source.Law
