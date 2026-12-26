module

public import Quod.Description.Check
public import Quod.Frontend.State

/-!
# Who computes

An expression of a definition and one of a protocol are elaborated by one function. What differs is
where a computed value goes: a statement of the definition, or a step of the protocol by the role
that computes, or by everyone. A `Site` says which.

**A name says who holds it.** Everyone computes on what everyone holds, and a role on what it
holds. What reads a value that is not held is refused at the name.

A role chooses a value in code alone. So a choice in a protocol, and a check that is written in
place, are lifted to a definition. Its parameters are the values that it reads, in the order in
which they were bound, and its static naturals are those of the protocol and then, for each loop
around from the outermost, the rounds done and the rounds left.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- Where an expression stands in a protocol. -/
structure Frame where
  /-- The signature of the protocol, with records of the roles that allow every step. The
  records of the description are what the steps then are. -/
  signature : DescriptionSignature
  roles : List Key
  /-- Who computes: a role, or everyone. -/
  who : Option Nat := none
  /-- The holders that have no port of the protocol, each with the level of the empty tuple that
  it starts with. -/
  portless : List (Option Nat × Nat) := []

/-- What an expression is computed in: the declarations around, the number of static parameters
of the item, and in a protocol who computes. -/
structure Site where
  environment : Environment
  naturals : Nat
  frame : Option Frame := none

/-! ## Who holds a value -/

/-- Who holds what a role computes, or everyone. -/
def holdersOf : Option Nat → Holders
  | none => .everyone
  | some role => .roles [role]

/-- Who holds what a name stands for. -/
def holding (binding : Binding) : Elab Holders := do
  match binding.role with
  | some role => return .roles [role]
  | none => return (← get).holders.getD (← placeOf binding.level) .everyone

/-- Whoever computes here holds what a name stands for. -/
def Site.mayRead (site : Site) (position : Position) (binding : Binding) : Elab Unit := do
  match site.frame with
  | none => return ()
  | some frame =>
    if !(← holding binding).covers (holdersOf frame.who) then
      reject position (if frame.who.isNone then .notPublic else .notHeld)

/-- The site of a role, or of everyone. In a definition there is one site. -/
def Site.of (site : Site) (who : Option Nat) : Site :=
  { site with frame := site.frame.map fun frame => { frame with who } }

/-- The site of whoever holds what a name stands for. -/
def Site.holder (site : Site) (position : Position) (binding : Binding) : Elab Site := do
  match site.frame, ← holding binding with
  | some _, .roles [role] => return site.of (some role)
  | some _, .roles _ => reject position .twoHolders
  | _, _ => return site.of none

/-! ## Steps -/

/-- The description that a step is checked in: the slots and the called protocols so far. -/
def State.description (state : State) (site : Site) (signature : DescriptionSignature) :
    Description where
  vocabulary := site.environment.vocabulary
  families := []
  interfaces := []
  slots := state.slots.map (·.2)
  packages := []
  signature := signature
  protocols := state.protocols.map (·.code.signature)
  body := .mk [] []

/-- The values in scope with who holds each. -/
def State.bounds (state : State) : List Bound :=
  List.zipWith (fun type holders => ⟨holders, type⟩) state.context state.holders

/-- One more step, checked where it stands: the level of the first value that it binds. -/
def Site.step (site : Site) (frame : Frame) (position : Position) (step : Step) : Elab Nat := do
  let state ← get
  match Joint.checkStep (state.description site frame.signature) .everyone state.indices step
      state.bounds with
  | .error why => reject position (.check why)
  | .ok node =>
    let level := state.context.length
    let binds : List Bound := node.binds
    set { state with
      context := binds.map Bound.type ++ state.context
      holders := binds.map Bound.holders ++ state.holders
      steps := step :: state.steps
      wires := state.wires ++ LayoutNode.wire node }
    return level

/-- Say that what the last step bound is an entry of the transcript. -/
def hear (level : Nat) : Elab Unit :=
  modify fun state => { state with heard := (level, state.wires.length - 1) :: state.heard }

/-- Say that a role does something alone. -/
def owns (role : Nat) (keys : List OperationKey) : Elab Unit :=
  modify fun state => { state with own := joined state.own (keys.map (role, ·)) }

/-- Say that a role says or draws something. -/
def speaks (role : Nat) (keys : List OperationKey) : Elab Unit :=
  modify fun state => { state with says := joined state.says (keys.map (role, ·)) }

/-- What a statement asks. -/
def Statement.askedIn (slots : List (Called × Signature)) : Statement → List OperationKey
  | .op _ key _ _ => [key]
  | .call _ slot _ _ => ((slots[slot]?).map (·.2.interface.keys)).getD []
  | _ => []

/-- One more value, computed by a statement of a definition or by a step of a protocol. -/
def Site.make (site : Site) (position : Position) (statement : Statement) : Elab Nat := do
  let keys := Statement.askedIn (← get).slots statement
  match site.frame with
  | none =>
    asks keys
    Frontend.make site.environment site.naturals position statement
  | some frame =>
    let act (action : Action) : Elab Nat := do
      match frame.who with
      | some role => owns role keys; site.step frame position (.own role action)
      | none =>
        if !keys.isEmpty then reject position .actor
        site.step frame position (.shared action)
    match statement, frame.who with
    | .compute type value, _ => act (.compute type value)
    | .call type slot naturals arguments, _ => act (.call type slot naturals arguments)
    | .op type key statics arguments, some role =>
      owns role keys
      site.step frame position (.perform role type key statics arguments)
    | _, _ => reject position .actor

/-! ## Lifting -/

/-- What the item of a sequence at an index stands for, where a loop around reads the sequence at
its index. -/
def State.roundItem? (state : State) (sequence index : Exp) : Option (Name × Binding) :=
  match sequence, index with
  | .use name [] none, .use place [] none =>
    (state.items.find? fun entry => entry.1 = name.key && entry.2.1 = place.key).map
      fun entry => (name, entry.2.2)
  | _, _ => none

mutual

/-- The names of values that an expression reads, with what each stands for. -/
def State.reads (state : State) : Exp → List (Name × Binding)
  | .use name [] none =>
    if (state.scope.find? name.key).isSome then []
    else match state.names.find? (·.1 = name.key) with
      | some (_, binding) => [(name, binding)]
      | none => []
  | .item whole _ place =>
    match state.roundItem? whole place with
    | some found => [found]
    | none => state.reads whole ++ state.reads place
  | .use _ _ (some arguments) => state.readsOf arguments
  | .group _ inner | .part inner _ _ | .negation _ inner => state.reads inner
  | .tuple _ parts | .list _ parts => state.readsOf parts
  | .binary _ _ left right => state.reads left ++ state.reads right
  | .choose _ condition yes no => state.reads condition ++ state.reads yes ++ state.reads no
  | .number _ _ | .truth _ _ | .string _ _ | .use _ _ none | .sequence _ _ _
  | .family _ _ _ _ => []

/-- The same for expressions in order. -/
def State.readsOf (state : State) : List Exp → List (Name × Binding)
  | [] => []
  | first :: rest => state.reads first ++ state.readsOf rest

end

/-- A public natural of a protocol of `naturals` static naturals, as a static natural of a
definition that is lifted out of `indices` of them. -/
def closedIndex (naturals indices depth : Nat) : Nat :=
  if depth % 2 = 0 then naturals + (indices - 2 - depth) else naturals + (indices - depth)

/-- A type over the static naturals of a lifted definition. -/
def closedType (naturals indices : Nat) (type : Ty) : Ty :=
  type.replace .parameter (fun depth => .parameter (closedIndex naturals indices depth)) 0

/-- A size over the static naturals of a lifted definition. -/
def closedSize (naturals indices : Nat) (size : Size) : Size :=
  size.replace .parameter (fun depth => .parameter (closedIndex naturals indices depth)) 0

/-- The static naturals in scope as those of a lifted definition. -/
def Scope.closed (naturals indices : Nat) (scope : Scope) : Scope where
  naturals := scope.naturals.map fun entry =>
    { entry with
      size := closedSize naturals indices entry.size
      value := match entry.value with
        | .index depth => .parameter (closedIndex naturals indices depth)
        | other => other }
  rounds := scope.rounds.map fun round =>
    { index := match round.index with
        | .index depth => .parameter (closedIndex naturals indices depth)
        | other => other
      left := closedSize naturals indices round.left
      bound := closedSize naturals indices round.bound }
  taken := scope.taken

/-- The static arguments at which a lifted definition is called. -/
def closedArguments (naturals indices : Nat) : List Size :=
  (List.range naturals).map Size.parameter ++
    (List.range indices).map fun place =>
      .index (if place % 2 = 0 then indices - 2 - place else indices - place)

/-- A slot at the end of the slots, for a definition that has no name. -/
def newSlot (code : Def) (calls : List Key) : Elab Nat := do
  let state ← get
  set { state with slots := state.slots ++ [(Called.made code calls, code.signature)] }
  return state.slots.length

/-- Lift what `run` computes, which reads the values of the expressions, to a definition: its slot,
the static arguments and the levels of the arguments at which it is called, and its result. -/
def Site.lift (site : Site) (position : Position) (expressions : List Exp)
    (run : Site → Elab Nat) : Elab (Nat × List Size × List Nat × Ty) := do
  let state ← get
  let found := state.readsOf expressions
  for (name, binding) in found do
    site.mayRead name.position binding
    read name.key
  let levels := (List.range state.context.length).filter fun level =>
    found.any (·.2.level = level)
  let inside (binding : Binding) : Option Binding :=
    (levels.idxOf? binding.level).map fun level => ⟨level, binding.path, none⟩
  let types := (← typesAt levels).map (closedType site.naturals state.indices)
  let naturals := site.naturals + state.indices
  let start : State := {
    scope := state.scope.closed site.naturals state.indices
    context := types.reverse
    names := state.names.filterMap fun (key, binding) => (inside binding).map ((key, ·))
    reserved := state.names.map (·.1) ++ state.reserved
    items := state.items.filterMap fun (name, index, binding) =>
      (inside binding).map ((name, index, ·)) }
  let body : Elab (Nat × Ty) := do
    let level ← run { site with naturals, frame := none }
    let type ← typeAt level
    leave start
    return (level, type)
  match body.run start with
  | .error refusal => fun _ => .error refusal
  | .ok ((level, type), last) =>
    let some calls := calledNames (last.slots.map (·.1))
      | reject position (.check (.type "what is called"))
    let slot ← newSlot (last.code site.environment.vocabulary
      ⟨naturals, types, type, ⟨last.asked, []⟩⟩ level) calls
    let sizes := closedArguments site.naturals state.indices
    return (slot, sizes, levels, type.instantiate sizes [])

/-- What `run` computes, which reads the values of an expression: in a protocol, by a call of a
definition that it is lifted to. -/
def Site.inCode (site : Site) (expression : Exp) (run : Site → Elab Nat) : Elab Nat := do
  match site.frame with
  | none => run site
  | some _ =>
    let (slot, sizes, levels, type) ← site.lift expression.position [expression] run
    site.make expression.position (.call type slot sizes (← placesOf levels))

end

end Quod.Frontend
