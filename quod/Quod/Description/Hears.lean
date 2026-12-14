module

public import Quod.Description.Code

/-!
# The public hearer

The live public verifier is passive: it hears what the roles outside say and draws its coins,
and every public computation, told check and query is the decision's. Its steps are a
`Hears`, the erasure of the verifier group's view (`View.erase`): a heard value, a handle heard,
a coin drawn, a branch among everyone on a value that the hearer holds, a loop, and a call of a
child's hearer. Every step of a hearer binds one value, its entry on the public transcript, so
the transcript of a block is the tuple of what its steps bind.

The erasure refuses what a hearer cannot do: a step of the verifier's own, a value that the
verifier says or sends in private, a coin of a role outside, a branch of the verifier's roles
alone, a branch on a value that the hearer does not hold, and a call where the roles of the
verifier do not play exactly the child's verifier. A value that the verifier computes, and every
result of a branch, a loop or a call but the transcript, is the decision's: the hearer does not
hold it. A call names the child's claim where the hearer holds it; where it does not, the call
is admitted only for a child whose hearer does not read its claim (`Hears.readsClaim`), which is
checked where the child is linked.

The hearer's code (`Hears.code`) is a fold of the hearer: a receive, a coin or a receive of a
kind for each heard or drawn value, the branch of the hearer's code at each branch, and a loop
with no state at each loop. It is given the claim where the hearer reads it, and gives the
transcript.
-/

namespace Quod.Datum

@[expose] public section

/-- A hearer: what the public verifier of a description does live, in its own positions. Each
step binds one value, its entry on the public transcript. In an arm of a branch on a variant
the payload is bound first; a loop's body is heard at each round from the values before the
loop. -/
inductive Hears where
  /-- A value that a role outside says in public. -/
  | hear (type : Ty)
  /-- The handle of an oracle message that a role outside sends. -/
  | hearHandle (kind : Key) (statics : StaticArgs)
  /-- A public coin of the verifier. -/
  | draw (type : Ty)
  /-- A branch among everyone on a value that the hearer holds; binds the case of the arm
  taken, with the arm's transcript. -/
  | branch (form : BranchForm) (subject : Nat) (arms : List (List Hears))
  /-- A loop of `bound` rounds; binds the sequence of the rounds' transcripts. -/
  | loop (bound : Size) (body : List Hears)
  /-- The hearer of a child at naturals and players, at the claim where the hearer holds it;
  binds the child's transcript, of type `transcript`. -/
  | call (protocol : Nat) (naturals : List Size) (players : List Nat) (claim : Option Nat)
      (transcript : Ty)

mutual

/-- The type of the value that a step of a hearer binds: its entry on the transcript. -/
def Hears.entry : Hears → Ty
  | .hear type => type
  | .hearHandle kind statics => .handle kind statics.naturals statics.families
  | .draw type => type
  | .branch _ _ arms => .variant (Hears.transcripts arms)
  | .loop bound body => .sequence (.tuple (Hears.entries body)) bound
  | .call _ _ _ _ transcript => transcript

/-- The entries of steps, in order. -/
def Hears.entries : List Hears → List Ty
  | [] => []
  | step :: rest => step.entry :: Hears.entries rest

/-- The transcript types of arms. -/
def Hears.transcripts : List (List Hears) → List Ty
  | [] => []
  | arm :: rest => .tuple (Hears.entries arm) :: Hears.transcripts rest

end

/-- The transcript type of a hearer: the tuple of its entries. -/
def Hears.transcript (steps : List Hears) : Ty :=
  .tuple (Hears.entries steps)

mutual

/-- Whether a step reads the value at a position of the values before it. -/
def Hears.readsAt (position : Nat) : Hears → Bool
  | .branch form subject arms =>
    subject == position || Hears.readsArms (position + form.binds) arms
  | .loop _ body => Hears.reads position body
  | .call _ _ _ claim _ => claim == some position
  | .hear _ | .hearHandle _ _ | .draw _ => false
termination_by structural step => step

/-- Whether steps read the value at a position of the values before them. -/
def Hears.reads (position : Nat) : List Hears → Bool
  | [] => false
  | step :: rest => step.readsAt position || Hears.reads (position + 1) rest
termination_by structural steps => steps

/-- Whether an arm reads the value at a position of the values before the branch. -/
def Hears.readsArms (position : Nat) : List (List Hears) → Bool
  | [] => false
  | arm :: rest => Hears.reads position arm || Hears.readsArms position rest
termination_by structural arms => arms

end

/-- **What the erasure exports**: whether a hearer reads its claim, the value before its
steps. A call of a child at a claim that the caller's hearer does not hold is admitted only
where the child's hearer does not. -/
def Hears.readsClaim (steps : List Hears) : Bool :=
  Hears.reads 0 steps

mutual

/-- The calls of a step, each with whether it gives the child's hearer its claim, in order, in
the arms and the bodies of loops too. -/
def Hears.callsOf : Hears → List (Nat × Bool)
  | .branch _ _ arms => Hears.armCalls arms
  | .loop _ body => Hears.calls body
  | .call protocol _ _ claim _ => [(protocol, claim.isSome)]
  | .hear _ | .hearHandle _ _ | .draw _ => []
termination_by structural step => step

/-- The calls of steps, in order. -/
def Hears.calls : List Hears → List (Nat × Bool)
  | [] => []
  | step :: rest => step.callsOf ++ Hears.calls rest
termination_by structural steps => steps

/-- The calls of the arms of a branch, in order. -/
def Hears.armCalls : List (List Hears) → List (Nat × Bool)
  | [] => []
  | arm :: rest => Hears.calls arm ++ Hears.armCalls rest
termination_by structural arms => arms

end

/-- Whether every call of a hearer at a protocol slot gives the child its claim. A child that
some call does not give its claim is heard without it, so its hearer must not read it. -/
def Hears.claimedAt (calls : List (Nat × Bool)) (slot : Nat) : Bool :=
  calls.all fun (called, claimed) => called != slot || claimed

/-! ## The erasure -/

/-- Where the hearer finds each value of a local description, the latest first: its position
among the hearer's values, or none for a value that the hearer does not hold. -/
abbrev Renaming := List (Option Nat)

/-- After a value of the local description that the hearer holds: it is the hearer's latest. -/
def Renaming.held (names : Renaming) : Renaming :=
  some 0 :: names.map (·.map (· + 1))

/-- After a value of the local description that the hearer does not hold. -/
def Renaming.computed (names : Renaming) : Renaming :=
  none :: names

/-- After a value of the hearer that is no value of the local description. -/
def Renaming.shift (names : Renaming) : Renaming :=
  names.map (·.map (· + 1))

/-- Why a view has no hearer. -/
def Hears.refusal (what : String) : CheckError :=
  .role what

mutual

/-- The erasure of a local step of the public verifier, where the hearer finds the values
before it at a renaming: the hearer's step, if the step is one, and the renaming after it. The
signatures of the protocol slots say who the child's verifier is. -/
def Local.eraseStep (protocols : List DescriptionSignature) :
    Renaming → Local → Except CheckError (List Hears × Renaming)
  | names, .hear type => pure ([.hear type], names.held)
  | names, .draw type => pure ([.draw type], names.held)
  | names, .hearHandle kind statics => pure ([.hearHandle kind statics], names.held)
  | _, .given _ => throw (Hears.refusal "a coin of a role outside the verifier")
  | _, .say _ _ => throw (Hears.refusal "a value that the verifier says")
  | _, .sayHandle _ _ _ => throw (Hears.refusal "a value that the verifier says")
  | _, .sendTo _ _ _ _ => throw (Hears.refusal "a private send of the verifier")
  | _, .receiveFrom _ _ _ => throw (Hears.refusal "a private send to the verifier")
  | _, .pass _ => throw (Hears.refusal "a private send of the verifier")
  | _, .own _ => throw (Hears.refusal "a step of the verifier's own")
  | _, .perform _ _ _ _ => throw (Hears.refusal "a step of the verifier's own")
  | names, .shared _ => pure ([], names.computed)
  | names, .check _ _ _ => pure ([], names)
  | names, .branch form subject amongEveryone results arms =>
    if amongEveryone then
      match (names[subject]?).join with
      | some held => do
        let payload := if form.binds = 1 then names.held else names
        let arms ← LocalBlock.eraseArms protocols payload arms
        pure ([.branch form held arms], List.replicate results.length none ++ names.shift)
      | none => throw (Hears.refusal "a branch on a value that the hearer does not hold")
    else throw (Hears.refusal "a branch of the verifier's roles alone")
  | names, .loop bound carried over (.mk body _) => do
    let body ← Local.eraseFrom protocols
      (List.replicate (carried.length + over.length) none ++ names) body
    pure ([.loop bound body], Renaming.held (List.replicate carried.length none ++ names))
  | names, .invoke protocol naturals players claim _ played _ transcript results =>
    match protocols[protocol]? with
    | some callee =>
      if ((played.zipIdx.filter (·.1)).map (·.2)) == callee.verifiers then
        pure ([.call protocol naturals players (names[claim]?).join transcript],
          List.replicate results.length none ++ Renaming.computed names.held)
      else throw (Hears.refusal "a call where the verifier does not play the child's verifier")
    | none => throw (.scope "called description")
termination_by structural _ step => step

/-- The erasure of local steps in order, each at the renaming after the steps before it. -/
def Local.eraseFrom (protocols : List DescriptionSignature) :
    Renaming → List Local → Except CheckError (List Hears)
  | _, [] => pure []
  | names, step :: rest => do
    let (first, after) ← Local.eraseStep protocols names step
    let others ← Local.eraseFrom protocols after rest
    pure (first ++ others)
termination_by structural _ steps => steps

/-- The erasures of the arms of a branch, each at the same renaming. -/
def LocalBlock.eraseArms (protocols : List DescriptionSignature) :
    Renaming → List LocalBlock → Except CheckError (List (List Hears))
  | _, [] => pure []
  | names, .mk steps _ :: rest => do
    let first ← Local.eraseFrom protocols names steps
    let others ← LocalBlock.eraseArms protocols names rest
    pure (first :: others)
termination_by structural _ blocks => blocks

end

/-- **The erasure** of the public verifier's view: its hearer, or the refusal of what a hearer
cannot do. The hearer holds the claim and none of the verifier's witnesses. -/
def View.erase (protocols : List DescriptionSignature) (view : View) :
    Except CheckError (List Hears) :=
  Local.eraseFrom protocols (List.replicate (view.start.length - 1) none ++ [some 0])
    view.body.steps

/-- The hearer of a description: the erasure of the view of its public verifier, from its
layout; the refusal of typing, or of what a hearer cannot do. -/
def Description.hearer (description : Description) : Except CheckError (List Hears) := do
  let layout ← description.layout
  match layout.view description.signature.verifiers with
  | .ok view => view.erase description.protocols
  | .error refusal => throw refusal.refusal

/-! ## The hearer's code -/

/-- Where the hearer's code stands: for each value of the hearer, the latest first, the level
of the code's value that it is (none for the claim where the code is not given it); the number
of the code's values; the levels of the entries of the block so far, the latest first; and the
calls so far, each with whether it gives the child its claim. -/
structure HearerScope where
  context : List (Option Nat)
  depth : Nat
  wire : List Nat := []
  sites : Array (CallSite × Bool) := #[]

/-- The position of the code's value at a level. -/
def HearerScope.at (scope : HearerScope) (level : Nat) : Nat :=
  scope.depth - 1 - level

/-- The position in the code of a value of the hearer. -/
def HearerScope.position (scope : HearerScope) (position : Nat) : Except ProjectError Nat :=
  match scope.context[position]? with
  | some (some level) => pure (scope.at level)
  | _ => throw (.notHeld position)

/-- After a statement whose value is the hearer's next entry. -/
def HearerScope.entry (scope : HearerScope) : HearerScope :=
  { scope with
    context := some scope.depth :: scope.context
    depth := scope.depth + 1
    wire := scope.depth :: scope.wire }

/-- After a statement whose value is no value of the hearer. -/
def HearerScope.extra (scope : HearerScope) : HearerScope :=
  { scope with depth := scope.depth + 1 }

/-- After a value of the hearer that the code binds but that is no entry of the block. -/
def HearerScope.bind (scope : HearerScope) : HearerScope :=
  { scope with context := some scope.depth :: scope.context, depth := scope.depth + 1 }

/-- The positions of the entries of the block, in order. -/
def HearerScope.wirePositions (scope : HearerScope) : List Nat :=
  scope.wire.reverse.map scope.at

mutual

/-- The statements of a step of the hearer's code. `base` is the slot of the first call. -/
def Hears.statements (base : Nat) : Hears → HearerScope →
    Except ProjectError (List Statement × HearerScope)
  | .hear type, scope => pure ([.op type Core.receive.key ⟨[], [type]⟩ []], scope.entry)
  | .hearHandle kind statics, scope =>
    pure ([.op (.handle kind statics.naturals statics.families) (.ofKind kind .receive)
      statics []], scope.entry)
  | .draw type, scope => pure ([.op type Core.coin.key ⟨[], [type]⟩ []], scope.entry)
  | .branch form subject arms, scope => do
    let cases : Ty := .variant (Hears.transcripts arms)
    let selected ← scope.position subject
    let (bodies, sites) ← Hears.armStatements base cases form.binds 0 arms scope
    pure ([.branch cases form selected bodies], { scope.entry with sites })
  | .loop bound body, scope => do
    let round : Ty := .tuple (Hears.entries body)
    let unit := scope.extra
    let inner := { unit.extra with wire := [] }
    let (statements, last) ← Hears.blockStatements base body inner
    let closing : List Statement :=
      [.compute round (.tuple last.wirePositions),
       .compute (.tuple [Core.unit, round]) (.tuple [last.at unit.depth + 1, 0])]
    let looped := { unit.extra with sites := last.sites }
    pure ([.compute Core.unit (.tuple []),
      .loop (.tuple [Core.unit, .sequence round bound]) bound Core.unit 0 [] round
        (.mk (statements ++ closing) 0),
      .compute (.sequence round bound) (.project 0 1)], looped.entry)
  | .call protocol naturals players claim transcript, scope => do
    let given ← match claim with
      | some position => (fun found => [found]) <$> scope.position position
      | none => pure []
    let site : CallSite := ⟨protocol, naturals, players⟩
    pure ([.call transcript (base + scope.sites.size) naturals given],
      { scope.entry with sites := scope.sites.push (site, claim.isSome) })

/-- The statements of steps of the hearer's code. -/
def Hears.blockStatements (base : Nat) : List Hears → HearerScope →
    Except ProjectError (List Statement × HearerScope)
  | [], scope => pure ([], scope)
  | step :: rest, scope => do
    let (first, middle) ← Hears.statements base step scope
    let (others, after) ← Hears.blockStatements base rest middle
    pure (first ++ others, after)

/-- The arms of a branch of the hearer's code, and the calls so far. An arm gives the case of
its index with its transcript. -/
def Hears.armStatements (base : Nat) (cases : Ty) (payload : Nat) : Nat → List (List Hears) →
    HearerScope → Except ProjectError (List Body × Array (CallSite × Bool))
  | _, [], scope => pure ([], scope.sites)
  | index, arm :: rest, scope => do
    let inner := { (if payload == 0 then scope else scope.bind) with wire := [] }
    let (statements, last) ← Hears.blockStatements base arm inner
    let closing : List Statement :=
      [.compute (.tuple (Hears.entries arm)) (.tuple last.wirePositions),
       .compute cases (.inject index 0)]
    let (bodies, sites) ←
      Hears.armStatements base cases payload (index + 1) rest { scope with sites := last.sites }
    pure (.mk (statements ++ closing) 0 :: bodies, sites)

end

/-- **The hearer's code**, a fold of the hearer: its body, given the claim where `withClaim`,
which gives the transcript; and its calls, each with whether it gives the child its claim.
`base` is the slot of the first call. -/
def Hears.code (base : Nat) (withClaim : Bool) (steps : List Hears) :
    Except ProjectError (Body × Array (CallSite × Bool)) := do
  let start : HearerScope :=
    if withClaim then { context := [some 0], depth := 1 } else { context := [none], depth := 0 }
  let (statements, last) ← Hears.blockStatements base steps start
  pure (.mk (statements ++ [.compute (Hears.transcript steps) (.tuple last.wirePositions)]) 0,
    last.sites)

/-! ## The hearer's signature -/

/-- The operations that the hearer of a description performs, computed from the records of
the roles: the hearing of what the roles outside the verifier say in public, and the coins of
the verifier. -/
def DescriptionSignature.hearerInterface (signature : DescriptionSignature) : Interface :=
  let set := RoleSet.of signature signature.verifiers
  let inside := set.inside signature
  let outside := ((set.records signature).filter (!·.1)).map (·.2)
  let spoken := inside.flatMap (·.says)
  let heard := outside.flatMap (·.says)
  ⟨((Announcement.keys heard).filterMap Core.hearing ++
     (Announcement.keys spoken).filter (· == Core.coin.key)).eraseDups,
   ((Announcement.indices heard).map InterfaceUse.hear).eraseDups⟩

/-- The signature of the hearer of a description: at the description's naturals, of the
claim where `withClaim`, to the public transcript. -/
def DescriptionSignature.hearer (signature : DescriptionSignature) (withClaim : Bool) :
    Signature where
  naturals := signature.naturals
  parameters := if withClaim then [signature.claim] else []
  result := signature.transcript
  interface := signature.hearerInterface

end

end Quod.Datum
