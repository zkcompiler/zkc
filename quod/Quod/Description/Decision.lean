module

public import Quod.Description.Scope

/-!
# The decision on the public transcript

Read public values from the supplied record, repeat the shared computations, perform
the deferred checks and return the output claim. A public branch with the wrong tag
rejects. Pass each child its own transcript and bind that same value for later steps.
-/

namespace Quod.Datum

@[expose] public section

/-- The value of type `type` that the decision reads next off its transcript. -/
def Scope.read (scope : Scope) (type : Ty) : Statement :=
  .compute type (.project (scope.at scope.source) scope.entry)

/-- A body that ends the run by an exit: from the value that the exit does not bind it gives
the value of type `type`. -/
def ending (which : Exit) (type : Ty) : Body :=
  .mk [.exit which, .branch type .variant 0 []] 0

/-- What a decision does where the transcript's case is of another arm than the subject
selects: it rejects. The transcript is given to the decision, so this is a case that the giver
can reach, and a stop is no verdict on what was given: only a rejection says that the
transcript is not accepted. -/
abbrev otherArm (type : Ty) : Body := ending .reject type

mutual

/-- The statements of a step in the decision. -/
def Step.decision (base : Nat) : Step → Scope → Except ProjectError (List Statement × Scope)
  | .own _ _, scope => pure ([], scope.skip)
  | .perform _ _ _ _ _, scope => pure ([], scope.skip)
  | .shared action, scope => do
    let statement ← action.statement scope
    pure ([statement], scope.bind)
  | .send _ type _, scope =>
    pure ([scope.read type], { scope.bind with entry := scope.entry + 1 })
  | .sendTo _ _ _ _, scope => pure ([], scope.skip)
  | .sendOracle _ kind statics _, scope =>
    pure ([scope.read (.handle kind statics.naturals statics.families)],
      { scope.bind with entry := scope.entry + 1 })
  | .coin _ type, scope =>
    pure ([scope.read type], { scope.bind with entry := scope.entry + 1 })
  | .tell check naturals arguments, scope => do
    let positions ← arguments.mapM scope.position
    pure ([.call .bool check naturals positions,
      .branch Core.unit .boolean 0
        [ending .reject Core.unit,
         .mk [.compute Core.unit (.tuple [])] 0]],
      scope.extra.extra)
  | .branch roles form subject results arms, scope =>
    match roles with
    | .roles _ => pure ([], results.foldl (fun scope _ => scope.skip) scope)
    | .everyone => do
      let marks := results.map (·.holders.isEveryone)
      let cases := Protocol.transcripts arms
      let type : Ty := .tuple ((results.filter (·.holders.isEveryone)).map (·.type))
      let taken := { scope.extra with entry := scope.entry + 1 }
      let selected ← taken.position subject
      let (bodies, sites) ←
        Protocol.decisions base form.binds cases.length type marks 0 arms taken
      let (rest, after) :=
        Scope.unpack taken.depth 0 (marks.zip (results.map (·.type)))
          { taken.extra with sites }
      pure (scope.read (.variant cases) :: .branch type form selected bodies :: rest, after)
  | .loop bound carried over (.mk steps positions), scope => do
    let marks := carried.map (·.holders.isEveryone)
    let held := carried.filter (·.holders.isEveryone)
    let state : Ty := .tuple (held.map (·.type))
    let round : Ty := .tuple (Step.wires steps)
    let taken := { scope.extra with entry := scope.entry + 1 }
    let started := taken.extra
    taken.over over
    let read := over.filterMap fun joint => (taken.context[joint]?).join
    let items := over.foldl (fun inner joint =>
      match taken.context[joint]? with
      | some (some _) => inner.bind
      | _ => inner.skip) started
    let (opening, inner) :=
      Scope.unpack (items.depth + 1) 0 (marks.zip (carried.map (·.type.atCarried)))
        items.extra.extra
    let reading := { inner with source := items.depth, entry := 0 }
    let (statements, last) ← Step.decisions base steps reading
    let next ← last.held marks positions
    let initial ← held.mapM (taken.position ·.initial)
    let closing : List Statement :=
      [.compute state.atNext (.tuple next),
       .compute Core.unit (.tuple []),
       .compute (.tuple [state.atNext, Core.unit]) (.tuple [1, 0])]
    let looped :=
      { started.extra with sites := last.sites, source := scope.source, entry := taken.entry }
    let (finals, after) :=
      Scope.unpack looped.depth 0
        (marks.zip (carried.map (·.type.atRound bound (.literal 0)))) looped.extra
    pure ([scope.read (.sequence round bound),
      .compute (state.atRound (.literal 0) bound) (.tuple initial),
      .loop (.tuple [state.atRound bound (.literal 0), .sequence Core.unit bound]) bound state 0
        ((read ++ [scope.depth]).map started.at) Core.unit
        (.mk (opening ++ statements ++ closing) 0),
      .compute (state.atRound bound (.literal 0)) (.project 0 0)] ++ finals,
      after.bindAt scope.depth)
  | .invoke protocol naturals roles claim _ output results transcript, scope => do
    let taken := { scope.extra with entry := scope.entry + 1 }
    let claimed ← taken.position claim
    let (instruction, sites) := scope.invoke base ⟨protocol, naturals, roles⟩ none
      output [claimed, 0]
    let after := (taken.bindAt scope.depth).bind
    pure ([scope.read transcript, instruction],
      { results.foldl (fun scope _ => scope.skip) after with sites })
termination_by structural step => step

/-- The statements of steps in the decision. -/
def Step.decisions (base : Nat) :
    List Step → Scope → Except ProjectError (List Statement × Scope)
  | [], scope => pure ([], scope)
  | step :: rest, scope => do
    let (first, middle) ← step.decision base scope
    let (others, after) ← Step.decisions base rest middle
    pure (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch among everyone in the decision, and the accumulated sites. The
arm that the subject selects opens the transcript's case; in its own case it decides the
arm, and the other cases are rejected. The transcript's case is the scope's latest value. -/
def Protocol.decisions (base : Nat) (payload : Nat) (count : Nat) (type : Ty)
    (marks : List Bool) : Nat → List Protocol → Scope → Except ProjectError (List Body × Array CallSite)
  | _, [], scope => pure ([], scope.sites)
  | index, .mk steps positions :: rest, scope => do
    let arm := if payload == 0 then scope else scope.bind
    let reading := { arm.extra with source := arm.depth, entry := 0 }
    let (statements, last) ← Step.decisions base steps reading
    let held ← last.held marks positions
    let own : Body := .mk (statements ++ [.compute type (.tuple held)]) 0
    let (bodies, sites) ←
      Protocol.decisions base payload count type marks (index + 1) rest
        { scope with sites := last.sites }
    pure (.mk [.branch type .variant (arm.at (scope.depth - 1))
        (List.replicate index (otherArm type) ++ own ::
          List.replicate (count - index - 1) (otherArm type))] 0 :: bodies, sites)
termination_by structural _ protocols => protocols

end

/-- Generate the body of the decision and its static calls after checking the shape. -/
def Description.decisionBody (description : Description) :
    Except ProjectError (Body × Array CallSite) := do
  let signature := description.signature
  match description.body with
  | .mk steps positions =>
    let (statements, last) ←
      Step.decisions description.slots.length steps
        { context := List.replicate signature.roles.length none ++ [some 0], depth := 2,
          source := 1 }
    match positions with
    | [] => throw .results
    | claim :: _ =>
      let result ← last.position claim
      pure (.mk statements result, last.sites)

private theorem skip_context (results : List Ty) (scope : Scope) :
    let after := results.foldl (fun a _ => a.skip) scope
    after.context = List.replicate results.length none ++ scope.context ∧
      after.entry = scope.entry := by
  induction results generalizing scope with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ rest ih =>
    have h := ih scope.skip
    simp only [List.foldl_cons, h.1, List.length_cons, List.replicate_succ', List.append_assoc]
    exact ⟨rfl, h.2⟩

/-- Read one transcript entry, keep the output and that entry in the public context
and leave every private result unavailable. -/
theorem Step.decision_invoke {base protocol claim : Nat} {naturals : List Size}
    {players witnesses : List Nat} {output transcript : Ty} {results : List Ty}
    {before after : Scope} {code : List Statement}
    (built : Step.decision base
      (.invoke protocol naturals players claim witnesses output results transcript) before =
      .ok (code, after)) :
    after.entry = before.entry + 1 ∧
    after.sites = before.sites.push ⟨protocol, naturals, players⟩ ∧
    after.context = List.replicate results.length none ++
      some (before.depth + 1) :: some before.depth :: before.context := by
  let taken := { before.extra with entry := before.entry + 1 }
  simp only [Step.decision, bind, Except.bind, pure, Except.pure] at built
  cases pos : taken.position claim <;>
    simp [show { before.extra with entry := before.entry + 1 } = taken from rfl, pos] at built
  obtain ⟨_, rfl⟩ := built
  have h := skip_context results (taken.bindAt before.depth).bind
  exact ⟨h.2, rfl, h.1⟩

end

end Quod.Datum
