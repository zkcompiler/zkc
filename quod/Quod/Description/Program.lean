module

public import Quod.Description.Scope

/-!
# Live code of a group of roles

Translate public events on the side of the sender or listener. A private send crossing
the boundary uses the two formal addresses. Within the group it only binds a value.
The caller passes the ordered addresses of the players to each child. Preserve the
nested transcript even when it is empty, and pack the group's results in formal order.
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- The statements of a step in the program of `set`. `base` is the slot of the first call. -/
def Step.program (set : RoleSet) (base : Nat) :
    Step → Scope → Except ProjectError (List Statement × Scope)
  | .own role action, scope =>
    if set.has role then do
      let statement ← action.statement scope
      pure ([statement], scope.bind)
    else pure ([], scope.skip)
  | .perform role type key statics arguments, scope =>
    if set.has role then do
      let positions ← arguments.mapM scope.position
      pure ([.op type key statics positions], scope.bind)
    else pure ([], scope.skip)
  | .shared action, scope => do
    let statement ← action.statement scope
    pure ([statement], scope.bind)
  | .send sender type value, scope =>
    if set.has sender then do
      let level ← scope.level value
      pure ([.op Core.unit Core.send.key ⟨[], [type]⟩ [scope.at level]],
        (scope.extra.bindAt level).onWire level)
    else pure ([.op type Core.receive.key ⟨[], [type]⟩ []], scope.bind.onWire scope.depth)
  | .sendTo sender receiver type value, scope =>
    let channel : StaticArgs := ⟨[set.address sender, set.address receiver], [type]⟩
    match set.has sender, set.has receiver with
    | true, true => do
      let level ← scope.level value
      pure ([], scope.bindAt level)
    | true, false => do
      let level ← scope.level value
      pure ([.op Core.unit Core.sendTo.key channel [scope.at level]], scope.extra.bindAt level)
    | false, true => pure ([.op type Core.receiveFrom.key channel []], scope.bind)
    | false, false => pure ([], scope.skip)
  | .sendOracle sender kind statics payload, scope =>
    let handle : Ty := .handle kind statics.naturals statics.families
    if set.has sender then do
      let position ← scope.position payload
      pure ([.op handle (.ofKind kind .send) statics [position]], scope.bind.onWire scope.depth)
    else pure ([.op handle (.ofKind kind .receive) statics []], scope.bind.onWire scope.depth)
  | .coin verifier type, scope =>
    pure ([.op type (if set.has verifier then Core.coin.key else Core.getCoin.key) ⟨[], [type]⟩ []],
      scope.bind.onWire scope.depth)
  | .tell _ _ _, scope => pure ([], scope)
  | .branch roles form subject results arms, scope =>
    if roles.among set then do
      let marks := results.map (·.holders.among set)
      let cases : Option Ty :=
        if roles.isEveryone then some (.variant (Protocol.transcripts arms)) else none
      let type : Ty :=
        .tuple (cases.toList ++ ((results.filter (·.holders.among set)).map (·.type)))
      let selected ← scope.position subject
      let (bodies, sites) ← Protocol.arms set base cases form.binds type marks 0 arms scope
      let branched := { scope.extra with sites }
      let (first, opened) : List Statement × Scope :=
        match cases with
        | some wire => ([.compute wire (.project 0 0)], branched.extra.onWire branched.depth)
        | none => ([], branched)
      let (rest, after) :=
        Scope.unpack scope.depth cases.toList.length (marks.zip (results.map (·.type))) opened
      pure (.branch type form selected bodies :: first ++ rest, after)
    else pure ([], results.foldl (fun scope _ => scope.skip) scope)
  | .loop bound carried over (.mk steps positions), scope => do
    let marks := carried.map (·.holders.among set)
    let held := carried.filter (·.holders.among set)
    let state : Ty := .tuple (held.map (·.type))
    let round : Ty := .tuple (Step.wires steps)
    let started := scope.extra
    scope.over over
    let read := over.filterMap fun joint => (scope.context[joint]?).join
    let items := over.foldl (fun inner joint =>
      match scope.context[joint]? with
      | some (some _) => inner.bind
      | _ => inner.skip) { started with wire := [] }
    let (opening, inner) :=
      Scope.unpack items.depth 0 (marks.zip (carried.map (·.type.atCarried))) items.extra
    let (statements, last) ← Step.programs set base steps inner
    let next ← last.extra.held marks positions
    let initial ← held.mapM (scope.position ·.initial)
    let closing : List Statement :=
      [.compute round (.tuple last.wirePositions),
       .compute state.atNext (.tuple next),
       .compute (.tuple [state.atNext, round]) (.tuple [0, 1])]
    let looped := { started.extra with sites := last.sites }
    let (finals, after) :=
      Scope.unpack looped.depth 0
        (marks.zip (carried.map (·.type.atRound bound (.literal 0)))) looped.extra
    pure ([.compute (state.atRound (.literal 0) bound) (.tuple initial),
      .loop (.tuple [state.atRound bound (.literal 0), .sequence round bound]) bound state 0
        (read.map started.at) round (.mk (opening ++ statements ++ closing) 0),
      .compute (state.atRound bound (.literal 0)) (.project 0 0)] ++ finals ++
      [.compute (.sequence round bound) (.project (after.at started.depth) 1)],
      after.bind.onWire after.depth)
  | .invoke protocol naturals roles claim witnesses output results transcript, scope => do
    let marks := roles.map set.has
    let own : Ty := .tuple (((marks.zip results).filter (·.1)).map (·.2))
    let claimed ← scope.position claim
    let given ← scope.held marks witnesses
    let (instruction, sites) := scope.invoke base ⟨protocol, naturals, roles⟩ (some set)
      (.tuple [transcript, output, own]) (claimed :: given)
    -- Unpack transcript and output, then bind each visible private result separately.
    let called := { scope.extra with sites }
    let recorded := (called.extra.onWire called.depth).bindAt called.depth
    let (rest, after) :=
      Scope.unpack (called.depth + 2) 0 (marks.zip results) recorded.bind.extra
    pure (instruction ::
      .compute transcript (.project 0 0) ::
      .compute output (.project 1 1) ::
      .compute own (.project 2 2) :: rest, after)
termination_by structural step => step

/-- The statements of steps in the program of `set`. -/
def Step.programs (set : RoleSet) (base : Nat) :
    List Step → Scope → Except ProjectError (List Statement × Scope)
  | [], scope => pure ([], scope)
  | step :: rest, scope => do
    let (first, middle) ← step.program set base scope
    let (others, after) ← Step.programs set base rest middle
    pure (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch in the program of `set`, and the accumulated sites. An arm
yields the tuple of its transcript's case, if the branch is among everyone (`cases` is then
the variant of the arms' transcripts), and of the results that the set holds. -/
def Protocol.arms (set : RoleSet) (base : Nat) (cases : Option Ty) (payload : Nat) (type : Ty)
    (marks : List Bool) : Nat → List Protocol → Scope → Except ProjectError (List Body × Array CallSite)
  | _, [], scope => pure ([], scope.sites)
  | index, .mk steps positions :: rest, scope => do
    let inner := { (if payload == 0 then scope else scope.bind) with wire := [] }
    let (statements, last) ← Step.programs set base steps inner
    let (closing, closed) : List Statement × Scope :=
      match cases with
      | some wire =>
        ([.compute (.tuple (Step.wires steps)) (.tuple last.wirePositions),
          .compute wire (.inject index 0)], last.extra.extra)
      | none => ([], last)
    let held ← closed.held marks positions
    let items := (if cases.isSome then [0] else []) ++ held
    let (bodies, sites) ←
      Protocol.arms set base cases payload type marks (index + 1) rest
        { scope with sites := last.sites }
    pure (.mk (statements ++ closing ++ [.compute type (.tuple items)]) 0 :: bodies, sites)
termination_by structural _ protocols => protocols

end

/-- The scope at the start of a description's body in the program of `set`: the claim, and
the witnesses of the roles of the set. -/
def Scope.start (set : RoleSet) : Scope :=
  (List.range set.count).foldl
    (fun scope role => if set.has role then scope.bind else scope.skip)
    { context := [some 0], depth := 1 }

/-- Generate a body and its static calls after checking the shape and role numbers. -/
def Description.programBody (description : Description) (set : RoleSet) :
    Except ProjectError (Body × Array CallSite) := do
  let signature := description.signature
  match description.body with
  | .mk steps positions =>
    let (statements, last) ←
      Step.programs set description.slots.length steps (Scope.start set)
    match positions with
    | [] => throw .results
    | claim :: results =>
      let marks := (List.range set.count).map set.has
      let own : Ty := .tuple ((set.inside signature).map (·.result))
      let kept ← last.extra.held marks results
      let output ← last.extra.extra.position claim
      let wire := Ty.tuple (Step.wires steps)
      let closing : List Statement :=
        [.compute wire (.tuple last.wirePositions),
         .compute own (.tuple kept),
         .compute (.tuple [wire, signature.output, own]) (.tuple [1, output, 0])]
      pure (.mk (statements ++ closing) 0, last.sites)

private theorem unpack_context (level first : Nat) (items : List (Bool × Ty)) (scope : Scope) :
    let after := (Scope.unpack level first items scope).2
    after.context.drop items.length = scope.context ∧ after.wire = scope.wire ∧
      after.sites = scope.sites := by
  induction items generalizing first scope with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons item tail ih =>
    obtain ⟨visible, type⟩ := item
    cases visible
    · have h := ih first scope.skip
      simp only [Scope.unpack, List.length_cons, ← List.drop_drop, h.1]
      exact ⟨rfl, h.2⟩
    · have h := ih (first + 1) scope.bind
      simp only [Scope.unpack, List.length_cons, ← List.drop_drop, h.1]
      exact ⟨rfl, h.2⟩

/-- All groups, including the observer with no roles, record the child transcript.
After the positions for its private results come the output, the same public record
and the entire earlier context. -/
theorem Step.program_invoke {set : RoleSet} {base protocol claim : Nat}
    {naturals : List Size} {players witnesses : List Nat} {output transcript : Ty}
    {results : List Ty} {before after : Scope} {code : List Statement}
    (count : players.length = results.length)
    (built : Step.program set base
      (.invoke protocol naturals players claim witnesses output results transcript) before =
      .ok (code, after)) :
    after.wire = (before.depth + 1) :: before.wire ∧
    after.sites = before.sites.push ⟨protocol, naturals, players⟩ ∧
    after.context.drop results.length =
      some (before.depth + 2) :: some (before.depth + 1) :: before.context := by
  simp only [Step.program, bind, Except.bind, pure, Except.pure] at built
  cases pos : before.position claim <;> simp [pos] at built
  cases own : before.held (players.map set.has) witnesses <;> simp [own] at built
  obtain ⟨_, rfl⟩ := built
  let called := { before.extra with sites := before.sites.push ⟨protocol, naturals, players⟩ }
  let recorded := (called.extra.onWire called.depth).bindAt called.depth
  have h := unpack_context (called.depth + 2) 0 ((players.map set.has).zip results)
    recorded.bind.extra
  simp only [List.length_zip, List.length_map, count, Nat.min_self] at h
  exact ⟨h.2.1, h.2.2, h.1⟩

end

end Quod.Datum
