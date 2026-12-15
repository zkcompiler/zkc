module

public import Lean.Meta.Tactic.Apply
public import Lean.Meta.GetUnfoldableConst
public import Lean.Meta.Tactic.Assumption
public import Lean.Meta.Tactic.Intro
public import Lean.Meta.Check
public import Lean.OriginalConstKind
public import QuodProofs.Demand

/-!
# Assembling a proof from a catalog of declarations

The caller supplies a closed target, a vocabulary of mathematical propositions, and an
unordered set of constructors. A constructor can produce evidence in any sort. Matching
its conclusion shares Lean metavariables across its premises. For example, two children
must agree on the same intermediate witness type and relation.

The output is an ordinary function over just the mathematical inputs used in the term.
No answers, theorem headers supplied by a solver, or protocol names enter resolution.
-/

namespace QuodProofs

open Lean Meta

public section

/-- A checked term awaiting its actual premises in declaration order. The trace records
applications, including repeated uses of the same constructor. -/
structure Derivation where
  type : Expr
  value : Expr
  inputs : Array Name
  rules : Array Name
  deriving Inhabited

end

-- Index by the declared conclusion after the telescope. Different predicates stay
-- distinct even when their definitions happen to agree. Arguments are checked by Lean.
private def conclusion? (type : Expr) : Option Name :=
  type.getForallBody.consumeMData.getAppFn.constName?

private structure Index where
  named : NameMap (Array Name) := {}
  predicates : Array Name := #[]

private def indexRules (rules : Array Name) : MetaM Index := do
  let mut index : Index := {}
  for rule in rules do
    match getOriginalConstKind? (← getEnv) rule with
    | some .defn | some .thm | some .ctor => pure ()
    | _ => throwError "[proof.rule] expected a theorem, definition or constructor at {rule}"
    let result := (← getConstInfo rule).type.getForallBody.consumeMData
    if let some head := result.getAppFn.constName? then
      let group := ((index.named.find? head).getD #[]).push rule
      index := { index with named := index.named.insert head group }
    else if result.isApp && result.getAppFn.isBVar then
      index := { index with predicates := index.predicates.push rule }
    else throwError "[proof.rule] expected a named or applied conclusion at {rule}"
  return index

-- No candidate can constrain a later one. On success replay only the unique match, this
-- time keeping the assignments that tie all its children to the conclusion.
private def matchesRule (goal : MVarId) (rule : Name) : MetaM Bool :=
  withoutModifyingState do
    try
      discard <| goal.applyConst rule
    catch _ =>
      Core.checkSystem "proof rule matching"
      return false
    let type := (← getConstInfo rule).type
    if (conclusion? type).isSome then return true
    -- A parameterized predicate has no rigid result head. Its rule must match
    -- part of the target telescope as well. Matching only `?P x` could specialize
    -- the predicate to a constant function returning the entire remaining goal.
    let some app ← getExprMVarAssignment? goal | return false
    return app.getAppNumArgs < type.getForallArity

private def fill (index : Index) (goal : MVarId) (parents : List Expr) :
    Nat → MetaM (Array Name)
  | 0 => throwError "[proof.depth] the application depth limit was reached"
  | fuel + 1 => goal.withContext do
    if ← goal.isAssigned then return #[]
    let type ← instantiateMVars (← goal.getType)
    if !type.hasExprMVar && (← isProp type) && (← goal.assumptionCore) then return #[]
    if parents.contains type then throwError "[proof.cycle] repeated premise {type}"
    if type.getAppFn.isMVar then
      throwError "[proof.unknown] cannot choose a value of undetermined type {type}"
    let named := ((conclusion? type).bind index.named.find?).getD #[]
    -- Introduce a binder before decomposing its result. A partial application
    -- could otherwise consume a premise that the binder itself would supply.
    let rules := if type.isForall then index.predicates else named
    let candidates ← rules.filterM (matchesRule goal)
    if candidates.isEmpty then
      if type.isForall then
        let (_, body) ← goal.intro1P
        return ← fill index body (type :: parents) fuel
      throwError "[proof.unsupported] no rule or approved input for {type}"
    let #[rule] := candidates
      | throwError "[proof.ambiguous] multiple rules {candidates} match {type}"
    let children ← goal.applyConst rule
    -- Solve a determined witness before a predicate on that witness. Among remaining
    -- obligations preserve Lean's order, so child records can refine shared indices
    -- before we try to build a still unknown relation or type.
    let (ready, pending) ← children.partitionM fun child => do
      let kind ← instantiateMVars (← child.getType)
      return !kind.hasExprMVar && (conclusion? kind).isSome
    let mut used := #[rule]
    for child in ready ++ pending do
      used := used ++ (← fill index child (type :: parents) fuel)
    return used

/-- Match conclusions at reducible transparency, also allowing projections of records
built from this catalog. A missing construction, algorithm, or instance blocks assembly.
Use an empty local context so a surrounding theorem can supply no extra assumptions or
instances. Only the explicitly offered propositions can become author questions.
The depth bound limits the planner, never the size of an instance in a statement. -/
public def derive (target : Expr) (inputs rules : Array Name)
    (depth : Nat := 128) : MetaM Derivation := withoutModifyingState <| withLCtx {} {} do
  if target.hasMVar || target.hasFVar || target.hasLooseBVars || !(← isProp target) then
    throwError "[proof.target] expected a closed proposition, got {target}"
  for input in inputs do discard <| proposition input
  let index ← indexRules rules
  withLocalDeclsDND (inputs.map fun law => (law, mkConst law)) fun facts => do
    let hole ← mkFreshExprMVar target
    -- Inspect records built by this catalog without unfolding whole games just
    -- to decide whether a candidate applies at a different index.
    let trace ← withReducible <| withCanUnfoldPred (fun cfg info => do
      if let some owner := (← getEnv).getProjectionStructureName? info.name then
        if index.named.contains owner then return true
      if info.isDefinition && rules.contains info.name then return true
      canUnfoldDefault cfg info) <| fill index hole.mvarId! [] depth
    let proof ← instantiateMVars hole
    if proof.hasMVar then throwError "[proof.unknown] unsolved arguments in {proof}"
    if trace.isEmpty || proof.etaExpanded?.any Expr.isConst then
      throwError "[proof.direct] expected a derivation of the requested target"
    let (names, used) := (inputs.zip facts).filter (fun (_, fact) =>
      proof.containsFVar fact.fvarId!) |>.unzip
    let type ← mkForallFVars used target
    let value ← mkLambdaFVars used proof
    if value.hasFVar then throwError "[proof.result] unexpected local dependency in {value}"
    check value
    unless ← isDefEq (← inferType value) type do
      throwError "[proof.result] derived term does not have the required type {type}"
    return ⟨type, value, names, trace⟩

end QuodProofs
