module

public import Quod.Frontend.Parse
public import QuodTests.Support.KernelCases
public import QuodTests.Support.KernelRfl
public meta import Quod.Frontend.Parse
public meta import QuodTests.Support.KernelCases
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Closure
public meta import Lean.ToExpr

/-!
A tactic for the statement that the code of a text means what the text says
(`Demonstrandum.Text.Says`). The statement is of the characters of a text and of a list of lines,
one for each definition and each relation.

`of_the_data` refuses a statement that is of less than the data of a text. `text_tree` gives the
tree that the parser makes of the characters: the compiled parser finds it, and the kernel compares
it with what the parser gives. The tree then stands in the goal as it is, and the kernel does not
read the characters again at each step. `each_member` proves a statement of all members of a list at
one member after the other, and says the name of the one at which the proof fails. `lines_hold` goes
from the characters to the lines and has the kernel compute each of them (`kernel_cases`), and
`text_says` asks before that whether the statement is of the data.
-/

namespace QuodTests.Frontend

open Lean Meta Elab Tactic
open Quod.Frontend hiding Name Part Position

public meta section

/-- The instances that write the values of these types as terms, each of the types before it. -/
local macro "terms_of " names:ident* : command => do
  return ⟨mkNullNode (← names.mapM fun name => `(deriving instance Lean.ToExpr for $name))⟩

terms_of Quod.Datum.Key Quod.Frontend.Position Quod.Frontend.Name Operator Exp Roles
  Quod.Frontend.Part Pattern Typed Stmt Code TypeItem DefItem RoleItem Port Results ProtocolItem
  RelationItem UseItem KindItem SettingValue Setting DeploymentUse DeploymentItem GoalItem PartItem
  SchemeItem Item File

/-- The members of a list that the kernel computes, each with the list after it. -/
def membersOf (list : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut rest := list
  let mut found := #[]
  repeat
    match (← KernelCases.computed rest).getAppFnArgs with
    | (``List.nil, _) => break
    | (``List.cons, #[_, first, others]) =>
      found := found.push (first, others)
      rest := others
    | _ => throwError "the kernel does not compute the list {rest}"
  return found

/-- The characters of a text, which the kernel computes. -/
def charactersOf (text : Expr) : MetaM (List Nat) := do
  let characters ← (← membersOf text).mapM fun (character, _) => do
    let some number := (← KernelCases.computed character).rawNatLit?
      | throwError "the kernel does not compute the character {character}"
    return number
  return characters.toList

/-- Gives the tree of a text for which something is to hold: the goal says that there is a tree,
that the parser makes it of these characters, and what holds of it. -/
elab "text_tree" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := (← unfoldDefinition? target).getD target
    let (``Exists, #[type, property]) := target.getAppFnArgs
      | throwError "text_tree: the goal is not that there is a tree"
    let (``And, #[parsed, _]) := property.bindingBody!.getAppFnArgs
      | throwError "text_tree: nothing says of what the tree is"
    let some (_, parsing, _) := parsed.eq?
      | throwError "text_tree: nothing says of what the tree is"
    let .ok file := parse (← charactersOf parsing.appArg!)
      | throwError "text_tree: the parser refuses the text"
    let tree := toExpr file
    let (``And, #[parsed, rest]) := (property.beta #[tree]).getAppFnArgs | unreachable!
    let next ← mkFreshExprSyntheticOpaqueMVar rest
    goal.assign <| mkApp4 (.const ``Exists.intro [1]) type property tree <|
      mkApp4 (.const ``And.intro []) parsed rest (← mkEqRefl parsing) next
    replaceMainGoal [next.mvarId!]

/-- The name that a member of a list is or has first. -/
def nameIn? (member : Expr) : MetaM (Option String) := do
  let mut term ← KernelCases.computed member
  unless term.isAppOf ``Quod.Datum.Key.mk do
    let some first := term.getAppArgs[0]? | return none
    term ← KernelCases.computed first
  let (``Quod.Datum.Key.mk, #[code]) := term.getAppFnArgs | return none
  let some code := (← KernelCases.computed code).rawNatLit? | return none
  return (Quod.Datum.Key.mk code).name?

/-- This name, for a message. -/
def nameOf (member : Expr) : MetaM MessageData := do
  let some name ← nameIn? member | return m!"{member}"
  return m!"`{name}`"

/-- Refuses a statement that is of less than the data of a text. The goal is
`Demonstrandum.Text.Says`. Its variables are naturals, so nothing is assumed. And in the data that
has the vocabulary (`data.text.vocabulary`) each line has the code of the definition or the relation
that it names: `data.f.linked` where the name is `f`. -/
elab "of_the_data" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    for given in ← getLCtx do
      unless given.isImplementationDetail || given.type.isConstOf ``Nat do
        throwError "`{given.userName}` is no natural, and the statement is to assume nothing"
    let statement := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    unless statement.isAppOfArity `Demonstrandum.Text.Says 4 do
      throwError "the goal is not that the code of a text means what the text says"
    let #[vocabulary, _, _, lines] := statement.getAppArgs | unreachable!
    let .const (.str (.str data _) "vocabulary") _ := vocabulary
      | throwError "this is not the vocabulary in the data of a text: {vocabulary}"
    for (line, _) in ← membersOf lines do
      let some code := (← KernelCases.computed line).getAppArgs[1]?
        | throwError "this is no line: {line}"
      let some name ← nameIn? line | throwError "a line has no name: {line}"
      let there := data ++ .mkSimple name ++ `linked
      unless code.isConstOf there do
        throwError "at `{name}`: the code is {code}, and in the data it is {there}"

/-- Proves a statement of all members of a list, which the kernel computes, by this tactic at each
of them. The proof at each member is a theorem of its own, which the kernel checks before the next
one, so what it computes for one it does not hold at the others. -/
elab "each_member " proof:tactic : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let .forallE name type rest _ := (← instantiateMVars (← goal.getType)).cleanupAnnotations
      | throwError "each_member: the goal is not of the members of a list"
    let .forallE _ member statement _ := rest
      | throwError "each_member: the goal is not of the members of a list"
    let property := Expr.lam name type (statement.lowerLooseBVars 1 1) .default
    let members ← membersOf member.getAppArgs[3]!
    let proofs ← members.mapM fun (first, _) => do
      let here ← mkFreshExprSyntheticOpaqueMVar (property.beta #[first])
      try
        let left ← Term.withoutErrToSorry <| withoutRecover <| evalTacticAt proof here.mvarId!
        unless left.isEmpty do throwError "the proof leaves a goal"
        mkAuxTheorem (property.beta #[first]) (← instantiateMVars here)
      catch problem => throwError "at {← nameOf first}: {problem.toMessageData}"
    let all ← (members.zip proofs).foldrM (init := ← mkAppM ``List.forall_mem_nil #[property])
      fun ((first, others), here) there => do
        let both ← mkAppOptM ``List.forall_mem_cons #[type, property, first, others]
        mkAppM ``Iff.mpr #[both, ← mkAppM ``And.intro #[here, there]]
    goal.assign all
  replaceMainGoal []

/-- Decides the goal (`kernel_decides`). Where that fails the message is this one alone, since the
goal may have the tree of a whole definition in it. -/
elab "kernel_decides_or " message:str : tactic => do
  let decides ← `(tactic| kernel_decides)
  let goal ← getMainGoal
  try replaceMainGoal (← Term.withoutErrToSorry <| withoutRecover <| evalTacticAt decides goal)
  catch _ => throwError message.getString

end

/-- Proves that code means what a text says (`Demonstrandum.Text.Says`). The kernel finds the tree
of the text and a line for each definition and each relation, and checks the vocabulary. In each
line it checks the code and finds that the types are the same: it computes them to one term, or
decides it where the type of an item of a sequence is written over its place. It finds that each
parameter has a value, and it computes what the text says and what the code means. Where there is no
line or a line fails, the message begins with the name of the definition or the relation. -/
macro "lines_hold" : tactic => `(tactic| (
  text_tree
  refine ⟨?_, by kernel_rfl, fun _ => ?_⟩
  · each_member kernel_decides_or "no line has this name"
  -- What decides the types comes second, and its message would have the whole tree.
  · each_member exact ⟨by kernel_decides_or "the code fails its check in the vocabulary",
      by kernel_decides_or "the line has not one number for each static natural",
      by first | kernel_cases | kernel_decides | kernel_cases,
      by kernel_decides_or "a parameter has a type with no value",
      fun _ => by kernel_cases⟩))

/-- Proves that the code of a text means what the text says (`lines_hold`), where the statement
assumes nothing and the code is that of the data (`of_the_data`). -/
macro "text_says" : tactic => `(tactic| (of_the_data; lines_hold))

end QuodTests.Frontend
