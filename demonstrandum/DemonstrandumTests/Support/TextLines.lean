module

public import DemonstrandumTests.Support.KernelCases
public import Quod.Description.Hearer
public import Quod.Frontend.Parse
public import QuodTests.Support.KernelRfl
public meta import DemonstrandumTests.Support.KernelCases
public meta import Quod.Description.Project
public meta import Quod.Frontend.Parse
public meta import Lean.Elab.Task
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Lean.ToExpr

/-!
A tactic for the statement that the code of a text means what the text says
(`Demonstrandum.Text.Says`). The statement is of the characters of a text and of a list of lines,
each with a subject of the text and its code.

`of_the_data` refuses a statement that is of less than the data of a text. `text_tree` gives the
tree that the parser makes of the characters: the compiled parser finds it, and the kernel compares
it with what the parser gives. The tree then stands in the goal as it is, and the kernel does not
read the characters again at each step. `each_member` proves a statement of all members of a list at
one member after the other, and says the name of the one at which the proof fails. `line_holds`
proves what the statement says of one line, `lines_hold` goes from the characters to the lines, and
`text_says` asks before that whether the statement is of the data.

The kernel checks the theorems of one module one after the other, and those of several modules side
by side. So where a text has long protocols, a module has the theorem of some of the lines, over the
tree that `tree_of%` gives of it. The theorem of the whole text takes such a line from there
(`text_says using`), and the kernel compares the two trees.

A line is of all static naturals. So a proof is at variables for them, and `kernel_cases` compares
what the text says with what the code means there.
-/

namespace DemonstrandumTests.Text

open Lean Meta Elab Tactic
open Quod.Frontend hiding Name Part Position code
open KernelCases (KernelM)

public section

/-! ## All naturals -/

/-- That something holds of each list of so many members, said with a variable for each member. -/
@[expose] def AtEach {α : Type} : (count : Nat) → (property : List α → Prop) → Prop
  | 0, property => property []
  | count + 1, property => ∀ first, AtEach count fun rest => property (first :: rest)

/-- What holds at so many variables holds of each list of so many members. -/
theorem of_each {α : Type} : (count : Nat) → (property : List α → Prop) → AtEach count property →
    ∀ list, list.length = count → property list
  | 0, _, holds, [], _ => holds
  | count + 1, property, holds, first :: rest, counted =>
    of_each count (fun rest => property (first :: rest)) (holds first) rest
      (Nat.succ.inj counted)

end

public meta section

/-- The instances that write the values of these types as terms, each of the types before it. -/
local macro "terms_of " names:ident* : command => do
  return ⟨mkNullNode (← names.mapM fun name => `(deriving instance Lean.ToExpr for $name))⟩

terms_of Quod.Datum.Request Quod.Datum.Key Quod.Frontend.Position Quod.Frontend.Name Operator Exp
  Roles Quod.Frontend.Part Pattern Typed Stmt Code TypeItem DefItem RoleItem Port Results
  ProtocolItem RelationItem UseItem KindItem SettingValue Setting DeploymentUse DeploymentItem
  GoalItem PartItem SchemeItem Item File

/-! ## What the statement is of -/

/-- The members of a list that the kernel computes, each with the list after it. -/
def membersOf (list : Expr) : KernelM (Array (Expr × Expr)) := do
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

/-- The tree of a text, whose characters the kernel computes. -/
def treeOf (text : Expr) : KernelM File := do
  let characters ← (← membersOf text).mapM fun (character, _) => KernelCases.numeral character
  let .ok file := parse characters.toList | throwError "the parser refuses the text"
  return file

/-- The name that a key stands for. -/
def nameOf (key : Expr) : KernelM String := do
  let (``Quod.Datum.Key.mk, #[code]) := (← KernelCases.computed key).getAppFnArgs
    | throwError "the kernel does not compute the name {key}"
  let some name := (Quod.Datum.Key.mk (← KernelCases.numeral code)).name?
    | throwError "this key stands for no name: {key}"
  return name

/-- A subject of a text (`Demonstrandum.Text.Subject`), with its names. -/
inductive LineSubject where
  | definition (name : String)
  | live (protocol : String) (group : List String)
  | heard (protocol : String)
  | decision (protocol : String)
deriving BEq

/-- The subject that the kernel computes. -/
def subjectOf (subject : Expr) : KernelM LineSubject := do
  match (← KernelCases.computed subject).getAppFnArgs with
  | (``Demonstrandum.Text.Subject.definition, #[name]) => return .definition (← nameOf name)
  | (``Demonstrandum.Text.Subject.live, #[protocol, group]) =>
    let group ← (← membersOf group).mapM fun (role, _) => nameOf role
    return .live (← nameOf protocol) group.toList
  | (``Demonstrandum.Text.Subject.heard, #[protocol]) => return .heard (← nameOf protocol)
  | (``Demonstrandum.Text.Subject.decision, #[protocol]) => return .decision (← nameOf protocol)
  | _ => throwError "this is no subject of a text: {subject}"

/-- A subject, for a message. -/
def LineSubject.shown : LineSubject → String
  | .definition name => s!"`{name}`"
  | .live protocol group => s!"what {", ".intercalate (group.map (s!"`{·}`"))} does in `{protocol}`"
  | .heard protocol => s!"what is heard in `{protocol}`"
  | .decision protocol => s!"the decision of `{protocol}`"

/-- A member of a list, for a message: the subject of a line, or the first of a list of subjects. -/
def shown (member : Expr) : KernelM MessageData := do
  let subject := match (← KernelCases.computed member).getAppFnArgs with
    | (``Demonstrandum.Text.Line.mk, #[subject, _]) => subject
    | (``List.cons, #[_, subject, _]) => subject
    | _ => member
  try return (← subjectOf subject).shown catch _ => return m!"{member}"

/-- The roles of a protocol in a text. -/
def rolesOf (file : File) (protocol : String) : List RoleItem :=
  (file.items.findSome? fun
    | .protocol item => if item.name.key.name? = some protocol then some item.roles else none
    | _ => none).getD []

/-- The code that the data of a text has for a subject. That of a definition is linked, and that of
a side of a protocol is what projection gives in the vocabulary of the text. -/
def LineSubject.code (subject : LineSubject) (data : Name) (vocabulary : Expr) (file : File) :
    MetaM Expr := do
  let linked (name : String) : MetaM Expr := do
    let there := data ++ .mkSimple name ++ `linked
    unless (← getEnv).contains there do throwError "the data has no `{there}`"
    return .const there []
  let program (protocol : String) (request : Quod.Datum.Request) : MetaM Expr := do
    return mkApp3 (.const ``Quod.Datum.ResolvedDescription.roleProgram? []) vocabulary
      (toExpr request) (← linked protocol)
  match subject with
  | .definition name => mkAppM ``some #[← linked name]
  | .heard protocol =>
    return mkApp2 (.const ``Quod.Datum.ResolvedDescription.hearer? []) vocabulary
      (← linked protocol)
  | .decision protocol => program protocol .decide
  | .live protocol group =>
    let roles := (rolesOf file protocol).zipIdx.filter fun (role, _) =>
      role.name.key.name?.any group.contains
    program protocol (.live (roles.map (·.2)))

/-- Refuses a statement that is of less than the data of a text. The goal is
`Demonstrandum.Text.Says`. It assumes nothing. In the data that has the vocabulary
(`data.text.vocabulary`) each line has the code of its subject (`LineSubject.code`). And where the
public verifiers of a protocol only hear, a line is of what they hear, since that is the code which
the goals of a scheme are of. -/
elab "of_the_data" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    for given in ← getLCtx do
      unless given.isImplementationDetail do
        throwError "`{given.userName}` is given, and the statement is to assume nothing"
    let statement := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    unless statement.isAppOfArity ``Demonstrandum.Text.Says 4 do
      throwError "the goal is not that the code of a text means what the text says"
    let #[vocabulary, _, characters, lines] := statement.getAppArgs | unreachable!
    let .const (.str (.str data _) "vocabulary") _ := vocabulary
      | throwError "this is not the vocabulary in the data of a text: {vocabulary}"
    KernelM.make do
      let file ← treeOf characters
      let lines ← (← membersOf lines).mapM fun (line, _) => do
        let (``Demonstrandum.Text.Line.mk, #[subject, code]) :=
          (← KernelCases.computed line).getAppFnArgs | throwError "this is no line: {line}"
        return (← subjectOf subject, code)
      for (subject, code) in lines do
        let there ← subject.code data vocabulary file
        unless ← KernelCases.same code there do
          throwError "at {subject.shown}: the code is {code}, and in the data it is {there}"
        if let .live protocol group := subject then
          let verifiers := (rolesOf file protocol).filter (·.isPublic)
          let heard := LineSubject.heard protocol
          if verifiers.map (·.name.key.name?) == group.map some && !lines.any (·.1 == heard) then
            if (← KernelCases.computed (← heard.code data vocabulary file)).isAppOf ``some then
              throwError "at {subject.shown}: these roles only hear, and the line is to be of that"

/-! ## The proof -/

/-- The tree that the compiled parser makes of the characters of a text. -/
elab "tree_of% " text:term:max : term => do
  let characters ← Term.elabTermEnsuringType text (toTypeExpr (List Nat))
  return toExpr (← (treeOf (← instantiateMVars characters)).make)

/-- Gives the tree of a text for which something is to hold: the goal says that there is a tree,
that the parser makes it of these characters, and what holds of it. -/
elab "text_tree" : tactic => KernelCases.give fun parsing => do
  return (toExpr (← treeOf parsing.appArg!), ← mkEqRefl parsing)

/-- Gives the code of a line, where the goal says that the code there is some. It is computed all
through, so that it stands in the goal as it is. -/
elab "code_of_the_line" : tactic => KernelCases.give fun code => do
  let (``some, #[_, value]) := (← KernelCases.computed code).getAppFnArgs
    | throwError "there is no code"
  return (← (KernelCases.writtenOut KernelCases.deepest value).run' {}, ← mkEqRefl code)

/-- Gives what the text says of the subject of a line, where the goal says that it says some. -/
elab "said_of_the_subject" : tactic => KernelCases.give fun computation => do
  if let some (said, proof) ← KernelCases.comesTo? computation then
    if let (``some, #[_, value]) := said.getAppFnArgs then return (value, proof)
  throwError "the text says nothing of this"

/-- Goes from all lists of so many naturals to a variable for each. -/
elab "at_all_naturals" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let .forallE name type (.forallE _ counted statement _) _ ← instantiateMVars (← goal.getType)
      | throwError "the goal is not of all lists of so many naturals"
    let some (_, _, count) := counted.eq? | throwError "nothing says how many naturals there are"
    let count ← (KernelCases.numeral count).make
    let property := Expr.lam name type (statement.lowerLooseBVars 1 1) .default
    let natural := Expr.const ``Nat []
    let names := (Array.range count).map fun place => (Name.mkSimple s!"n{place}", natural)
    let next ← withLocalDeclsDND names fun unknowns => do
      let naturals ← mkListLit natural unknowns.toList
      let next ← mkFreshExprSyntheticOpaqueMVar (property.beta #[naturals])
      goal.assign <| mkApp4 (.const ``of_each []) natural (toExpr count) property
        (← mkLambdaFVars unknowns next)
      return next.mvarId!
    replaceMainGoal [next]

/-- What proves a statement as a theorem of its own, over all that is given where it stands. Terms
that are equal are one in the proof: a step after another has much of the same made again, and the
kernel goes through each once. -/
def asTheorem (statement proof : Expr) : MetaM Expr := do
  let given := (← getLCtx).foldl (init := #[]) fun given one =>
    if one.isImplementationDetail then given else given.push one.toExpr
  let whole := ShareCommon.shareCommon' (← mkLambdaFVars given proof)
  let name ← mkAuxLemma [] (← mkForallFVars given statement) whole
  return mkAppN (.const name []) given

/-- The proof that a tactic finds of a statement. -/
def proofBy (proof : TSyntax `tactic) (statement : Expr) : TacticM Expr := do
  let here ← mkFreshExprSyntheticOpaqueMVar statement
  let left ← Term.withoutErrToSorry <| withoutRecover <| evalTacticAt proof here.mvarId!
  unless left.isEmpty do throwError "the proof leaves a goal"
  instantiateMVars here

/-- Each member of a list with the proof of a statement at it, from a proof of the statement of all
members. The statement is a goal of `each_member`, and the proof is of it with another list. -/
def provedOf (goal : Expr) (proof : Term) : TacticM (Array (Expr × Expr)) := do
  let .forallE name type (.forallE at' member statement info') info := goal | unreachable!
  let list ← mkFreshExprMVar (← inferType member.getAppArgs[3]!)
  let member := mkAppN member.getAppFn (member.getAppArgs.set! 3 list)
  let found ← elabTerm proof none
  unless ← isDefEq (← inferType found) <|
      .forallE name type (.forallE at' member statement info') info do
    throwErrorAt proof "{proof} says something else of its members than is to be proved here"
  let members ← (membersOf (← instantiateMVars list)).make
  let some level := (← getLevel type).dec | throwError "the members are propositions"
  members.mapIdxM fun index (first, others) => do
    let isThere := (members.extract 0 index).foldr
      (init := mkAppN (.const ``List.Mem.head [level]) #[type, first, others])
      fun (before, rest) isThere =>
        mkAppN (.const ``List.Mem.tail [level]) #[type, first, before, rest, isThere]
    return (first, mkApp2 (← instantiateMVars found) first isThere)

/-- That proofs are found at the same time. -/
syntax atOnce := &"at_once "

/-- Proofs that are there already. -/
syntax usingProofs := " using " term,+

/-- The proofs after `using`. -/
def proofsOf : Option (TSyntax ``usingProofs) → Array Term
  | some given => match given with
    | `(usingProofs| using $proofs,*) => proofs
    | _ => #[]
  | none => #[]

/-- Proves a statement of all members of a list, which the kernel computes, by this tactic at each
of them. The proof at each member is a theorem of its own: the kernel checks it before the next one,
so what it computes for one it does not hold at the others, and each has the heartbeats of one.

With `at_once` the proofs are found at the same time, each from what is there before the first. So
the tactic then may add no theorem of its own on the way.

After `using` stand proofs of the statement of all members of other lists. A member that is in one
of them is proved by that, and each member of them is to be one here. -/
syntax "each_member " (atOnce)? tactic (usingProofs)? : tactic

elab_rules : tactic | `(tactic| each_member $(atOnce)? $proof $(others)?) => do
  let goal ← getMainGoal
  goal.withContext do
    let whole := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    let .forallE name type (.forallE _ member statement _) _ := whole
      | throwError "each_member: the goal is not of the members of a list"
    let property := Expr.lam name type (statement.lowerLooseBVars 1 1) .default
    let members ← (membersOf member.getAppArgs[3]!).make
    let proved ← (proofsOf others).flatMapM (provedOf whole)
    for (first, _) in proved do
      unless members.any (·.1 == first) do
        throwError "{← (shown first).make} is proved, and it is no member of this list"
    let finds ← members.mapM fun (first, _) => do
      if let some (_, proof) := proved.find? (·.1 == first) then return pure proof
      let find := proofBy proof (property.beta #[first])
      if atOnce.isNone then return find
      let found ← TacticM.asTask' find
      return do withoutModifyingState (← IO.wait found)
    let proofs ← (members.zip finds).mapM fun ((first, _), find) => do
      let before ← IO.getNumHeartbeats
      try
        let proved ← asTheorem (property.beta #[first]) (← find)
        IO.setNumHeartbeats before
        return proved
      catch problem => throwError "at {← (shown first).make}: {problem.toMessageData}"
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

/-- Proves that the code in a line means what the text says of its subject
(`Demonstrandum.Text.Names.Says`). The kernel checks the code, and at variables for the naturals
compares the types and then what the text says with what the code means. -/
macro "line_holds" : tactic => `(tactic| (
  code_of_the_line
  refine ⟨by kernel_decides_or "the code fails its check in the vocabulary", ?_⟩
  at_all_naturals
  said_of_the_subject
  exact ⟨by kernel_cases, by kernel_cases, fun _ => by kernel_cases⟩))

/-- Proves that code means what a text says (`Demonstrandum.Text.Says`). The kernel finds the tree
of the text and a line for everything that the text gives code to, and checks the vocabulary. Then
each line is proved (`line_holds`), or it is taken from one of the theorems after `using`: each of
these is at any interpretation of some of the lines, over the tree of the text (`tree_of%`). Where
there is no line or a line fails, the message begins with the subject. -/
syntax "lines_hold" (usingProofs)? : tactic

macro_rules
  | `(tactic| lines_hold $(theorems)?) => do
    let proofs ← (proofsOf theorems).mapM fun one => `($one _)
    let lines ← if proofs.isEmpty then `(tactic| each_member at_once line_holds)
      else `(tactic| each_member at_once line_holds using $proofs,*)
    `(tactic| (
      text_tree
      refine ⟨?_, by kernel_rfl, fun _ => ?_⟩
      · each_member kernel_decides_or "no line is of this"
      · $lines:tactic))

/-- Proves that the code of a text means what the text says (`lines_hold`), where the statement
assumes nothing and the code is that of the data (`of_the_data`). After `using` stand theorems that
have some of the lines. -/
syntax "text_says" (usingProofs)? : tactic

macro_rules
  | `(tactic| text_says $(theorems)?) => `(tactic| (of_the_data; lines_hold $(theorems)?))

end DemonstrandumTests.Text
