module

public import DemonstrandumTests.Support.KernelCases
public import DemonstrandumTests.Support.TextCalls
public import Quod.Description.Hearer
public import Quod.Frontend.Parse
public import QuodTests.Support.KernelRfl
public meta import DemonstrandumTests.Support.KernelCases
public meta import DemonstrandumTests.Support.TextCalls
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
read the characters again at each step. `each_line_holds` proves of each line that its code means
what the text says of its subject. `lines_hold` goes from the characters to the lines, and
`text_says` asks before that whether the statement is of the data.

A line is of all static naturals. So a proof is at variables for them, and `kernel_cases` compares
what the text says with what the code means there.

What a protocol does has in it what the protocols do that it calls, and theirs in turn. The proof of
a line does not go through these again. It is over the lines of what is called: a variable stands
for that in the text and another one in the code, and what the line says of the two is that they do
the same (`DemonstrandumTests.Support.TextCalls`). So a line costs what it says itself, and of a
call `kernel_cases` meets the call alone. Two things can have the same code, so code can call what
the text writes in place. There the proof goes into what is called, which it is given too
(`TextNames.withWholes`). Which lines a proof is over is read off the text (`TextNames.givenTo`),
and `each_line_holds?` says it.
-/

namespace DemonstrandumTests.Text

open Lean Meta Elab Tactic
open Quod.Frontend hiding Name Part Position code
open KernelCases (KernelM Step computed deepest same sorted withVariable writtenOut)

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

/-- What holds of one thing holds of what is the same. -/
theorem of_same {α : Type} {property : α → Prop} {one other : α} (same : one = other)
    (holds : property other) : property one :=
  same ▸ holds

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
  | .live protocol [role] => s!"what `{role}` does in `{protocol}`"
  | .live protocol group =>
    s!"what {" and ".intercalate (group.map (s!"`{·}`"))} do in `{protocol}`"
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

/-- Gives the tree of a text for which something is to hold: the goal says that there is a tree,
that the parser makes it of these characters, and what holds of it. -/
elab "text_tree" : tactic => KernelCases.give fun parsing => do
  return (toExpr (← treeOf parsing.appArg!), ← mkEqRefl parsing)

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

/-- The proof of a statement of all members of a list, from the proof at each. The members stand
with what is after them in the list. -/
def ofMembers (type property : Expr) (proved : Array ((Expr × Expr) × Expr)) : MetaM Expr := do
  proved.foldrM (init := ← mkAppM ``List.forall_mem_nil #[property])
    fun ((first, others), here) there => do
      let both ← mkAppOptM ``List.forall_mem_cons #[type, property, first, others]
      mkAppM ``Iff.mpr #[both, ← mkAppM ``And.intro #[here, there]]

/-- Closes a goal by a tactic. -/
def closeBy (proof : TSyntax `tactic) (goal : MVarId) : TacticM Unit := do
  let left ← Term.withoutErrToSorry <| withoutRecover <| evalTacticAt proof goal
  unless left.isEmpty do throwError "the proof leaves a goal"

/-- The proof that a tactic finds of a statement. -/
def proofBy (proof : TSyntax `tactic) (statement : Expr) : TacticM Expr := do
  let here ← mkFreshExprSyntheticOpaqueMVar statement
  closeBy proof here.mvarId!
  instantiateMVars here

/-- Proves a statement of all members of a list, which the kernel computes, by this tactic at each
of them. The proof at each member is a theorem of its own: the kernel checks it before the next one,
so what it computes for one it does not hold at the others, and each has the heartbeats of one. -/
elab "each_member " proof:tactic : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let .forallE name type (.forallE _ member statement _) _ :=
        (← instantiateMVars (← goal.getType)).cleanupAnnotations
      | throwError "each_member: the goal is not of the members of a list"
    let property := Expr.lam name type (statement.lowerLooseBVars 1 1) .default
    let members ← (membersOf member.getAppArgs[3]!).make
    let proofs ← members.mapM fun (first, _) => do
      let before ← IO.getNumHeartbeats
      try
        let proved ← asTheorem (property.beta #[first])
          (← proofBy proof (property.beta #[first]))
        IO.setNumHeartbeats before
        return proved
      catch problem => throwError "at {← (shown first).make}: {problem.toMessageData}"
    goal.assign (← ofMembers type property (members.zip proofs))
  replaceMainGoal []

/-- Decides the goal (`kernel_decides`). Where that fails the message is this one alone, since the
goal may have the tree of a whole definition in it. -/
elab "kernel_decides_or " message:str : tactic => do
  let decides ← `(tactic| kernel_decides)
  let goal ← getMainGoal
  try replaceMainGoal (← Term.withoutErrToSorry <| withoutRecover <| evalTacticAt decides goal)
  catch _ => throwError message.getString

end

public meta section

/-! ## What is called in a line

The proof of a line does not go into what the line calls. Where the line of something called is
given, a variable stands for it in the text and another one in the code, and what is given of the
two is that they do the same (`called_definition`, `called_protocol`). -/

/-- The proof of an equation whose two sides the kernel computes to one. -/
def refl (term : Expr) : KernelM Expr := do
  return (← sorted (← inferType term)).refl term

/-- A law of which so many premises are equations that the kernel computes, with their proofs. Where
the two sides of one compute to different terms this fails with the message. -/
def computes (message : MessageData) : (premises : Nat) → (law : Expr) → KernelM Expr
  | 0, law => return law
  | premises + 1, law => do
    let .forallE _ premise _ _ ← inferType law | throwError "this is no law: {law}"
    let some (_, one, other) := premise.eq? | throwError "this is no equation: {premise}"
    unless ← same one other do throwError message
    computes message premises (.app law (← refl one))

/-- A line of a text, with its code written out. -/
structure Written where
  subject : Expr
  code : Expr
deriving Inhabited

/-- Writes out the code of a line. -/
def writtenOf (line : Expr) : KernelM Written := do
  let (``Demonstrandum.Text.Line.mk, #[subject, code]) := (← computed line).getAppFnArgs
    | throwError "this is no line: {line}"
  let (``some, #[_, code]) := (← computed code).getAppFnArgs | throwError "there is no code"
  let writes : StateT _ KernelM Written :=
    return ⟨← writtenOut deepest subject, ← writtenOut deepest code⟩
  writes.run' {}

/-- The subject of a line but for its name. The code of a program has in it the code of the programs
of the same roles that it calls. -/
def Written.request (written : Written) : Expr :=
  mkAppN written.subject.getAppFn (written.subject.getAppArgs.extract 1 2)

/-- The line as a term. -/
def Written.line (written : Written) : Expr :=
  mkApp2 (.const ``Demonstrandum.Text.Line.mk []) written.subject
    (mkApp2 (.const ``some [.zero]) (.const ``Quod.Datum.Resolved []) written.code)

/-- What fills the slots of code that is written out: the code and the leading sizes of each. -/
def slotsOf (code : Expr) : KernelM (Array (Expr × Expr)) := do
  (← membersOf code.getAppArgs[4]!).mapM fun (filler, _) => do
    let (``Prod.mk, #[_, _, code, leading]) := (← computed filler).getAppFnArgs
      | throwError "this fills no slot: {filler}"
    return (code, leading)

/-- The names of a text, with what they are of. -/
structure TextNames where
  vocabulary : Expr
  I : Expr
  names : Expr

/-- A constant that is of a vocabulary and an interpretation, at these. -/
def TextNames.at (text : TextNames) (constant : Name) (arguments : Array Expr) : Expr :=
  mkAppN (.const constant []) (#[text.vocabulary, text.I] ++ arguments)

/-- That the code in a line means what the text says. -/
def TextNames.says (text : TextNames) (line : Written) : Expr :=
  text.at ``Demonstrandum.Text.Names.Says #[text.names, line.line]

/-- What a text has for the name of a definition or of a protocol. -/
structure Declared where
  isDefinition : Bool
  name : Expr
  type : Expr
  entry : Expr
  /-- The proof that the text has it for the name. -/
  found : Expr

/-- The name in the subject of a line, and whether it is that of a definition. -/
def Written.name (line : Written) : Expr := line.subject.getAppArgs[0]!
def Written.isDefinition (line : Written) : Bool :=
  line.subject.isAppOf ``Demonstrandum.Text.Subject.definition

/-- What a text has for the name of a definition, or of a protocol. -/
def TextNames.named? (text : TextNames) (isDefinition : Bool) (name : Expr) :
    KernelM (Option Declared) := do
  let lookup := text.at (if isDefinition then ``definitionNamed else ``protocolNamed)
    #[text.names, name]
  let (``some, #[type, entry]) := (← computed lookup).getAppFnArgs | return none
  return some { isDefinition, name, type, entry, found := ← refl lookup }

/-- What a text has for the name in the subject of a line. -/
def TextNames.declared (text : TextNames) (line : Written) : KernelM Declared := do
  let some there ← text.named? line.isDefinition line.name
    | throwError "the text says nothing of this"
  return there

/-- The names before a declaration and its item, where the entry is what these say of it, and the
entry over other names. -/
def Declared.over? (declared : Declared) : Option (Expr × Expr × (Expr → Expr)) := do
  let (said, around) ← if declared.isDefinition then pure (declared.entry, id) else
    match declared.entry with
    | .app count said => pure (said, .app count)
    | _ => none
  let .app (.app function before) item := said | none
  return (before, item, fun names => around (mkApp2 function names item))

/-- Something that is called, where its line is given. -/
structure Called where
  there : Declared
  /-- From what the text has for it to what stands for it there. -/
  entry : Step
  code : Expr
  /-- The proof that the code passes its check. -/
  checked : Expr
  /-- From what the code means to what stands for that. -/
  means : Step

/-- The signature of code, written out. -/
def signatureOf (code : Expr) : KernelM Expr :=
  (writtenOut deepest (.app (.const ``Quod.Datum.Resolved.signature []) code)).run' {}

/-- The program of a protocol that a subject is, where it is one that a protocol can call. -/
def programOf? (subject : Expr) : Option Expr :=
  match subject.getAppFnArgs with
  | (``Demonstrandum.Text.Subject.live, #[_, group]) => some (.app (.const ``Program.live []) group)
  | (``Demonstrandum.Text.Subject.decision, _) => some (.const ``Program.decision [])
  | _ => none

/-- What the line of a definition or of a program says of a call of it, by a law. A variable stands
for what its code means. -/
def TextNames.called (text : TextNames) (line : Written) (there : Declared)
    (means isMeans proof : Expr) : KernelM Expr := do
  let message := m!"the line of {← shown line.line} says nothing of a call"
  let some (before, item, _) := there.over? | throwError message
  let given := #[text.names, before, item, there.name]
  let of := #[line.code, ← signatureOf line.code, means]
  let law ← match there.isDefinition, programOf? line.subject with
    | true, _ => computes message 2 (text.at ``called_definition (given ++ of))
    | false, some program =>
      let count := there.entry.getAppArgs[2]!
      computes message 4 (text.at ``called_protocol (given.push count ++ of.push program))
    | false, none => throwError message
  return mkAppN law #[isMeans, there.found, proof]

/-- What follows from the proof that there is something, for a variable that stands for it and what
is said of that. -/
def taken (goal proof : Expr) (next : (value is : Expr) → KernelM Expr) : KernelM Expr := do
  let (``Exists, #[type, property]) := (← inferType proof).getAppFnArgs
    | throwError "nothing says that there is something: {proof}"
  let level ← KernelCases.leveled type
  withVariable property.bindingName! type fun value =>
    withVariable `is (property.beta #[value]) fun is => do
      return mkAppN (.const ``Exists.elim [level])
        #[type, property, goal, proof, ← mkLambdaFVars #[value, is] (← next value is)]

/-- What code means, where other things stand for what is called, with the proof that it is the
same. There is none where nothing in it is called. -/
def TextNames.meaning? (text : TextNames) (calls : Array Called) :
    (fuel : Nat) → (code : Expr) → KernelM (Option Step)
  | 0, _ => return none
  | fuel + 1, code => do
    if let some call := calls.find? (·.code == code) then return some call.means
    let #[body, naturals, families, interfaces, slots, packages] := code.getAppArgs
      | throwError "this is no code: {code}"
    let fillers ← slotsOf code
    let steps ← fillers.mapIdxM fun index (filler, _) => do
      return (← text.meaning? calls fuel filler).map ({ · with index })
    if steps.all (·.isNone) then return none
    let meaning (code : Expr) : Expr := text.at ``Demonstrandum.meaning #[code]
    let type ← sorted (← inferType (meaning code))
    let leading := (← inferType slots).appArg!.appArg!
    let pair := mkApp2 (.const ``Prod [.zero, .zero]) type.type leading
    let around (meanings : Array Expr) : Expr :=
      let list := (meanings.zip fillers).foldr (init := .app (.const ``List.nil [.zero]) pair)
        fun (meaning, _, sizes) rest => mkApp3 (.const ``List.cons [.zero]) pair
          (mkApp4 (.const ``Prod.mk [.zero, .zero]) type.type leading meaning sizes) rest
      text.at ``meaningOver #[body, naturals, families, list, packages]
    let plain := fillers.map (meaning ·.1)
    let (now, proof) ← type.after around plain (steps.filterMap id)
    let first := text.at ``meaning_eq_over
      #[body, naturals, families, interfaces, slots, packages]
    return some
      { index := 0, type := type.type, one := meaning code, other := around now
        proof := type.trans (meaning code) (around plain) (around now) first proof }

/-- Makes something where it is given too what each variable for a meaning is: what the code means,
over the variables for what is called in it. So the proof can go into the code of a call. -/
def TextNames.withWholes (text : TextNames) (calls : Array Called) (make : KernelM Expr) :
    (left : List Called) → KernelM Expr
  | [] => make
  | call :: rest => do
    let { type, one, other, proof, .. } := call.means
    let sort ← sorted type
    let back := sort.symm one other proof
    let (whole, isWhole) ← match ←
        text.meaning? (calls.filter (·.code != call.code)) deepest call.code with
      | some step => pure (step.other, sort.trans other one step.other back step.proof)
      | none => pure (one, back)
    withVariable `whole (sort.equation other whole) fun is => do
      return .app (← mkLambdaFVars #[is] (← text.withWholes calls make rest)) isWhole

/-- The proof of a goal where the lines of what is called are given, each with its proof: what
follows is made where variables stand for what is called. -/
def TextNames.overCalls (text : TextNames) (goal : Expr) (next : Array Called → KernelM Expr) :
    (lines : List (Written × Expr)) → (calls : Array Called) → KernelM Expr
  | [], calls => do
    let codes := calls.foldl (init := #[]) fun found call =>
      if found.any (·.code == call.code) then found else found.push call
    text.withWholes calls (next calls) codes.toList
  | (line, proof) :: rest, calls => do
    let there ← text.declared line
    let over (means : Step) : KernelM Expr := do
      let law ← text.called line there means.other means.proof proof
      taken goal law fun _ is => taken goal is fun _ is => do
        let split (is : Expr) : KernelM (Expr × Expr × Expr × Expr) := do
          let (``And, #[one, other]) := (← inferType is).getAppFnArgs
            | throwError "the law of a call: {is}"
          return (one, mkApp3 (.const ``And.left []) one other is,
            other, mkApp3 (.const ``And.right []) one other is)
        let (_, checked, _, is) ← split is
        let (same, isSame, alike, isAlike) ← split is
        let entry : Step :=
          { index := 0, type := there.type, one := there.entry, other := same.appArg!
            proof := isSame }
        withVariable `alike alike fun given => do
          let call : Called := { there, entry, code := line.code, checked, means }
          let made ← text.overCalls goal next rest (calls.push call)
          return .app (← mkLambdaFVars #[given] made) isAlike
    -- One variable stands for what the same code means.
    if let some call := calls.find? (·.code == line.code) then return ← over call.means
    let meaning := text.at ``Demonstrandum.meaning #[line.code]
    let type ← inferType meaning
    withVariable `means type fun means => do
      withVariable `isMeans ((← sorted type).equation meaning means) fun isMeans => do
        let made ← over { index := 0, type, one := meaning, other := means, proof := isMeans }
        return mkApp2 (← mkLambdaFVars #[means, isMeans] made) meaning (← refl meaning)

/-- Names, where other things stand for what is called. -/
def TextNames.replaced (text : TextNames) (names : Expr) (calls : Array Called)
    (now : Array Expr) : Expr :=
  let field (name : Name) : Expr := text.at name #[names]
  let list (isDefinition : Bool) (name : Name) : Expr :=
    (calls.zip now).foldl (init := field name) fun list (call, now) =>
      if call.there.isDefinition != isDefinition then list else
        mkApp4 (.const ``DemonstrandumTests.Text.replaced []) call.there.type call.there.name now
          list
  text.at ``Demonstrandum.Text.Names.mk #[field ``Demonstrandum.Text.Names.operators,
    field ``Demonstrandum.Text.Names.types, list true ``Demonstrandum.Text.Names.definitions,
    list false ``Demonstrandum.Text.Names.protocols, field ``Demonstrandum.Text.Names.naturals,
    field ``Demonstrandum.Text.Names.known, field ``Demonstrandum.Text.Names.roles]

/-- What the text has for the name in a subject, where other things stand for what is called, with
the proof that it is the same. The subject can be of a protocol that is called itself: what the
verifiers hear is of what they do. -/
def TextNames.entry (text : TextNames) (there : Declared) (calls : Array Called) :
    KernelM (Expr × Expr) := do
  let itself (call : Called) : Bool :=
    call.there.isDefinition == there.isDefinition && call.there.name == there.name
  if let some call := calls.find? itself then return (call.entry.other, call.entry.proof)
  let some (before, _, around) := there.over? | return (there.entry, ← refl there.entry)
  if calls.isEmpty then return (there.entry, ← refl there.entry)
  let around (now : Array Expr) : Expr := around (text.replaced before calls now)
  let (now, proof) ← (← sorted there.type).after around (calls.map (·.entry.one))
    (calls.mapIdx fun index call => { call.entry with index })
  return (around now, proof)

/-- The proof that code passes its check in the vocabulary, where what is called in it passes. -/
def TextNames.checked (text : TextNames) (calls : Array Called) :
    (fuel : Nat) → (code : Expr) → KernelM Expr
  | 0, code => throwError "this is no code: {code}"
  | fuel + 1, code => do
    if let some call := calls.find? (·.code == code) then return call.checked
    let passes := computes "the code fails its check in the vocabulary" 1
    let law ← passes
      (mkAppN (.const ``checked_of_fillers []) (#[text.vocabulary] ++ code.getAppArgs))
    let members ← membersOf code.getAppArgs[4]!
    let filled ← ((← slotsOf code).zip members).foldrM (init := ← refl (.const ``true []))
      fun ((filler, leading), _, rest) others => do
        return mkAppN (.const ``checkedAll_cons []) #[text.vocabulary, filler, leading, rest,
          ← text.checked calls fuel filler, others]
    passes (.app law filled)

/-- The proof of a line from what is left of it: that what the text says of the subject meets what
the code means (`Meets`), where other things stand for what is called. -/
def TextNames.line (text : TextNames) (line : Written) (calls : Array Called)
    (left : (statement : Expr) → KernelM Expr) : KernelM Expr := do
  let there ← text.declared line
  let (entry, isEntry) ← text.entry there calls
  let (said, isSaid) ← if there.isDefinition then
      pure (entry, text.at ``subject_of_definition
        #[text.names, there.name, there.entry, entry, there.found, isEntry])
    else
      pure (text.at ``ofProtocol #[there.name, entry, line.subject],
        text.at ``subject_of_protocol #[text.names, line.subject, there.name, there.entry, entry,
          there.found, isEntry, ← refl (.app (.const ``protocolOf []) line.subject)])
  let meaning := text.at ``Demonstrandum.meaning #[line.code]
  let (means, isMeans) ← match ← text.meaning? calls deepest line.code with
    | some step => pure (step.other, step.proof)
    | none => pure (meaning, ← refl meaning)
  let law ← computes "the kernel does not compute the signature of the code" 1 (text.at ``says_of
    #[text.names, line.subject, line.code, ← signatureOf line.code, said, means])
  let law := mkAppN law #[← text.checked calls deepest line.code, isSaid, isMeans]
  let .forallE _ meets _ _ ← inferType law | throwError "the law of a line"
  return .app law (← left meets)

/-! ## The lines of a text -/

/-- The live program of the public verifiers, as a line of its own, where a line is of what they
hear: the code of what they hear calls it alone. -/
def TextNames.hearer? (text : TextNames) (line : Written) : KernelM (Option Written) := do
  unless line.subject.isAppOf ``Demonstrandum.Text.Subject.heard do return none
  let there ← text.declared line
  let some (_, item, _) := there.over? | return none
  let #[(live, _)] ← slotsOf line.code | return none
  let runs := mkApp4 (.const ``calledFrom []) item there.name item line.subject
  let (``some, #[_, subject]) := (← computed runs).getAppFnArgs | return none
  return some ⟨← (writtenOut deepest subject).run' {}, live⟩

/-- Which lines have the code that fills the slots of this code. What fills a slot and is the code
of no line is gone into: a suite of a declaration stands there as a function of its own. -/
def codeIn (lines : Array Written) : (fuel : Nat) → (code : Expr) → KernelM (Array Nat)
  | 0, _ => return #[]
  | fuel + 1, code => do
    (← slotsOf code).foldlM (init := #[]) fun found (filler, _) => do
      let here := (Array.range lines.size).filter fun index => lines[index]!.code == filler
      let here ← if here.isEmpty then codeIn lines fuel filler else pure here
      return found ++ here.filter (!found.contains ·)

/-- A call in a declaration: the name of the definition or of the protocol, and whether each role
plays the one of its name there. -/
structure Call where
  isDefinition : Bool
  name : Expr
  isPlain : Bool := true

/-- The calls in a declaration, with the names written out. -/
def callsIn (item : Expr) : KernelM (Array Call) := do
  let found ← IO.mkRef (#[] : Array Call)
  item.forEach fun term => do
    match term.getAppFnArgs with
    | (``Quod.Frontend.Exp.use, #[name, _, arguments]) =>
      if arguments.isAppOf ``some then found.modify (·.push { isDefinition := true, name })
    | (``Quod.Frontend.Stmt.call, #[_, _, name, _, _, players]) =>
      let isPlain := players.isAppOf ``List.nil
      found.modify (·.push { isDefinition := false, name, isPlain })
    | _ => return ()
  (← found.get).mapM fun call => do
    let name := .app (.const ``Quod.Frontend.Name.key []) call.name
    return { call with name := ← (writtenOut deepest name).run' {} }

/-- Which lines the proof of a line is over: those of what the declaration calls by name, with the
code that fills a slot there. The proof goes into whatever else is called.

The lines of definitions are taken all together. There is none where the text calls a definition
that has no line, since the proof then goes into that one, and what it calls in turn is not told
apart from what is called beside it. And there is none where the code of one fills two slots: one
of these can be an expression that the text writes in place.

The line of a program of a protocol is taken where each call of the protocol runs this program
(`calledFrom`). None does that gives roles to roles of other names (`roles (P = Q)`), but for a
decision, which is of no role. And the protocol is to have the form that the law of a call takes
(`Program.inOrder`, `Program.fits`). -/
def TextNames.givenTo (text : TextNames) (lines : Array Written) (line : Written) :
    KernelM (Array Nat) := do
  let some (_, item, _) := (← text.declared line).over? | return #[]
  -- What verifiers hear is what they do, and calls that alone.
  let calls ← if line.subject.isAppOf ``Demonstrandum.Text.Subject.heard then
    pure #[{ isDefinition := false, name := line.name }] else callsIn item
  let callsOf (index : Nat) : Array Call :=
    let there := lines[index]!
    calls.filter fun call => call.isDefinition == there.isDefinition && call.name == there.name
  let there := (← codeIn lines deepest line.code).filter fun index => !(callsOf index).isEmpty
  let (definitions, programs) := there.partition (lines[·]!.isDefinition)
  let slots ← slotsOf line.code
  let areTold := definitions.all fun index =>
    (slots.filter (·.1 == lines[index]!.code)).size < 2
  let haveLines ← calls.allM fun call => do
    unless call.isDefinition do return true
    let some there ← text.named? true call.name | return true
    return there.entry.isAppOf ``Demonstrandum.Text.Names.definition &&
      lines.any fun line => line.isDefinition && line.name == call.name
  let programs ← programs.filterM fun index => do
    let { subject, .. } := lines[index]!
    let some (_, called, _) := (← text.declared lines[index]!).over? | return false
    let some program := programOf? subject | return false
    unless program.isConst || (callsOf index).all (·.isPlain) do return false
    let runs := mkApp4 (.const ``calledFrom []) item lines[index]!.name called line.subject
    unless ← same runs (← mkAppM ``some #[subject]) do return false
    [``Program.inOrder, ``Program.fits].allM fun test =>
      return (← computed (mkApp2 (.const test []) called program)).isConstOf ``true
  return (if areTold && haveLines then definitions else #[]) ++ programs

/-- Makes something of each of some things, of so many at the same time at most. It fails as the
first of them does that fails. -/
def atOnce {α β : Type} (most : Nat) (all : Array α) (make : α → TacticM β) :
    TacticM (Array β) := do
  let mut found := #[]
  for turn in [0:all.size / most + 1] do
    let begun ← (all.extract (turn * most) (turn * most + most)).mapM fun one =>
      TacticM.asTask' (make one)
    for one in begun do
      found := found.push (← withoutModifyingState (← IO.wait one))
  return found

end

/-- Proves that what a text says meets what code means (`Meets`). At variables for the naturals the
kernel compares the types and then what the text says with what the code means. -/
macro "kernel_meets" : tactic => `(tactic| (
  at_all_naturals
  said_of_the_subject
  exact ⟨by kernel_cases, by kernel_cases, fun _ => by kernel_cases⟩))

public meta section

/-- What is made where lines are given, as a function of the proofs of them. -/
def TextNames.whereGiven (text : TextNames) (make : List (Written × Expr) → KernelM Expr) :
    (lines : List Written) → (before : Array (Written × Expr)) → KernelM Expr
  | [], before => do mkLambdaFVars (before.map (·.2)) (← make before.toList)
  | line :: rest, before => withVariable `line (text.says line) fun proof =>
      text.whereGiven make rest (before.push (line, proof))

/-- The proof that the code in a line means what the text says, as a function of the proofs that the
lines of what is called hold. -/
def TextNames.proved (text : TextNames) (line : Written) (called : Array Written) :
    TacticM Expr := do
  let left ← IO.mkRef none
  let make (given : List (Written × Expr)) : KernelM Expr :=
    text.overCalls (text.says line) (lines := given) (calls := #[]) fun calls =>
      text.line line calls fun meets => do
        let next ← mkFreshExprSyntheticOpaqueMVar (← unfoldDefinition meets)
        left.set (some next.mvarId!)
        return next
  let proof ← (text.whereGiven make called.toList #[]).make
  if let some next ← left.get then closeBy (← `(tactic| kernel_meets)) next
  instantiateMVars proof

/-- Makes something of a line. Where that fails, the message begins with the subject. -/
def atLine {α : Type} (line : Expr) (make : TacticM α) : TacticM α := do
  try make catch problem => throwError "at {← (shown line).make}: {problem.toMessageData}"

/-- Proves of each line of a text that the code in it means what the text says of its subject
(`Demonstrandum.Text.Names.Says`). The proofs are found at the same time, each over the lines of
what is called in it (`TextNames.givenTo`). Each is a theorem, and the kernel checks one after the
other. Where it `tells`, there is a message of which lines each proof is over. -/
def eachLineHolds (tells : Bool) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let .forallE name type (.forallE _ member statement _) _ :=
        (← instantiateMVars (← goal.getType)).cleanupAnnotations
      | throwError "the goal is not of the lines of a text"
    let (``Demonstrandum.Text.Names.Says, #[vocabulary, I, names, _]) := statement.getAppFnArgs
      | throwError "the goal is not of the lines of a text"
    let text : TextNames := { vocabulary, I, names }
    let property := Expr.lam name type (statement.lowerLooseBVars 1 1) .default
    let list := member.getAppArgs[3]!
    let members ← (membersOf list).make
    let given := members.map (·.1)
    -- What the kernel holds while it computes the code of a program takes much memory.
    let lines ← atOnce 16 given fun line => atLine line (writtenOf line).make
    -- The codes of the programs of the same roles are compared in one theorem, where the kernel
    -- computes once what one of them calls and another one is.
    let mut same : Array Expr := lines.map (·.line)
    for request in (lines.map (·.request)).toList.eraseDups do
      let places := (Array.range lines.size).filter (lines[·]!.request == request)
      let equations ← places.mapM fun index => mkEq given[index]! lines[index]!.line
      let proofs ← places.mapM fun index => mkEqRefl lines[index]!.line
      let together ← asTheorem (mkAndN equations.toList) (← mkAndIntroN proofs.toList)
      for index in places, before in [0:places.size] do
        let rest := Nat.repeat (.proj ``And 1 ·) before together
        same := same.set! index (if before + 1 = places.size then rest else .proj ``And 0 rest)
    let all := lines ++ (← (lines.filterMapM text.hearer?).make)
    let found ← atOnce 32 all fun line => atLine line.line do
      let called ← (text.givenTo all line).make
      return (called, ← text.proved line (called.map (all[·]!)))
    if tells then
      let subjects ← all.mapM fun line => (shown line.line).make
      let over := (subjects.zip found).map fun (subject, called, _) =>
        m!"{subject} over {(called.map (subjects[·]!)).toList}"
      logInfo (.joinSep over.toList "\n")
    -- The theorem of a line comes after those of what is called in it.
    let mut proofs : Array (Option Expr) := all.map fun _ => none
    for _ in all do
      for line in all, (called, proof) in found, index in [0:all.size] do
        if proofs[index]!.isSome then continue
        let some givens := called.mapM (proofs[·]!) | continue
        let statement := called.foldr (init := text.says line) fun index rest =>
          .forallE `line (text.says all[index]!) rest .default
        proofs := proofs.set! index (some (mkAppN (← asTheorem statement proof) givens))
    let some proved := proofs.mapM id | throwError "a line calls itself"
    let proved ← members.mapIdxM fun index member => do
      return (member, ← mkAppOptM ``of_same
        #[type, property, member.1, lines[index]!.line, same[index]!, proved[index]!])
    goal.assign (← ofMembers type property proved)
  replaceMainGoal []

@[inherit_doc eachLineHolds] elab "each_line_holds" : tactic => eachLineHolds false
@[inherit_doc eachLineHolds] elab "each_line_holds?" : tactic => eachLineHolds true

end

/-- Proves that code means what a text says (`Demonstrandum.Text.Says`). The kernel finds the tree
of the text and a line for everything that the text gives code to, and checks the vocabulary. Then
each line is proved (`each_line_holds`). Where there is no line or a line fails, the message begins
with the subject. -/
macro "lines_hold" : tactic => `(tactic| (
  text_tree
  refine ⟨?_, by kernel_rfl, fun _ => ?_⟩
  · each_member kernel_decides_or "no line is of this"
  · each_line_holds))

/-- Proves that the code of a text means what the text says (`lines_hold`), where the statement
assumes nothing and the code is that of the data (`of_the_data`). -/
macro "text_says" : tactic => `(tactic| (of_the_data; lines_hold))

end DemonstrandumTests.Text
