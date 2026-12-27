module

public import Quod.Frontend.Text
public import Quod.Frontend.Tokens

/-!
# From tokens to a tree

A reader takes tokens from the front of those that are left. It never goes back: which form
stands at a place is said by the next token or by the one after it, so a text is refused at the
first token that no text has there. The whole grammar is in `docs/language.md`.

Expressions, from the loosest operator to the tightest:

| operator | |
|---|---|
| `if c then a else b` | stands alone, in brackets, or as an argument or an operand's `else` |
| `or`, `and` | group to the right |
| `not` | |
| `==` | between two sums, once |
| `+`, `-` | group to the left |
| `*`, `/` | group to the left |
| `^` | groups to the right |
| `x.0`, `xs[e]` | |

**Every token of an accepted text is in the tree**: `parse` reads the tokens back from the tree
and refuses the text at the first that differs (`tokens_of_parse`).
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A reader of tokens. -/
abbrev Reader (α : Type) := StateT (List Token) (Except Refusal) α

/-! ## Single tokens -/

/-- The next token. The last token of a text is `finish`, and no reader takes it but the last. -/
def next : Reader Token := fun
  | [] => refuse ⟨0, 0⟩ .depth
  | first :: rest => .ok (first, first :: rest)

/-- The token after the next one. -/
def second : Reader Tok := fun
  | first :: after :: rest => .ok (after.tok, first :: after :: rest)
  | tokens => .ok (.finish, tokens)

/-- Go past the next token. -/
def advance : Reader Unit := fun tokens => .ok ((), tokens.tail)

/-- Refuse the text at the next token. -/
def wrong {α : Type} (rule : Rule) : Reader α := do refuse (← next).position rule

/-- Take a given token, and give its place. -/
def expect (tok : Tok) : Reader Position := do
  let found ← next
  if found.tok = tok then advance; return found.position
  else refuse found.position (.expected tok)

/-- Take a given token if it is the next. -/
def take? (tok : Tok) : Reader Bool := do
  if (← next).tok = tok then advance; return true else return false

/-- Take a given symbol. -/
def symbol (key : Key) : Reader Position := expect (.symbol key)

/-- Take a given word. -/
def word (key : Key) : Reader Position := expect (.word key)

/-- A name in use, also one of the language or of a unit. -/
def anyName : Reader Name := do
  let found ← next
  match found.tok with
  | .name key => advance; return ⟨found.position, key, false⟩
  | .path key => advance; return ⟨found.position, key, true⟩
  | _ => refuse found.position .name

/-- A name that the text gives to something of its own. -/
def newName : Reader Name := do
  let found ← next
  match found.tok with
  | .name key =>
    if typeWords.contains key then refuse found.position .newName
    else advance; return ⟨found.position, key, false⟩
  | _ => refuse found.position .newName

/-! ## Lists -/

/-- One element or more with commas between them, up to a closing bracket, which is taken. -/
def elements {α : Type} (element : Reader α) (closing : Key) : Nat → Reader (List α)
  | 0 => wrong .depth
  | fuel + 1 => do
    let first ← element
    let found ← next
    if found.tok = .symbol key% "," then
      advance; return first :: (← elements element closing fuel)
    else if found.tok = .symbol closing then advance; return [first]
    else refuse found.position (.commaOr closing)

/-- One element or more in round brackets. -/
def bracketed {α : Type} (element : Reader α) (fuel : Nat) : Reader (List α) := do
  let _ ← symbol key% "("
  elements element key% ")" fuel

/-- Elements in round brackets, or `()`. -/
def bracketedOrNone {α : Type} (element : Reader α) (fuel : Nat) : Reader (List α) := do
  let _ ← symbol key% "("
  if ← take? (.symbol key% ")") then return [] else elements element key% ")" fuel

/-- A list whose names are different from each other. -/
def distinct {α : Type} (names : α → List Name) (list : List α) : Reader (List α) :=
  match repeated [] (list.flatMap names) with
  | some position => refuse position .twice
  | none => return list

/-! ## Expressions -/

/-- The operator that a token is. -/
def operatorOf : Tok → Option Operator
  | .word key =>
    if key = key% "or" then some .or else if key = key% "and" then some .and else none
  | .symbol key =>
    if key = key% "==" then some .equal
    else if key = key% "+" then some .plus
    else if key = key% "-" then some .minus
    else if key = key% "*" then some .times
    else if key = key% "/" then some .over
    else if key = key% "^" then some .power
    else none
  | _ => none

/-- How tight an operator binds. `not` stands between `and` and `==`. -/
def Operator.level : Operator → Nat
  | .or => 1
  | .and => 2
  | .equal => 4
  | .plus | .minus => 5
  | .times | .over => 6
  | .power => 7

/-- The level of `not`. -/
def notLevel : Nat := 3

/-- The level of what stands to the right of an operator: the operator's own if it groups to the
right, and the next one if it does not. -/
def Operator.rightLevel : Operator → Nat
  | .or => 1
  | .and => 2
  | .power => 7
  | operator => operator.level + 1

/-- `in 0..`, before a bound. -/
def rangeStart : Reader Unit := do
  let _ ← word key% "in"
  let _ ← expect (.number 0)
  let _ ← symbol key% ".."

mutual

/-- An expression. -/
def expression : Nat → Reader Exp
  | 0 => wrong .depth
  | fuel + 1 => do
    let found ← next
    if found.tok = .word key% "if" then
      advance
      let condition ← expression fuel
      let _ ← word key% "then"
      let yes ← expression fuel
      let _ ← word key% "else"
      return .choose found.position condition yes (← expression fuel)
    else operators fuel 1

/-- An expression whose operators outside brackets bind at least as tight as `level`. -/
def operators : Nat → (level : Nat) → Reader Exp
  | 0, _ => wrong .depth
  | fuel + 1, level => do
    let found ← next
    if found.tok = .word key% "not" && level ≤ notLevel then
      advance
      operatorsAfter fuel level (.negation found.position (← operators fuel notLevel))
    else operatorsAfter fuel level (← postfixes fuel (← primary fuel))

/-- An expression that starts with `left`, as `operators` reads it. -/
def operatorsAfter : Nat → (level : Nat) → (left : Exp) → Reader Exp
  | 0, _, _ => wrong .depth
  | fuel + 1, level, left => do
    let found ← next
    match operatorOf found.tok with
    | none => return left
    | some operator =>
      if operator.level < level then return left
      else
        advance
        let node := .binary operator found.position left (← operators fuel operator.rightLevel)
        if operator = .equal && (← next).tok = .symbol key% "==" then wrong .comparison
        else operatorsAfter fuel level node

/-- What follows an expression without an operator: the parts and the items that are taken. -/
def postfixes : Nat → Exp → Reader Exp
  | 0, _ => wrong .depth
  | fuel + 1, inner => do
    let found ← next
    if found.tok = .symbol key% "." then
      advance
      let index ← next
      match index.tok with
      | .number value => advance; postfixes fuel (.part inner found.position value)
      | _ => refuse index.position .partNumber
    else if found.tok = .symbol key% "[" then
      advance
      let index ← expression fuel
      let _ ← symbol key% "]"
      postfixes fuel (.item inner found.position index)
    else return inner

/-- An expression without an operator outside brackets. -/
def primary : Nat → Reader Exp
  | 0 => wrong .depth
  | fuel + 1 => do
    let found ← next
    match found.tok with
    | .number value => advance; return .number found.position value
    | .string bytes => advance; return .string found.position bytes
    | .name key => advance; applied fuel ⟨found.position, key, false⟩
    | .path key => advance; applied fuel ⟨found.position, key, true⟩
    | .word key =>
      if key = key% "true" then advance; return .truth found.position true
      else if key = key% "false" then advance; return .truth found.position false
      else refuse found.position .expression
    | .symbol key =>
      if key = key% "(" then advance; roundBracket fuel found.position
      else if key = key% "[" then advance; squareBracket fuel found.position
      else refuse found.position .expression
    | _ => refuse found.position .expression

/-- A name with its static arguments and its arguments. -/
def applied : Nat → Name → Reader Exp
  | 0, _ => wrong .depth
  | fuel + 1, name => do
    let statics ←
      if ← take? (.symbol key% "<") then expressions fuel key% ">" else pure []
    if ← take? (.symbol key% "(") then
      if ← take? (.symbol key% ")") then return .use name statics (some [])
      else return .use name statics (some (← expressions fuel key% ")"))
    else return .use name statics none

/-- What follows `(`. -/
def roundBracket : Nat → Position → Reader Exp
  | 0, _ => wrong .depth
  | fuel + 1, position => do
    if ← take? (.symbol key% ")") then return .tuple position []
    else
      let first ← expression fuel
      let found ← next
      if found.tok = .symbol key% ")" then advance; return .group position first
      else if found.tok = .symbol key% "," then
        advance
        if ← take? (.symbol key% ")") then return .tuple position [first]
        else return .tuple position (first :: (← expressions fuel key% ")"))
      else refuse found.position (.commaOr key% ")")

/-- What follows `[`. -/
def squareBracket : Nat → Position → Reader Exp
  | 0, _ => wrong .depth
  | fuel + 1, position => do
    let first ← expression fuel
    let found ← next
    if found.tok = .symbol key% "]" then advance; return .list position [first]
    else if found.tok = .symbol key% "," then
      advance
      return .list position (first :: (← expressions fuel key% "]"))
    else if found.tok = .symbol key% ";" then
      advance
      let length ← expression fuel
      let _ ← symbol key% "]"
      return .sequence position first length
    else if found.tok = .word key% "for" then
      advance
      let index ← newName
      rangeStart
      let length ← expression fuel
      let _ ← symbol key% "]"
      return .family position first index length
    else refuse found.position (.commaOr key% "]")

/-- One expression or more, up to a closing bracket, which is taken. -/
def expressions : Nat → (closing : Key) → Reader (List Exp)
  | 0, _ => wrong .depth
  | fuel + 1, closing => do
    let first ← expression fuel
    let found ← next
    if found.tok = .symbol key% "," then
      advance; return first :: (← expressions fuel closing)
    else if found.tok = .symbol closing then advance; return [first]
    else refuse found.position (.commaOr closing)

end

/-- Static arguments, if there are any. -/
def staticArguments (fuel : Nat) : Reader (List Exp) := do
  if ← take? (.symbol key% "<") then expressions fuel key% ">" else return []

/-- The arguments of a question or of a call. -/
def arguments (fuel : Nat) : Reader (List Exp) := do
  let _ ← symbol key% "("
  if ← take? (.symbol key% ")") then return [] else expressions fuel key% ")"

/-! ## Statements -/

/-- Roles: `all`, `P` or `(P, V)`. -/
def roles (fuel : Nat) : Reader Roles := do
  let found ← next
  if found.tok = .word key% "all" then advance; return .all found.position
  else if found.tok = .symbol key% "(" then
    return .several found.position (← distinct (fun name => [name]) (← bracketed anyName fuel))
  else return .one (← anyName)

/-- `@` and roles, if they are written. -/
def held (fuel : Nat) : Reader (Option Roles) := do
  if ← take? (.symbol key% "@") then return some (← roles fuel) else return none

/-- A part of a pattern. -/
def part : Reader Part := do
  let found ← next
  if found.tok = .symbol key% "_" then advance; return .dropped found.position
  else return .named (← newName)

/-- What a value is bound to: a name, or the parts of a tuple of two or more. -/
def pattern (fuel : Nat) : Reader Pattern := do
  let found ← next
  if found.tok = .symbol key% "(" then
    advance
    let first ← part
    let _ ← symbol key% ","
    let others ← elements part key% ")" fuel
    return .parts found.position (← distinct Part.names (first :: others))
  else if found.tok = .symbol key% "_" then refuse found.position .dropped
  else return .whole (← newName)

/-- A name with its type. -/
def typed (fuel : Nat) : Reader Typed := do
  let name ← newName
  let _ ← symbol key% ":"
  return ⟨name, ← expression fuel⟩

/-- `a = b`, of two names. -/
def pair (first : Reader Name) : Reader (Name × Name) := do
  let left ← first
  let _ ← symbol key% "="
  return (left, ← anyName)

/-- A list in brackets after a word, and the empty list where the word does not stand. -/
def clause {α : Type} (key : Key) (element : Reader α) (names : α → List Name) (fuel : Nat) :
    Reader (List α) := do
  if ← take? (.word key) then distinct names (← bracketed element fuel) else return []

/-- The start of a line where no suite starts. -/
def lineStart : Reader Unit := do
  if (← next).tok = .indent then wrong .noSuite

/-- The end of a line that starts no suite. -/
def lineEnd : Reader Unit := do
  let _ ← expect .newline
  lineStart

/-- A colon and the end of the line, before a line one suite further in. -/
def suiteStart : Reader Unit := do
  let _ ← symbol key% ":"
  let _ ← expect .newline
  let _ ← expect .indent

/-- What follows `<-`, where the pattern, which starts at `start`, and the roles that hold it,
which start at `place`, are read. `inside` says whether the statement stands in the block of a
role. -/
def arrow (fuel : Nat) (inside : Bool) (start place : Position) (bound : Option Pattern)
    (holders : Option Roles) : Reader Stmt := do
  let found ← next
  let event (statement : Pattern → Reader Stmt) : Reader Stmt :=
    if inside then refuse start .block
    else match holders, bound with
      | some _, _ => refuse place .eventHeld
      | none, some bound => do advance; statement bound
      | none, none => refuse found.position .name
  if found.tok = .word key% "sample" then
    match bound with
    | some (.whole name) => do
      advance
      let type ← expression fuel
      lineEnd
      return .sample name holders type
    | _ => refuse start .newName
  else if found.tok = .word key% "ask" then
    match bound with
    | some bound => do
      advance
      let operation ← anyName
      let statics ← staticArguments fuel
      let given ← arguments fuel
      lineEnd
      return .ask bound holders operation statics given
    | none => refuse start .newName
  else if found.tok = .word key% "send" then
    event fun bound => do
      let value ← expression fuel
      let sender ← if ← take? (.word key% "from") then some <$> anyName else pure none
      let privately ← take? (.word key% "privately")
      let _ ← word key% "to"
      let to ← roles fuel
      let oracle ←
        if ← take? (.word key% "as") then do
          let _ ← expect (.name key% "oracle")
          some <$> expression fuel
        else pure none
      lineEnd
      return .send bound value sender privately to oracle
  else if found.tok = .word key% "draw" then
    event fun bound => do
      let type ← expression fuel
      let _ ← word key% "from"
      let sender ← anyName
      let _ ← word key% "to"
      let to ← roles fuel
      lineEnd
      return .draw bound type sender to
  else
    if inside then refuse start .block
    else match holders with
      | some _ => refuse place .eventHeld
      | none => do
        let protocol ← anyName
        let statics ← staticArguments fuel
        let given ← arguments fuel
        let players ← clause key% "roles" (pair anyName) (fun both => [both.1]) fuel
        lineEnd
        return .call start bound protocol statics given players

/-- A statement that binds: `x = e`, `x @P = e`, or one with `<-`. -/
def binding (fuel : Nat) (inside : Bool) : Reader Stmt := do
  let start := (← next).position
  if (← next).tok = .symbol key% "(" && (← second) = .symbol key% ")" then
    advance
    advance
    let _ ← symbol key% "<-"
    arrow fuel inside start start none none
  else
    let bound ← pattern fuel
    let place := (← next).position
    let holders ← held fuel
    if inside && holders.isSome then refuse place .blockHeld
    else if ← take? (.symbol key% "=") then
      let value ← expression fuel
      lineEnd
      return .bind start false bound holders value
    else
      let _ ← symbol key% "<-"
      arrow fuel inside start place (some bound) holders

mutual

/-- The statements of a suite, up to its end, which is taken. -/
def statements : Nat → (inside : Bool) → Reader (List Stmt)
  | 0, _ => wrong .depth
  | fuel + 1, inside => do
    let first ← statement fuel inside
    if ← take? .dedent then return [first] else return first :: (← statements fuel inside)

/-- A colon, and the statements one suite further in. -/
def suite : Nat → (inside : Bool) → Reader (List Stmt)
  | 0, _ => wrong .depth
  | fuel + 1, inside => do
    suiteStart
    statements fuel inside

/-- A statement and the end of its line, or its suite. -/
def statement : Nat → (inside : Bool) → Reader Stmt
  | 0, _ => wrong .depth
  | fuel + 1, inside => do
    let found ← next
    match found.tok with
    | .word key =>
      if key = key% "mut" then
        advance
        let name ← newName
        let place := (← next).position
        let holders ← held fuel
        if inside && holders.isSome then refuse place .blockHeld
        let _ ← symbol key% "="
        let value ← expression fuel
        lineEnd
        return .bind found.position true (.whole name) holders value
      else if inside then
        if key = key% "return" || key = key% "guard" || key = key% "for" then wrong .block
        else wrong .statement
      else if key = key% "return" then
        advance
        let value ← expression fuel
        lineEnd
        return .result found.position value
      else if key = key% "guard" then
        advance
        let _ ← symbol key% "@"
        let role ← anyName
        if (← next).tok = .symbol key% ":" then
          return .check found.position role (← suite fuel false)
        else
          let value ← expression fuel
          lineEnd
          return .guard found.position role value
      else if key = key% "for" then
        advance
        let index ← newName
        rangeStart
        let bound ← expression fuel
        let carried ← clause key% "carry" (typed fuel) (fun one => [one.name]) fuel
        let collected ← clause key% "collect" (pair newName) (fun both => [both.1]) fuel
        return .loop found.position index bound carried collected (← suite fuel false)
      else wrong .statement
    | .name key =>
      let after ← second
      if after = .symbol key% ":" then
        if inside then wrong .block
        else
          advance
          return .block ⟨found.position, key, false⟩ (← suite fuel true)
      else if after = .symbol key% ":=" then
        advance
        advance
        let value ← expression fuel
        lineEnd
        return .update ⟨found.position, key, false⟩ value
      else binding fuel inside
    | .symbol key =>
      if key = key% "(" || key = key% "_" then binding fuel inside else wrong .statement
    | _ => wrong .statement

end

/-! ## Declarations -/

/-- The naturals of a declaration, if it has any. -/
def naturals (fuel : Nat) : Reader (List Name) := do
  if ← take? (.symbol key% "<") then
    let one := do
      let name ← newName
      let _ ← symbol key% ":"
      let _ ← expect (.name key% "nat")
      return name
    distinct (fun name => [name]) (← elements one key% ">" fuel)
  else return []

/-- A port of a protocol. -/
def port (fuel : Nat) : Reader Port := do
  let one ← typed fuel
  let _ ← symbol key% "@"
  return ⟨one.name, one.type, ← roles fuel⟩

/-- A role in the head of a protocol. -/
def roleItem : Reader RoleItem := do
  let isPublic ← take? (.word key% "public")
  return ⟨isPublic, ← newName⟩

/-- What a protocol yields. -/
def results (fuel : Nat) : Reader Results := do
  if ← take? (.symbol key% "->") then
    if (← next).tok = .symbol key% "(" then
      return .several (← distinct (fun one => [one.name]) (← bracketed (port fuel) fuel))
    else return .one (← port fuel)
  else return .none

/-- The body of a definition. -/
def code (fuel : Nat) : Reader Code := do
  if ← take? (.symbol key% "=") then
    let _ ← word key% "given"
    lineEnd
    return .given
  else if (← second) = .newline then return .suite (← suite fuel false)
  else
    let _ ← symbol key% ":"
    let value ← expression fuel
    lineEnd
    return .line value

/-! ## Schemes -/

/-- A unit, by its name and its version. -/
def unitName : Reader UseItem := do
  let name ← anyName
  let found ← next
  let .number version := found.tok | refuse found.position .version
  advance
  return ⟨name, version⟩

/-- A setting. -/
def setting : Reader Setting := do
  let name ← anyName
  let _ ← symbol key% "="
  let found ← next
  match found.tok with
  | .number value => advance; return ⟨name, .number value⟩
  | .string bytes => advance; return ⟨name, .string bytes⟩
  | _ => refuse found.position .settingValue

/-- A unit that a deployment uses, and the end of the line. -/
def deploymentUse (fuel : Nat) : Reader DeploymentUse := do
  let key ← newName
  let _ ← symbol key% "="
  let unit ← unitName
  let settings ←
    if (← next).tok = .symbol key% "(" then bracketed setting fuel else pure []
  lineEnd
  return ⟨key, unit, settings⟩

/-- Lines up to the end of a suite, which is taken. -/
def linesUp {α : Type} (line : Reader α) : Nat → Reader (List α)
  | 0 => wrong .depth
  | fuel + 1 => do
    if ← take? .dedent then return [] else return (← line) :: (← linesUp line fuel)

/-- A deployment. -/
def deployment (fuel : Nat) : Reader DeploymentItem := do
  let carrier ← anyName
  let settings ← bracketed setting fuel
  if (← next).tok = .newline then
    lineEnd
    return ⟨carrier, settings, []⟩
  else
    suiteStart
    return ⟨carrier, settings, ← linesUp (deploymentUse fuel) fuel⟩

/-- A goal, and the end of the line. -/
def goal (fuel : Nat) : Reader GoalItem := do
  let _ ← expect (.name key% "goal")
  let property ← anyName
  let _ ← symbol key% "<="
  let bound ← expression fuel
  lineEnd
  return ⟨property, bound⟩

/-- The parts of the bounds of a scheme under their names, each in a line of its own. They end where
the suite ends, and at a word that begins another line of it. -/
def parts (fuel : Nat) : Nat → Reader (List PartItem)
  | 0 => wrong .depth
  | left + 1 => do
    if [.dedent, .name key% "relation", .name key% "deployment", .name key% "goal"].contains
        (← next).tok then return []
    let name ← newName
    let _ ← symbol key% "="
    let bound ← expression fuel
    lineEnd
    return ⟨name, bound⟩ :: (← parts fuel left)

/-- A declaration. -/
def item (fuel : Nat) : Reader Item := do
  let start := (← next).position
  let exported ← take? (.word key% "pub")
  let found ← next
  if found.tok = .word key% "type" then
    advance
    let name ← newName
    let taken ← naturals fuel
    let _ ← symbol key% "="
    let type ← expression fuel
    lineEnd
    return .type ⟨start, exported, name, taken, type⟩
  else if found.tok = .word key% "def" then
    advance
    let name ← newName
    let taken ← naturals fuel
    let parameters ←
      distinct (fun one => [one.name]) (← bracketedOrNone (typed fuel) fuel)
    let _ ← symbol key% "->"
    let result ← expression fuel
    let asked ← clause key% "asks" anyName (fun name => [name]) fuel
    return .definition
      ⟨start, exported, name, taken, parameters, result, asked, ← code fuel⟩
  else if found.tok = .word key% "protocol" then
    advance
    let name ← newName
    let taken ← naturals fuel
    let _ ← word key% "roles"
    let players ← distinct (fun role => [role.name]) (← bracketed roleItem fuel)
    let ports ← distinct (fun one => [one.name]) (← bracketedOrNone (port fuel) fuel)
    let yielded ← results fuel
    return .protocol
      ⟨start, exported, name, taken, players, ports, yielded, ← suite fuel false⟩
  else if found.tok = .name key% "relation" then
    advance
    let name ← newName
    let _ ← expect (.name key% "of")
    let protocol ← anyName
    if (← next).tok ≠ .symbol key% ":" then wrong (.expected (.symbol key% ":"))
    return .relation ⟨start, exported, name, protocol, ← code fuel⟩
  else if found.tok = .name key% "scheme" then
    advance
    let name ← newName
    let _ ← expect (.name key% "of")
    let protocol ← anyName
    suiteStart
    let _ ← expect (.name key% "relation")
    let _ ← symbol key% "="
    let relation ← anyName
    lineEnd
    let _ ← expect (.name key% "deployment")
    let _ ← symbol key% "="
    let deployed ← deployment fuel
    let named ← parts fuel fuel
    let goals ← linesUp (goal fuel) fuel
    return .scheme ⟨start, exported, name, protocol, relation, deployed, named, goals⟩
  else refuse found.position .declaration

/-- The declarations up to the end of the text. -/
def items : Nat → Reader (List Item)
  | 0 => wrong .depth
  | fuel + 1 => do
    if (← next).tok = .finish then return []
    else return (← item fuel) :: (← items fuel)

/-- The units that a text uses, each in a line of its own before the declarations. -/
def uses : Nat → Reader (List UseItem)
  | 0 => wrong .depth
  | fuel + 1 => do
    if (← next).tok ≠ .name key% "use" then return []
    advance
    let unit ← unitName
    lineEnd
    return unit :: (← uses fuel)

/-- The kinds of oracle message that a text declares, each in a line of its own after the units and
before the other declarations. -/
def kinds (fuel : Nat) : Nat → Reader (List KindItem)
  | 0 => wrong .depth
  | left + 1 => do
    if (← next).tok ≠ .name key% "kind" then return []
    advance
    let name ← newName
    let taken ← naturals fuel
    let _ ← symbol key% "="
    let reader ← expression fuel
    lineEnd
    return ⟨name, taken, reader⟩ :: (← kinds fuel left)

/-- The tree of a whole text. -/
def file (fuel : Nat) : Reader File := do
  lineStart
  let _ ← word key% "module"
  let name ← newName
  lineEnd
  let used ← distinct (fun one => [one.name]) (← uses fuel)
  let declared ← kinds fuel fuel
  return ⟨name, used, declared, ← items fuel⟩

/-! ## The whole -/

/-- The place of the first token that is not the one read back from the tree. -/
def firstUnread : List Token → List Tok → Option Position
  | [], [] => none
  | [], _ :: _ => some ⟨0, 0⟩
  | token :: _, [] => some token.position
  | token :: tokens, tok :: others =>
    if token.tok = tok then firstUnread tokens others else some token.position

/-- A tree, if the tokens are its own. -/
def confirmed {α : Type} (tokens : List Token) (own : List Tok) (tree : α) : Except Refusal α :=
  match firstUnread tokens own with
  | some position => refuse position .unread
  | none => .ok tree

/-- The tree of tokens that the readers reach within a depth of `fuel` calls. -/
def treeWithin (fuel : Nat) (tokens : List Token) : Except Refusal File := do
  let (tree, _) ← (file fuel).run tokens
  confirmed tokens tree.tokens tree

/-- The depth that the readers are given: eight calls for each token. A token is taken within that
depth, and a text that would need more is refused and not cut short. -/
def depthOf (tokens : List Token) : Nat := 8 * tokens.length + 8

/-- The tree of tokens. -/
def treeOf (tokens : List Token) : Except Refusal File := treeWithin (depthOf tokens) tokens

/-- **The tree of a text**, or the place at which it is refused. -/
def parse (text : List Nat) : Except Refusal File := do treeOf (← tokensOf text)

/-- **The tree of an expression that stands alone**, on a line of its own, or the place at which it
is refused. -/
def parseExpression (text : List Nat) : Except Refusal Exp := do
  let tokens ← tokensOf text
  let reader : Reader Exp := do
    lineStart
    let value ← expression (depthOf tokens)
    lineEnd
    let _ ← expect .finish
    return value
  let (value, _) ← reader.run tokens
  confirmed tokens (value.tokens [.newline, .finish]) value

/-! ## Nothing that is written is left out -/

theorem tokens_of_firstUnread : ∀ {tokens : List Token} {others : List Tok},
    firstUnread tokens others = none → tokens.map (·.tok) = others
  | [], [], _ => rfl
  | [], _ :: _, equal => nomatch equal
  | _ :: _, [], equal => nomatch equal
  | token :: tokens, tok :: others, equal => by
    unfold firstUnread at equal
    split at equal
    next same => rw [List.map_cons, tokens_of_firstUnread equal, same]
    next => nomatch equal

theorem tokens_of_confirmed {α : Type} {tokens : List Token} {own : List Tok} {tree made : α}
    (accepted : confirmed tokens own tree = .ok made) : tokens.map (·.tok) = own ∧ tree = made := by
  unfold confirmed at accepted
  split at accepted
  · nomatch accepted
  next equal => cases accepted; exact ⟨tokens_of_firstUnread equal, rfl⟩

/-- **The tokens of an accepted text are the tokens of its tree**, in number and in order. What
the text says and the tree does not hold is refused. -/
theorem tokens_of_parse {text : List Nat} {tree : File} (accepted : parse text = .ok tree) :
    (tokensOf text).map (·.map (·.tok)) = .ok tree.tokens := by
  unfold parse treeOf treeWithin at accepted
  cases read : tokensOf text with
  | error => rw [read] at accepted; nomatch accepted
  | ok tokens =>
    rw [read] at accepted
    simp only [bind, Except.bind] at accepted
    split at accepted
    · nomatch accepted
    obtain ⟨own, same⟩ := tokens_of_confirmed accepted
    exact same ▸ congrArg Except.ok own

/-- So are those of an expression that stands alone, with the end of its line. -/
theorem tokens_of_parseExpression {text : List Nat} {value : Exp}
    (accepted : parseExpression text = .ok value) :
    (tokensOf text).map (·.map (·.tok)) = .ok (value.tokens [.newline, .finish]) := by
  unfold parseExpression at accepted
  cases read : tokensOf text with
  | error => rw [read] at accepted; nomatch accepted
  | ok tokens =>
    rw [read] at accepted
    simp only [bind, Except.bind] at accepted
    split at accepted
    · nomatch accepted
    obtain ⟨own, same⟩ := tokens_of_confirmed accepted
    exact same ▸ congrArg Except.ok own

end

end Quod.Frontend
