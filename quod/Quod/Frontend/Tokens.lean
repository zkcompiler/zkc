module

public import Quod.Frontend.Tree

/-!
# The tokens of a tree

The tokens that a tree is written with, each without its place. A text is accepted only if they
are the tokens of the text (`Quod.Frontend.parse`), so a tree leaves out nothing that the text
says. Each function puts the tokens of its argument before the tokens `rest`.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A name in a text. -/
def Name.tokens (name : Name) (rest : List Tok) : List Tok :=
  (if name.path then .path name.key else .name name.key) :: rest

/-- The elements of a list with a comma between each two of them. -/
def commas {α : Type} (tokens : α → List Tok → List Tok) : List α → List Tok → List Tok
  | [], rest => rest
  | [last], rest => tokens last rest
  | first :: others, rest => tokens first (.symbol key% "," :: commas tokens others rest)

/-- A list in round brackets. -/
def inBrackets {α : Type} (tokens : α → List Tok → List Tok) (list : List α) (rest : List Tok) :
    List Tok :=
  .symbol key% "(" :: commas tokens list (.symbol key% ")" :: rest)

/-- An operator in a text. -/
def Operator.token : Operator → Tok
  | .or => .word key% "or"
  | .and => .word key% "and"
  | .equal => .symbol key% "=="
  | .plus => .symbol key% "+"
  | .minus => .symbol key% "-"
  | .times => .symbol key% "*"
  | .over => .symbol key% "/"
  | .power => .symbol key% "^"

/-- `in 0..`, which stands before the bound of every repetition. -/
def fromZero (rest : List Tok) : List Tok :=
  .word key% "in" :: .number 0 :: .symbol key% ".." :: rest

mutual

/-- An expression. -/
def Exp.tokens : Exp → List Tok → List Tok
  | .number _ value, rest => .number value :: rest
  | .truth _ value, rest => .word (if value then key% "true" else key% "false") :: rest
  | .string _ bytes, rest => .string bytes :: rest
  | .use name statics arguments, rest =>
    let applied := match arguments with
      | none => rest
      | some arguments => .symbol key% "(" :: Exp.listTokens arguments (.symbol key% ")" :: rest)
    name.tokens (match statics with
      | [] => applied
      | first :: others =>
        .symbol key% "<" :: first.tokens (Exp.restTokens others (.symbol key% ">" :: applied)))
  | .group _ inner, rest => .symbol key% "(" :: inner.tokens (.symbol key% ")" :: rest)
  | .tuple _ [only], rest =>
    .symbol key% "(" :: only.tokens (.symbol key% "," :: .symbol key% ")" :: rest)
  | .tuple _ items, rest => .symbol key% "(" :: Exp.listTokens items (.symbol key% ")" :: rest)
  | .list _ items, rest => .symbol key% "[" :: Exp.listTokens items (.symbol key% "]" :: rest)
  | .part inner _ index, rest => inner.tokens (.symbol key% "." :: .number index :: rest)
  | .item inner _ index, rest =>
    inner.tokens (.symbol key% "[" :: index.tokens (.symbol key% "]" :: rest))
  | .binary operator _ left right, rest => left.tokens (operator.token :: right.tokens rest)
  | .negation _ inner, rest => .word key% "not" :: inner.tokens rest
  | .choose _ condition yes no, rest =>
    .word key% "if" :: condition.tokens
      (.word key% "then" :: yes.tokens (.word key% "else" :: no.tokens rest))
  | .sequence _ entry length, rest =>
    .symbol key% "[" :: entry.tokens
      (.symbol key% ";" :: length.tokens (.symbol key% "]" :: rest))
  | .family _ entry index length, rest =>
    .symbol key% "[" :: entry.tokens
      (.word key% "for" :: index.tokens (fromZero (length.tokens (.symbol key% "]" :: rest))))

/-- Expressions with a comma between each two of them. -/
def Exp.listTokens : List Exp → List Tok → List Tok
  | [], rest => rest
  | first :: others, rest => first.tokens (Exp.restTokens others rest)

/-- Expressions, each after a comma. -/
def Exp.restTokens : List Exp → List Tok → List Tok
  | [], rest => rest
  | first :: others, rest => .symbol key% "," :: first.tokens (Exp.restTokens others rest)

end

/-- Static arguments, if there are any. -/
def staticTokens (statics : List Exp) (rest : List Tok) : List Tok :=
  match statics with
  | [] => rest
  | _ => .symbol key% "<" :: Exp.listTokens statics (.symbol key% ">" :: rest)

/-- Roles. -/
def Roles.tokens : Roles → List Tok → List Tok
  | .all _, rest => .word key% "all" :: rest
  | .one role, rest => role.tokens rest
  | .several _ roles, rest => inBrackets Name.tokens roles rest

/-- `@` and roles, if they are written. -/
def heldTokens (held : Option Roles) (rest : List Tok) : List Tok :=
  match held with
  | none => rest
  | some roles => .symbol key% "@" :: roles.tokens rest

/-- A part of a pattern. -/
def Part.tokens : Part → List Tok → List Tok
  | .named name, rest => name.tokens rest
  | .dropped _, rest => .symbol key% "_" :: rest

/-- A pattern. -/
def Pattern.tokens : Pattern → List Tok → List Tok
  | .whole name, rest => name.tokens rest
  | .parts _ items, rest => inBrackets Part.tokens items rest

/-- A name with its type. -/
def Typed.tokens (typed : Typed) (rest : List Tok) : List Tok :=
  typed.name.tokens (.symbol key% ":" :: typed.type.tokens rest)

/-- `a = b`, of two names. -/
def pairTokens (pair : Name × Name) (rest : List Tok) : List Tok :=
  pair.1.tokens (.symbol key% "=" :: pair.2.tokens rest)

/-- A list in brackets after a word, and nothing for the empty list. -/
def clauseTokens {α : Type} (word : Key) (tokens : α → List Tok → List Tok) (list : List α)
    (rest : List Tok) : List Tok :=
  match list with
  | [] => rest
  | _ => .word word :: inBrackets tokens list rest

/-- What stands before the statements of a suite, whose tokens are `tokens`. -/
def inSuite (tokens : List Tok) : List Tok :=
  .symbol key% ":" :: .newline :: .indent :: tokens

mutual

/-- A statement and the end of its line, or its suite. -/
def Stmt.tokens : Stmt → List Tok → List Tok
  | .bind _ mutable pattern held value, rest =>
    let bound := pattern.tokens
      (heldTokens held (.symbol key% "=" :: value.tokens (.newline :: rest)))
    if mutable then .word key% "mut" :: bound else bound
  | .update name value, rest =>
    name.tokens (.symbol key% ":=" :: value.tokens (.newline :: rest))
  | .sample name held type, rest =>
    name.tokens (heldTokens held
      (.symbol key% "<-" :: .word key% "sample" :: type.tokens (.newline :: rest)))
  | .ask pattern held operation statics arguments, rest =>
    pattern.tokens (heldTokens held (.symbol key% "<-" :: .word key% "ask" ::
      operation.tokens (staticTokens statics (.symbol key% "(" ::
        Exp.listTokens arguments (.symbol key% ")" :: .newline :: rest)))))
  | .send pattern value sender privately to oracle, rest =>
    let kind := match oracle with
      | none => .newline :: rest
      | some kind =>
        .word key% "as" :: .name key% "oracle" :: kind.tokens (.newline :: rest)
    let heard := .word key% "to" :: to.tokens kind
    let private' := if privately then .word key% "privately" :: heard else heard
    let said := match sender with
      | none => private'
      | some sender => .word key% "from" :: sender.tokens private'
    pattern.tokens (.symbol key% "<-" :: .word key% "send" :: value.tokens said)
  | .draw pattern type sender to, rest =>
    pattern.tokens (.symbol key% "<-" :: .word key% "draw" :: type.tokens
      (.word key% "from" :: sender.tokens (.word key% "to" :: to.tokens (.newline :: rest))))
  | .call _ pattern protocol statics arguments players, rest =>
    let called := .symbol key% "<-" :: protocol.tokens (staticTokens statics
      (.symbol key% "(" :: Exp.listTokens arguments (.symbol key% ")" ::
        clauseTokens key% "roles" pairTokens players (.newline :: rest))))
    match pattern with
    | none => .symbol key% "(" :: .symbol key% ")" :: called
    | some pattern => pattern.tokens called
  | .guard _ role value, rest =>
    .word key% "guard" :: .symbol key% "@" :: role.tokens (value.tokens (.newline :: rest))
  | .check _ role body, rest =>
    .word key% "guard" :: .symbol key% "@" ::
      role.tokens (inSuite (Stmt.listTokens body (.dedent :: rest)))
  | .block role body, rest => role.tokens (inSuite (Stmt.listTokens body (.dedent :: rest)))
  | .loop _ index bound carried collected body, rest =>
    let inside := inSuite (Stmt.listTokens body (.dedent :: rest))
    .word key% "for" :: index.tokens (fromZero (bound.tokens
      (clauseTokens key% "carry" Typed.tokens carried
        (clauseTokens key% "collect" pairTokens collected inside))))
  | .result _ value, rest => .word key% "return" :: value.tokens (.newline :: rest)

/-- Statements in order. -/
def Stmt.listTokens : List Stmt → List Tok → List Tok
  | [], rest => rest
  | first :: others, rest => first.tokens (Stmt.listTokens others rest)

end

/-- A colon and statements, one suite further in. -/
def suiteTokens (body : List Stmt) (rest : List Tok) : List Tok :=
  inSuite (Stmt.listTokens body (.dedent :: rest))

/-- The name of a declaration with its naturals. -/
def Name.withNaturals (name : Name) (naturals : List Name) (rest : List Tok) : List Tok :=
  name.tokens (match naturals with
    | [] => rest
    | _ => .symbol key% "<" :: commas
        (fun natural rest => natural.tokens (.symbol key% ":" :: .name key% "nat" :: rest))
        naturals (.symbol key% ">" :: rest))

/-- `pub`, the word of a declaration and its name with its naturals. -/
def headTokens (exported : Bool) (word : Key) (name : Name) (naturals : List Name)
    (rest : List Tok) : List Tok :=
  let named := .word word :: name.withNaturals naturals rest
  if exported then .word key% "pub" :: named else named

/-- A port. -/
def Port.tokens (port : Port) (rest : List Tok) : List Tok :=
  port.name.tokens (.symbol key% ":" :: port.type.tokens (heldTokens (some port.held) rest))

/-- A role in the head of a protocol. -/
def RoleItem.tokens (role : RoleItem) (rest : List Tok) : List Tok :=
  if role.isPublic then .word key% "public" :: role.name.tokens rest else role.name.tokens rest

/-- The body of a definition. -/
def Code.tokens (code : Code) (rest : List Tok) : List Tok :=
  match code with
  | .given => .symbol key% "=" :: .word key% "given" :: .newline :: rest
  | .line value => .symbol key% ":" :: value.tokens (.newline :: rest)
  | .suite body => suiteTokens body rest

/-- The lines of a suite that has some. -/
def linesTokens {α : Type} (tokens : α → List Tok → List Tok) : List α → List Tok → List Tok
  | [], rest => rest
  | first :: others, rest => tokens first (linesTokens tokens others rest)

/-- A unit, by its name and its version. -/
def UseItem.tokens (item : UseItem) (rest : List Tok) : List Tok :=
  item.name.tokens (.number item.version :: rest)

/-- A setting. -/
def Setting.tokens (setting : Setting) (rest : List Tok) : List Tok :=
  setting.name.tokens (.symbol key% "=" :: (match setting.value with
    | .number value => .number value
    | .string bytes => .string bytes) :: rest)

/-- Settings in brackets, and nothing for none. -/
def settingTokens (settings : List Setting) (rest : List Tok) : List Tok :=
  match settings with
  | [] => rest
  | _ => inBrackets Setting.tokens settings rest

/-- A unit that a deployment uses, and the end of the line. -/
def DeploymentUse.tokens (item : DeploymentUse) (rest : List Tok) : List Tok :=
  item.key.tokens (.symbol key% "=" ::
    item.unit.tokens (settingTokens item.settings (.newline :: rest)))

/-- A deployment. -/
def DeploymentItem.tokens (item : DeploymentItem) (rest : List Tok) : List Tok :=
  item.carrier.tokens (settingTokens item.settings (match item.uses with
    | [] => .newline :: rest
    | uses => inSuite (linesTokens DeploymentUse.tokens uses (.dedent :: rest))))

/-- A goal, and the end of the line. -/
def GoalItem.tokens (item : GoalItem) (rest : List Tok) : List Tok :=
  .name key% "goal" :: item.property.tokens
    (.symbol key% "<=" :: item.bound.tokens (.newline :: rest))

/-- A part of a bound under its name, and the end of the line. -/
def PartItem.tokens (item : PartItem) (rest : List Tok) : List Tok :=
  item.name.tokens (.symbol key% "=" :: item.bound.tokens (.newline :: rest))

/-- What stands in the suite of a scheme. -/
def SchemeItem.suiteTokens (item : SchemeItem) (rest : List Tok) : List Tok :=
  .name key% "relation" :: .symbol key% "=" :: item.relation.tokens (.newline ::
    .name key% "deployment" :: .symbol key% "=" ::
      item.deployment.tokens (linesTokens PartItem.tokens item.parts
        (linesTokens GoalItem.tokens item.goals rest)))

/-- A declaration. -/
def Item.tokens : Item → List Tok → List Tok
  | .type item, rest =>
    headTokens item.exported key% "type" item.name item.naturals
      (.symbol key% "=" :: item.type.tokens (.newline :: rest))
  | .definition item, rest =>
    headTokens item.exported key% "def" item.name item.naturals
      (inBrackets Typed.tokens item.parameters (.symbol key% "->" :: item.result.tokens
        (clauseTokens key% "asks" Name.tokens item.asks (item.code.tokens rest))))
  | .protocol item, rest =>
    headTokens item.exported key% "protocol" item.name item.naturals
      (.word key% "roles" :: inBrackets RoleItem.tokens item.roles
        (inBrackets Port.tokens item.ports (match item.results with
          | .none => suiteTokens item.body rest
          | .one port => .symbol key% "->" :: port.tokens (suiteTokens item.body rest)
          | .several ports => .symbol key% "->" ::
              inBrackets Port.tokens ports (suiteTokens item.body rest))))
  | .relation item, rest =>
    let named := .name key% "relation" :: item.name.tokens
      (.name key% "of" :: item.protocol.tokens (item.code.tokens rest))
    if item.exported then .word key% "pub" :: named else named
  | .scheme item, rest =>
    let named := .name key% "scheme" :: item.name.tokens
      (.name key% "of" :: item.protocol.tokens (inSuite (item.suiteTokens (.dedent :: rest))))
    if item.exported then .word key% "pub" :: named else named

/-- Declarations in order. -/
def itemTokens : List Item → List Tok → List Tok
  | [], rest => rest
  | first :: others, rest => first.tokens (itemTokens others rest)

/-- The lines that say which units a text uses. -/
def useTokens : List UseItem → List Tok → List Tok
  | [], rest => rest
  | first :: others, rest =>
    .name key% "use" :: first.tokens (.newline :: useTokens others rest)

/-- The lines that declare the kinds of oracle message of a text. -/
def kindTokens : List KindItem → List Tok → List Tok
  | [], rest => rest
  | first :: others, rest =>
    .name key% "kind" :: first.name.withNaturals first.naturals
      (.symbol key% "=" :: first.reader.tokens (.newline :: kindTokens others rest))

/-- **The tokens of a text**, from its tree. -/
def File.tokens (file : File) : List Tok :=
  .word key% "module" :: file.name.tokens (.newline ::
    useTokens file.uses (kindTokens file.kinds (itemTokens file.items [.finish])))

end

end Quod.Frontend
