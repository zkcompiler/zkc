module

public import Quod.Frontend.Token

/-!
# Refusals

A text that is not accepted is refused at one place and for one reason. The reason is a rule of
the language: the rule, the stage of the reading that it belongs to and the place are what a
test asks of a refusal, and the sentence that a reader is shown is said of the rule.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- The stage of the reading at which a text is refused. -/
inductive Stage where
  /-- Characters to tokens. -/
  | text
  /-- Tokens to a tree. -/
  | tree
  deriving DecidableEq

/-- A rule of the language that a text breaks. -/
inductive Rule where
  /-- A character that starts no token. -/
  | character
  /-- A comment holds a character that is not shown, or that changes the order in which the
  others are shown. -/
  | hiddenCharacter
  /-- A line starts at a column at which no suite does. -/
  | indentation
  /-- A number is written with a zero in front. -/
  | leadingZero
  /-- A closing bracket that closes no bracket, or a bracket of another form. -/
  | closing
  /-- A bracket that nothing closes. -/
  | opening
  /-- One given token stands here and no other. -/
  | expected (tok : Tok)
  /-- A list goes on with a comma or ends with this bracket. -/
  | commaOr (closing : Key)
  | name
  /-- A name that the text gives is no path and no name of a type of the language. -/
  | newName
  | expression
  | statement
  | declaration
  | partNumber
  /-- `_` stands for a part of a tuple, and a whole value is bound to a name. -/
  | dropped
  /-- One name stands twice in a list of different names. -/
  | twice
  /-- A comparison of a comparison is written with brackets. -/
  | comparison
  /-- In the block of a role stand its samples, its questions and what it computes. -/
  | block
  /-- The block of a role says whose its values are, and `@` does not. -/
  | blockHeld
  /-- The event says who holds its value, and `@` does not. -/
  | eventHeld
  /-- A token that the tree does not hold. -/
  | unread
  /-- The reading needs more calls than a text of its length is given (`treeOf`). -/
  | depth
  deriving DecidableEq

/-- The stage that a rule belongs to. -/
def Rule.stage : Rule → Stage
  | .character | .hiddenCharacter | .indentation | .leadingZero | .closing | .opening => .text
  | _ => .tree

/-- Why a text is refused, and where. -/
structure Refusal where
  position : Position
  rule : Rule
  deriving DecidableEq

/-- The stage at which a text is refused. -/
def Refusal.stage (refusal : Refusal) : Stage := refusal.rule.stage

/-- A refusal in the place of a value. -/
def refuse {α : Type} (position : Position) (rule : Rule) : Except Refusal α :=
  .error ⟨position, rule⟩

end

/-! What follows is how a refusal is shown. Nothing that the kernel evaluates goes through it. -/

public section

/-- A key as the text writes it. -/
def written (key : Key) : String :=
  "`" ++ "::".intercalate ((key.name?.getD "?").splitOn ".") ++ "`"

/-- A symbol or a word as the text writes it. -/
def plain (key : Key) : String := "`" ++ key.name?.getD "?" ++ "`"

/-- What a token is, in words. -/
def Tok.shown : Tok → String
  | .word key | .symbol key => plain key
  | .name key | .path key => written key
  | .number value => s!"`{value}`"
  | .newline => "the end of the line"
  | .indent => "a suite indented by four spaces"
  | .dedent => "the end of the suite"
  | .finish => "the end of the text"

/-- The name of a stage. -/
def Stage.shown : Stage → String
  | .text => "text"
  | .tree => "tree"

/-- What a rule says to the author of a text that breaks it. -/
def Rule.message : Rule → String
  | .character => "no token starts with this character"
  | .hiddenCharacter => "a comment holds no character that is shown as nothing, that ends " ++
      "the line or that reorders it"
  | .indentation => "a line starts at the column of a suite around it, or four spaces further in"
  | .leadingZero => "a number is written without a zero in front"
  | .closing => "this closes no bracket of its form"
  | .opening => "nothing closes this bracket"
  | .expected tok => s!"{tok.shown} is expected"
  | .commaOr bracket => s!"a comma or {plain bracket} is expected"
  | .name => "a name is expected"
  | .newName => "a new name is expected: no path, no word of the language and no type of it"
  | .expression => "an expression is expected"
  | .statement => "a statement is expected"
  | .declaration => "a declaration is expected: `type`, `def` or `protocol`"
  | .partNumber => "the number of a part is expected"
  | .dropped => "`_` stands for a part of a tuple, and a whole value takes a name"
  | .twice => "this name stands in the list before"
  | .comparison => "a comparison of a comparison is written with brackets"
  | .block => "in the block of a role stand its samples, its questions and what it computes"
  | .blockHeld => "the block says whose this is, and `@` does not"
  | .eventHeld => "the event says who holds this, and `@` does not"
  | .unread => "the tree of the text does not hold this token"
  | .depth => "the text nests too deep"

/-- A refusal as it is shown: the line and the column, the stage and the sentence. -/
def Refusal.shown (refusal : Refusal) : String :=
  s!"{refusal.position.line}:{refusal.position.column}: {refusal.stage.shown}: " ++
    refusal.rule.message

end

end Quod.Frontend
