module

public import Quod.Datum.Check.Static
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
  /-- What a name stands for. -/
  | name
  | size
  | type
  /-- The statements of a definition. -/
  | code
  /-- Who holds and who says what in a protocol. -/
  | protocol
  /-- What a scheme is made of: its protocol, its relation, its deployment and its goals. -/
  | scheme
  deriving DecidableEq

/-- What a name may be the name of. -/
inductive Noun where
  | natural
  /-- A static natural or, in a bound, a part of the bounds in a line before. -/
  | part
  | type
  | kind
  | function
  | operation
  | value
  | protocol
  | role
  | unit
  | relation
  | carrier
  /-- A class of queries that a use of the deployment counts, or a setting of a use. -/
  | ofUse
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
  /-- A string holds the characters of ASCII that are shown, but for the quote and `\`, and each
  other byte as `\x` and two hexadecimal digits with small letters. -/
  | stringCharacter
  /-- A string that no quote closes on its line. -/
  | openString
  /-- A line is one suite further in, and the line before it does not end with `:`, so no suite
  starts. -/
  | noSuite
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
  /-- The version of a unit is a number. -/
  | version
  /-- A setting is a number or a string. -/
  | settingValue
  /-- The reading needs more calls than a text of its length is given (`treeOf`). -/
  | depth
  /-- The name stands for nothing of this kind here. -/
  | unknown (noun : Noun)
  /-- A new name is the name of nothing else that is in scope, or that the file or a unit
  declares. -/
  | used
  /-- What is said of a protocol has the static naturals and the ports of the protocol in scope, and
  one of them has the name of a declaration. -/
  | inScope (key : Key)
  /-- The unit is given at these versions, in increasing order, and the text asks for another. -/
  | otherVersion (versions : List Nat)
  /-- Two units, or two records of a unit, are given under one name and version, and nothing says
  which is meant. -/
  | twoUnits
  /-- Two units in use declare one type, function, operation or kind in two ways. -/
  | twoDeclarations (key : Key)
  /-- The units in use give one operator two meanings on values of the same types. -/
  | twoMeanings (function : Key)
  /-- The settings and the classes of queries of a unit that a deployment uses have different names,
  since a bound reads both of them after the key of the use. -/
  | twoSettings
  /-- A text declares its kinds of oracle message itself, and no unit owns one. -/
  | ownKind (key : Key)
  /-- What a unit owns is among what it declares, alike. -/
  | owned (key : Key)
  /-- An operator of a unit stands for a function that the unit owns, of two values and with no
  static argument. -/
  | operatorOf (function : Key)
  /-- An operation of a unit and the query of a kind have one name, where a question is asked or
  where a text declares the kind. -/
  | twoOperations
  /-- `:=` is of a name that is declared with `mut`. -/
  | fixed
  /-- A name is declared with `mut` and never updated. -/
  | neverUpdated
  /-- A name is given to a value that has one, to a part of a value or to a part of a bound, and
  nothing reads it: no part of the result would say so. -/
  | idle
  /-- `asks` lists other operations than the body asks. -/
  | asks
  /-- A size is a number, a static natural, or made of sizes by `+`, `-`, `*` and `2 ^`. -/
  | size
  /-- A difference that is not known to be a natural. -/
  | difference
  /-- A power whose base is not two. -/
  | base
  /-- A size above two to this number is made here, where each natural in it and each factor that is
  zero count as one. -/
  | large (most : Nat)
  /-- The type of a value that a loop carries has such a size before the first round, after the
  last, or where two rounds are done or two are left. -/
  | largeCarried (most : Nat)
  /-- An index that is not known to be below the length. -/
  | below
  | type
  /-- What stands here is of this class by its form: a type that a declaration takes, or the type
  of a value, of the items of a sequence or of what is compared. -/
  | ofClass (asked : TypeClass)
  /-- The number of static arguments that stand here. -/
  | statics (count : Nat)
  /-- The number of arguments that stand here. -/
  | arguments (count : Nat)
  /-- An argument of another type than the parameter's. -/
  | argument
  /-- `Oracle` stands before a kind of oracle message. -/
  | kind
  /-- The reader of a kind of oracle message is a function of two values, of a message and of what
  it is asked at, by its name and its static arguments. -/
  | reader
  /-- The reader of a kind has an answer at each question, and this function may decline. -/
  | declines
  /-- A function whose value a text takes, in code or as the answer of a kind, is one that a program
  can compute, and this one is for statements alone. -/
  | statementsAlone
  /-- What a kind sends, is asked at and answers holds no oracle message. -/
  | oracleInside
  /-- The type of an answer shows by its form that it has a value. -/
  | emptyAnswer
  /-- A type or a kind of oracle message does not depend on one of its static naturals. -/
  | constant
  | value
  /-- No unit in use gives this operator a meaning on two types that are written as those of the
  operands are. -/
  | operator
  /-- The two sides of `==`, the two branches of a choice or the items of a list have two
  types. -/
  | alike
  | truth
  | tuple
  /-- The number of parts that the tuple has. -/
  | parts (count : Nat)
  | sequence
  /-- The index of an item is made of static naturals. -/
  | staticIndex
  /-- A value has another type than what is to be given where it stands: than the head of a
  definition or of a protocol says, than a message of its kind has, than `bool` in a relation, or
  than a value beside the text is asked at. -/
  | gives
  /-- A statement of a protocol in a definition. -/
  | ofProtocol
  /-- `@` in a definition, which has no roles. -/
  | noRoles
  /-- `return` ends a body and stands nowhere else. -/
  | returnLast
  | noReturn
  /-- What a protocol returns for one result has the name of another result. -/
  | otherResult
  /-- A loop carries the `mut` names that its body updates. -/
  | notCarried
  /-- A loop of a definition collects one name. -/
  | oneCollected
  /-- A loop that updates and collects nothing. -/
  | idleLoop
  /-- The sequence that a loop reads at its round is not updated by the loop. -/
  | changing
  /-- A carried name has another type before the first round, or after a round, than the one that
  it has between two rounds. -/
  | between
  /-- The check of the datum refuses what is made here. -/
  | check (why : CheckError)
  /-- Everyone computes, and not everyone holds what is read. -/
  | notPublic
  /-- The role that computes does not hold what is read. -/
  | notHeld
  /-- `@` names one role or everyone. -/
  | someHold
  /-- What one role does is in its block or has `@`. -/
  | actor
  /-- Who computes or sends is not said, and several roles could, or everyone. -/
  | whose
  /-- A receiver is another role than the sender. -/
  | receiver
  /-- What stands here is computed by who holds it, and two roles hold it. -/
  | twoHolders
  /-- A message that is not private is to everyone else. -/
  | someHear
  /-- A private message is to one role, and neither from nor to a public verifier. -/
  | privateTo
  /-- An oracle message is to everyone. -/
  | privateOracle
  /-- A public verifier draws the coins. -/
  | drawer
  /-- The one public verifier checks. -/
  | checker
  /-- A name of one role is updated in the block of the role, and a public one outside. -/
  | updater
  /-- A role of the protocol that is called has no player. -/
  | player
  /-- The number of results of the protocol. -/
  | results (count : Nat)
  /-- A loop of a protocol collects what its rounds say or draw. -/
  | unsaid
  /-- A loop of a protocol carries nothing, and nothing in it is said, drawn, checked or called. -/
  | quietLoop
  /-- A relation is of a protocol that has one role beside a public verifier, where the verifier
  holds no input of its own. -/
  | related
  /-- A relation asks no operation. -/
  | relationAsks
  /-- The relation of a scheme is of the protocol of the scheme, and this one is of another. -/
  | relationOf (protocol : Key)
  /-- The protocol of a scheme gives no result. -/
  | verdict
  /-- A scheme holds all its code. -/
  | elsewhere
  /-- A value beside a text asks an operation. -/
  | valueAsks
  /-- A value beside a text calls a definition whose code the text does not give. -/
  | valueGiven
  /-- The setting of this name stands here, a string or a number. -/
  | setting (key : Key) (string : Bool)
  /-- No further setting stands here. -/
  | settings
  /-- One use of a line is of a transport, and none is where there is no line. -/
  | transport
  /-- A commitment is used under the name of a kind of oracle message that the description of the
  scheme's protocol declares. -/
  | commitment
  /-- A deployment uses this unit at the second version, and the text uses it at the first. -/
  | twoVersions (unit : Key) (text deployment : Nat)
  /-- A goal is of a property for which a text has a form. -/
  | property
  /-- A bound is made of naturals, of the sizes of types, of the settings and the classes of queries
  of the uses, of parts in the lines before, and of `+`, `*`, `/`, and `^` between two naturals. -/
  | bound
  /-- A bound is divided by a natural. -/
  | divisor
  deriving DecidableEq

/-- The stage that a rule belongs to. -/
def Rule.stage : Rule → Stage
  | .character | .hiddenCharacter | .indentation | .leadingZero | .closing | .opening
  | .stringCharacter | .openString => .text
  | .noSuite | .expected _ | .commaOr _ | .name | .newName | .expression | .statement
  | .declaration | .partNumber | .dropped | .twice | .comparison | .block | .blockHeld | .eventHeld
  | .unread | .version | .settingValue | .depth => .tree
  | .unknown _ | .used | .inScope _ | .otherVersion _ | .twoUnits | .twoDeclarations _
  | .twoMeanings _ | .twoSettings | .ownKind _ | .owned _ | .operatorOf _ | .twoOperations
  | .fixed | .neverUpdated | .idle | .asks => .name
  | .size | .difference | .base | .large _ | .largeCarried _ | .below => .size
  | .type | .ofClass _ | .statics _ | .arguments _ | .argument | .kind | .reader | .declines
  | .statementsAlone | .oracleInside | .emptyAnswer | .constant | .value | .operator | .alike
  | .truth | .tuple | .parts _ | .sequence | .staticIndex | .gives => .type
  | .ofProtocol | .noRoles | .returnLast | .noReturn | .notCarried | .oneCollected | .idleLoop
  | .changing | .between | .valueAsks | .valueGiven | .check _ => .code
  | .notPublic | .notHeld | .someHold | .actor | .otherResult | .whose | .twoHolders
  | .receiver | .someHear | .privateTo | .privateOracle | .drawer | .checker | .updater
  | .player | .results _ | .unsaid | .quietLoop | .related | .relationAsks => .protocol
  | .relationOf _ | .verdict | .elsewhere | .setting _ _ | .settings | .transport | .commitment
  | .twoVersions _ _ _ | .property | .bound | .divisor => .scheme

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

/-- What a computation has done where it was not refused. -/
theorem of_bind {α β : Type} {first : Except Refusal α} {next : α → Except Refusal β} {result : β}
    (accepted : first.bind next = .ok result) :
    ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first with
  | error => nomatch accepted
  | ok value => exact ⟨value, rfl, accepted⟩

end

/-! What follows is how a refusal is shown. Nothing that the kernel evaluates goes through it. -/

public section

/-- A key as the text writes it. -/
def written (key : Key) : String :=
  "`" ++ "::".intercalate ((key.name?.getD "?").splitOn ".") ++ "`"

/-- A symbol or a word as the text writes it. -/
def plain (key : Key) : String := "`" ++ key.name?.getD "?" ++ "`"

/-- A byte in a string, as the text writes it. -/
def writtenByte (byte : UInt8) : String :=
  if isPlain byte.toNat then String.singleton (Char.ofNat byte.toNat)
  else "\\x" ++ String.ofList [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)]

/-- What a token is, in words. -/
def Tok.shown : Tok → String
  | .word key | .symbol key => plain key
  | .name key | .path key => written key
  | .number value => s!"`{value}`"
  | .string bytes => "`\"" ++ String.join (bytes.map writtenByte) ++ "\"`"
  | .newline => "the end of the line"
  | .indent => "a suite indented by four spaces"
  | .dedent => "the end of the suite"
  | .finish => "the end of the text"

/-- The name of a stage. -/
def Stage.shown : Stage → String
  | .text => "text"
  | .tree => "tree"
  | .name => "name"
  | .size => "size"
  | .type => "type"
  | .code => "code"
  | .protocol => "protocol"
  | .scheme => "scheme"

/-- What a name may be the name of, in words. -/
def Noun.shown : Noun → String
  | .natural => "static natural"
  | .part => "static natural and no part of the bounds in a line before"
  | .type => "type"
  | .kind => "kind of oracle message"
  | .function => "function"
  | .operation => "operation"
  | .value => "value"
  | .protocol => "protocol"
  | .role => "role"
  | .unit => "unit"
  | .relation => "relation"
  | .carrier => "carrier of a proof (`transcript`, `channel` or `line`)"
  | .ofUse => "class of queries and no setting of a use"

/-- What is mentioned, in words: the sort of its declaration and its key. An operation of a kind is
mentioned as its kind. -/
def mentionShown : Mention → String
  | .type key => s!"the type {written key}"
  | .function key => s!"the function {written key}"
  | .operation (.declared key) => s!"the operation {written key}"
  | .kind key | .operation (.ofKind key _) => s!"the kind {written key}"

/-- What the check of the datum says. -/
def checkShown : CheckError → String
  | .scope what => s!"out of scope, {what}"
  | .type what => s!"another type, {what}"
  | .undeclared mention place => s!"not declared, {mentionShown mention} ({place})"
  | .order what => s!"out of order, {what}"
  | .role what => s!"not for this role, {what}"
  | .core key => s!"declared by the language, {written key}"
  | .provider what => s!"for the provider of a kind only, {what}"

/-- What a rule says to the author of a text that breaks it. -/
def Rule.message : Rule → String
  | .character => "no token starts with this character"
  | .hiddenCharacter => "a comment holds no character that is shown as nothing, that ends " ++
      "the line or that reorders it"
  | .indentation => "a line starts at the column of a suite around it, or four spaces further in"
  | .leadingZero => "a number is written without a zero in front"
  | .closing => "this closes no bracket of its form"
  | .opening => "nothing closes this bracket"
  | .stringCharacter => "a string holds characters of ASCII that are shown, and each other " ++
      "byte, `\"` and `\\` among them, as `\\x` and two hexadecimal digits with small letters"
  | .openString => "no quote closes this string on its line"
  | .noSuite => "no suite starts here: a line is further in only after one that ends with `:`"
  | .expected tok => s!"{tok.shown} is expected"
  | .commaOr bracket => s!"a comma or {plain bracket} is expected"
  | .name => "a name is expected"
  | .newName => "a new name is expected: no path, no word of the language and no type of it"
  | .expression => "an expression is expected"
  | .statement => "a statement is expected"
  | .declaration => "a declaration is expected: `type`, `def`, `protocol`, `relation` or " ++
      "`scheme`; the lines with `use`, and then those with `kind`, stand before the declarations"
  | .partNumber => "the number of a part is expected"
  | .dropped => "`_` stands for a part of a tuple, and a whole value takes a name"
  | .twice => "this name stands in the list before"
  | .comparison => "a comparison of a comparison is written with brackets"
  | .block => "in the block of a role stand its samples, its questions and what it computes"
  | .blockHeld => "the block says whose this is, and `@` does not"
  | .eventHeld => "the event says who holds this, and `@` does not"
  | .unread => "the tree of the text does not hold this token"
  | .version => "the version of the unit is expected, a number"
  | .settingValue => "a number or a string is expected"
  | .depth => "the text nests too deep"
  | .unknown noun => s!"no {noun.shown} has this name here"
  | .used => "this name is in use: what is new here takes another name, and a `mut` name is \
      updated with `:=`"
  | .inScope key => s!"the protocol has a static natural or a port {written key}, which is in " ++
      "scope here: this declaration and those before it have other names"
  | .otherVersion versions => "this unit is given at another version: " ++
      ", ".intercalate (versions.map toString)
  | .twoUnits => "two units, or two records of a unit, are given under this name and version"
  | .twoDeclarations key => s!"a unit in use before this one declares {written key} otherwise"
  | .twoMeanings function => s!"the operator that this unit gives for {written function} has " ++
      "another meaning on values of the same types, from this unit or from one in use before it"
  | .twoSettings => "two settings or classes of queries of this unit have one name, and a bound " ++
      "could not say which is meant"
  | .ownKind key => s!"this unit owns the kind {written key} of oracle message, and no " ++
      "deployment takes a unit that owns one: a text declares its kinds in lines with `kind`"
  | .owned key => s!"this unit owns {written key} and does not declare it, or declares it otherwise"
  | .operatorOf function => s!"this unit gives an operator for {written function}: " ++
      "`+`, `-`, `*` and `^` stand for functions that the unit owns, of two values and with no " ++
      "static argument"
  | .twoOperations => "an operation of a unit and the query of a kind have one name, and `ask` " ++
      "could not say which is meant"
  | .fixed => "only a name that is declared with `mut` is updated"
  | .neverUpdated => "this name is never updated, so it is not `mut`"
  | .idle => "nothing reads this name, and nothing else would say so: write `_` for a part of a " ++
      "tuple, or leave the line out"
  | .asks => "the body asks other operations than `asks` says"
  | .size => "a size is expected: a number, a static natural, or `+`, `-`, `*` and `2 ^` of sizes"
  | .difference => "this difference is not known to be a natural"
  | .base => "a power in a size has the base 2"
  | .large most => s!"this makes a size above 2 ^ {most}, where a static natural counts as one " ++
      "and so does zero"
  | .largeCarried most => s!"a loop carries this, and its type has a size above 2 ^ {most} " ++
      "before the first round, after the last, or where two rounds are done or two are left: " ++
      "any other static natural counts as one, and so does zero"
  | .below => "the index is not known to be below the length"
  | .type => "a type is expected"
  | .ofClass .any => "the type here, which at an index is that of the items, does not show by " ++
      "its form that it has a value: `index<n + 1>` does, and `index<n>` does not"
  | .ofClass .data => "data is expected here: it holds no oracle message, and its type shows by " ++
      "its form that it has a value, as `index<n + 1>` does and `index<n>` does not"
  | .ofClass .coin => "a type is expected here that shows by its form that its values can be " ++
      "drawn: `bool`, `index<n>` where `n` is not zero whatever its naturals are, a type that a " ++
      "unit declares so, and tuples and sequences of these"
  | .statics count => s!"static arguments are expected, {count} of them"
  | .arguments count => s!"arguments are expected, {count} of them"
  | .argument => "the parameter has another type than this argument"
  | .kind => "a kind of oracle message is expected"
  | .reader => "the reader of a kind is expected: the name of a function of two values, a " ++
      "message and what it is asked at, with its static arguments"
  | .declines => "the reader of a kind has an answer at each question, and this function may " ++
      "decline"
  | .statementsAlone => "a program computes what stands here, and this function is for " ++
      "statements alone"
  | .oracleInside => "a message, a question and an answer of a kind hold no oracle message"
  | .emptyAnswer => "the type of an answer does not show by its form that it has a value"
  | .constant => "what is declared does not depend on this natural"
  | .value => "a value is expected"
  | .operator => "no unit in use gives this operator a meaning on types that are written as " ++
      "these two are: a function is called by its name"
  | .alike => "this has another type than what stands before it"
  | .truth => "this is not true or false"
  | .tuple => "this is no tuple"
  | .parts count => s!"the tuple has {count} parts"
  | .sequence => "this is no sequence"
  | .staticIndex => "an item is read at an index made of static naturals; at a value, with \
      `sequence::item`"
  | .gives => "this has another type than what is to be given here"
  | .ofProtocol => "this stands in a protocol, and not in a definition"
  | .noRoles => "a definition has no roles"
  | .returnLast => "`return` ends a body and stands nowhere else"
  | .noReturn => "the body ends with `return`"
  | .otherResult => "this is returned for another result than the one of its name"
  | .notCarried => "this is no `mut` name that the loop updates, so the loop does not carry it"
  | .oneCollected => "a loop of a definition collects one name"
  | .idleLoop => "a loop updates or collects something"
  | .changing => "the loop updates this sequence, so its item at a round is not one value"
  | .between => "a carried name has the type between two rounds, which `carry` writes where it " ++
      "depends on the round, also before the first round and after each"
  | .check why => s!"the check of the code refuses this: {checkShown why}"
  | .notPublic => "not everyone holds this: write whose the new value is, with `@` or in the " ++
      "block of the role"
  | .notHeld => "the role that computes here does not hold this"
  | .someHold => "a value is of one role or of `all`, and this names some of the roles"
  | .actor => "one role does this: write `@` and the role, or let it stand in the block of the role"
  | .whose => "the text does not say which role this is from"
  | .twoHolders => "two roles hold this and one of them computes a part of it: " ++
      "`x @P = …` before this gives it to one"
  | .receiver => "this role is the sender"
  | .someHear => "everyone else hears a message, and the text names only some: name them all, " ++
      "or send `privately` to one role"
  | .privateTo => "a private message is to one role, and neither from nor to the public verifier"
  | .privateOracle => "an oracle message is to everyone"
  | .drawer => "the public verifier draws the coins that others see; another role samples"
  | .checker => "a check is of the one public verifier"
  | .updater => "a name of one role is updated in the block of that role, and a public one outside"
  | .player => "a role of this protocol has no player: write who plays it with " ++
      "`roles (theirs = ours)`"
  | .results count => s!"the protocol has {count} results"
  | .unsaid => "a loop of a protocol collects what its rounds say or draw: carry another value " ++
      "in a `mut` name"
  | .quietLoop => "the rounds of this loop carry nothing, and say, draw and check nothing"
  | .related => "a relation is of a protocol with one role beside a public verifier that holds " ++
      "no input alone"
  | .relationAsks => "a relation asks no operation, and this one does"
  | .relationOf protocol => s!"this relation is of {written protocol}, and not of the protocol " ++
      "of the scheme"
  | .verdict => "the protocol of a scheme gives no result: the verifier accepts where it comes " ++
      "to its end"
  | .elsewhere => "a scheme holds all its code, and this calls a definition that is `= given`"
  | .valueAsks => "a value beside a text asks no operation, and this one does"
  | .valueGiven => "this calls a definition whose code the text does not give: one that is " ++
      "`= given`, or that calls one"
  | .setting key string => s!"{written key} stands here, with a " ++
      s!"{if string then "string" else "number"}: settings have one order, and none is left out"
  | .settings => "no further setting stands here"
  | .transport => "a line has one use of a transport, and `transcript` and `channel` have none"
  | .commitment => "the protocol of the scheme has no oracle message of a kind of this name"
  | .twoVersions unit text deployment => s!"the text uses {written unit} at version {text}, " ++
      s!"and its deployment at version {deployment}"
  | .property => "a goal is of `soundness` or of `completeness`"
  | .bound => "a bound is made of numbers, static naturals, `size<T>`, settings and classes of " ++
      "queries of the uses, parts in the lines before, `+`, `*`, `/`, and `^` between two naturals"
  | .divisor => "a bound is divided by a natural"

/-- A refusal as it is shown: the line and the column, the stage and the sentence. -/
def Refusal.shown (refusal : Refusal) : String :=
  s!"{refusal.position.line}:{refusal.position.column}: {refusal.stage.shown}: " ++
    refusal.rule.message

end

end Quod.Frontend
