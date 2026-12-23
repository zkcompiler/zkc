# The language

A protocol is written once, as a text for all its roles. `Quod.Frontend` reads such a text: characters to
tokens ([`Text`](../quod/Quod/Frontend/Text.lean)) and tokens to a tree
([`Parse`](../quod/Quod/Frontend/Parse.lean)). Each reading is a total function that the kernel evaluates.
What turns a tree into definitions and descriptions has no code yet.

**Nothing that is written is ignored or guessed.** A text is accepted, and then its tree holds every token
of it in order (`tokens_of_parse`), or it is refused at one place for one reason. A reason is a rule
([`Refusal`](../quod/Quod/Frontend/Refusal.lean)); the tests name the rule, its stage and its place.

## The text

- A name starts with a letter of the English alphabet and goes on with letters, digits and `_`. `a::b` is the
  name of a declaration that a library unit gives. A text uses such a name and gives it to nothing.
- A number has no zero in front.
- A suite is indented by four spaces. Inside brackets a line goes on at any column.
- `//` starts a comment. A comment holds no control character, and none that a viewer may
  show as nothing, as the end of a line or in another order.
- `<` and `>` are brackets, and the language has no other use for them.

## The grammar

`NL` is the end of a line, and `suite` is `":" NL` with statements one suite further in.

```
file      = "module" name NL { item }
item      = [ "pub" ] ( type | def | protocol )
type      = "type" name [ nats ] "=" expr NL
def       = "def" name [ nats ] "(" [ typed { "," typed } ] ")" "->" expr
            [ "asks" "(" any { "," any } ")" ] ( "=" "given" NL | ":" expr NL | suite )
protocol  = "protocol" name [ nats ] "roles" "(" role { "," role } ")"
            "(" [ port { "," port } ] ")" [ "->" ( port | "(" port { "," port } ")" ) ] suite
nats      = "<" name ":" "nat" { "," name ":" "nat" } ">"
typed     = name ":" expr
role      = [ "public" ] name
port      = typed held
held      = "@" roles
roles     = "all" | any | "(" any { "," any } ")"
any       = name | path
pattern   = name | "(" part "," part { "," part } ")"
part      = name | "_"

statement = pattern [ held ] "=" expr NL
          | "mut" name [ held ] "=" expr NL
          | name ":=" expr NL
          | name [ held ] "<-" "sample" expr NL
          | pattern [ held ] "<-" "ask" any [ statics ] arguments NL
          | pattern "<-" "send" expr [ "from" any ] [ "privately" ] "to" roles [ "as" "oracle" expr ] NL
          | pattern "<-" "draw" expr "from" any "to" roles NL
          | ( pattern | "(" ")" ) "<-" any [ statics ] arguments
            [ "roles" "(" any "=" any { "," any "=" any } ")" ] NL
          | "guard" "@" any ( expr NL | suite )
          | name suite
          | "for" name "in" "0" ".." expr [ "carry" "(" typed { "," typed } ")" ]
            [ "collect" "(" name "=" any { "," name "=" any } ")" ] suite
          | "return" expr NL

expr      = "if" expr "then" expr "else" expr | operand { operator operand }
operand   = "not" operand | primary { "." number | "[" expr "]" }
operator  = "or" | "and" | "==" | "+" | "-" | "*" | "^"
primary   = number | "true" | "false" | any [ statics ] [ arguments ]
          | "(" expr ")" | "(" ")" | "(" expr "," ")" | "(" expr "," expr { "," expr } ")"
          | "[" expr { "," expr } "]" | "[" expr ";" expr "]" | "[" expr "for" name "in" "0" ".." expr "]"
statics   = "<" expr { "," expr } ">"
arguments = "(" [ expr { "," expr } ] ")"
```

Operators bind in the order in which `operator` lists them, the loosest first. `not` stands between `and` and
`==`. `or`, `and` and `^` group to the right, `+`, `-` and `*` to the left, and a comparison is not compared
again. Sizes, types and values share one form of expression, and the place says which of them is meant.

The suite `name suite` is the block of a role. It holds bindings, updates, samples and questions, and `@` stands
nowhere in it. A list of new names holds no name twice.
