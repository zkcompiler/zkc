# The language

A protocol is written once, as a text for all its roles. `Quod.Frontend` reads such a text: characters to
tokens ([`Text`](../quod/Quod/Frontend/Text.lean)), tokens to a tree
([`Parse`](../quod/Quod/Frontend/Parse.lean)), and a tree to what it declares
([`File`](../quod/Quod/Frontend/File.lean)): types, and definitions with their code. Each reading is a total
function that the kernel evaluates. What turns a protocol into a description has no code yet.

**Nothing that is written is ignored or guessed.** A text is accepted, and then its tree holds every token
of it in order (`tokens_of_parse`), or it is refused at one place for one reason. A reason is a rule
([`Refusal`](../quod/Quod/Frontend/Refusal.lean)); the tests name the rule, its stage and its place. Two accepted
texts that mean different things give different results: what a text gives holds the names of each head and of
what each body calls, also where the called code is given elsewhere. The
[tests of whole texts](../quod/QuodTests/Frontend/Whole.lean) leave out and replace each token of their texts in
turn; there is no proof of this for every text.

The code of each definition that an accepted text gives has passed the datum's check, and where the text gives
the code of all that it calls, the whole has passed the check that the store asks (`checked_of_elaborate`). That
the code says what the text says is compared in tests and not proved.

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

## Names

A text is read at a vocabulary, which holds the types, the functions, the operations and the kinds of oracle
message that the units declare. A declaration speaks of the declarations before it, and no two declarations have
one name. A name stands for one thing: no static natural, parameter, index or value is given a name that is in
scope, that of the declaration itself, or that of a declaration before it, of a unit or of the language (`coin`).
Only a `mut` name changes, and only by `:=`.

The names in a head are kept in what the text gives. A name that a body gives is bound in the body, and which name
it is makes no difference to what the text gives.

`y = x` gives a second name to a value that has one, and makes no statement; so does a pattern that names the
parts of a named tuple, and a part is computed where its name is read. A second name that nothing reads is
refused, and so is a `mut` that nothing updates.

## Sizes and types

A size is made of numbers, static naturals, `+`, `-`, `*` and powers of 2, and two texts of one size give one
datum. Each difference is a size by itself, at all values of the static naturals and whatever stands beside it:
`n - 1` is refused, and so are `n - 1 + 1` and `(0 - 1) * (0 - 1)`, and `n + 1 - 1` is `n`. Under `for i in 0..n`,
`n - i` is at least 1, so `n - i - 1` is a size, which is written in this order: `n - 1` is refused there too.

The types are `bool`, `nat`, `bytes`, `index<n>` (the naturals below `n`), tuples, `[t; n]`, sequences whose
type depends on the position, `[t for i in 0..n]`, `Oracle<kind<…>>`, the types of the units and the types that
the file names. Each static natural of a named type makes a difference to it.

## Definitions

A body ends with `return`, or it is one expression after the colon. Expressions are computed left to right,
what an operation or a call is given before it.

- `and`, `or` and `if` compute the operand or the branch that decides and no other. `==` compares two values of
  one type of data. `+`, `-`, `*` and `^` have no meaning on values. A static natural stands for a value of the
  type `nat`.
- `xs[e]` reads the item at an expression of static naturals that is known to be below the length. Under
  `for i in 0..n`, `xs[i]` with `n` items reads the item that the round is given.
- `ask` puts a question of a unit, or the query of a kind, `codeword::query`. `asks (…)` lists what a definition
  asks; a list that differs from what the body asks is refused, and with no list the body says it. A definition
  that is `= given` has no body here and is taken by its head.
- The code of a definition holds the whole vocabulary that the text is read at, and a slot for each definition
  that it calls, in the order in which the first calls of them are computed: `g(h(x))` has `h` before `g`. The
  names of what fills the slots stand beside the code.

A loop carries the `mut` names that its body updates, in the order in which they are declared, and collects one
name: `collect (rows = row)` is the sequence of the values of `row`. A loop that does neither is refused.
`carry (t: Table<n - i>)` writes the type of a carried name before the round `i`, where it depends on `i`.
