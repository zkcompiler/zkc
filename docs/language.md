# The language

A protocol is written once, as a text for all its roles. `Quod.Frontend` reads such a text: characters to
tokens ([`Text`](../quod/Quod/Frontend/Text.lean)), tokens to a tree
([`Parse`](../quod/Quod/Frontend/Parse.lean)), and a tree to what it declares
([`File`](../quod/Quod/Frontend/File.lean)): kinds of oracle message, types, definitions with their code,
protocols with their descriptions, relations, and schemes with their deployments and goals. Each reading is a total
function that the kernel evaluates.

**Nothing that is written is ignored or guessed.** A text is accepted, and then its tree holds every token of it in
order (`tokens_of_parse`), or it is refused at one place for one reason. A reason is a rule
([`Refusal`](../quod/Quod/Frontend/Refusal.lean)); the tests name the rule, its stage and its place. Two accepted
texts that mean different things give different results: what a text gives holds the names of each head, but for the
static naturals of a kind, and of what each body calls, and the code of each check and choice that is written in place,
also where other code is given elsewhere. The [tests of whole texts](../quod/QuodTests/Frontend/Whole.lean) leave out
each token of their texts in turn, and in the shorter texts replace each; there is no proof of this for every text. Two
texts that say one thing may give one result: a value of a body or a static natural of a kind has another name, a
message goes `to all` and not to the one other role, a part of a bound has a name, `line::queries / 1` is written
`line::queries * 1`. What a text says and what holds without it too, such as `@all` on a public value, is checked and
leaves no trace.

The code of each definition and relation and the description of each protocol that an accepted text gives have
passed the datum's checks, and where the text gives the code of all that one calls, the whole has passed the check
of code in hand (`checked_of_elaborateWith`). A scheme holds the description and the code of the protocol and the
relation that it names. Its deployment has a use for each line that the text gives it and no other, with each number
and each name of an implementation under the name of its setting (`said_of_elaborateWith`). That the code of the
definitions and the relations and the programs of the protocols mean what the text says is
[a theorem of each text](#what-a-text-says) of the repository, and not of every text. That a bound says what the text
says is compared in tests and not proved.

What a text cannot say is [listed last](#what-has-no-form-in-a-text).

## The texts of the repository

Each text is the source of what it says: the [module of its data](#the-data-of-a-text) is written from it, and what is
stated and proved of a scheme speaks of that module. A test has the kernel compare the two, and a theorem says that the
code [means what the text says](#what-a-text-says).

| Text | What it says | Its data | The test that compares | The theorem |
|---|---|---|---|---|
| [`equal_logarithm`](../schemes/QuodSchemes/EqualLogarithm/equal_logarithm.quod) | the equality of two logarithms, the whole scheme | [`Datum`](../schemes/QuodSchemes/EqualLogarithm/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/EqualLogarithm/Text.lean) | [`Meaning`](../schemes/QuodSchemesTests/EqualLogarithm/Text/Meaning.lean) |
| [`opened_entry`](../schemes/QuodSchemes/OpenedEntry/opened_entry.quod) | the opened entry, the whole scheme, which commits to a message | [`Datum`](../schemes/QuodSchemes/OpenedEntry/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/OpenedEntry/Text.lean) | [`Meaning`](../schemes/QuodSchemesTests/OpenedEntry/Text/Meaning.lean) |
| [`sum_check`](../schemes/QuodSchemes/SumCheck/sum_check.quod) | four whole schemes: sum-check of a table, a tree of products, and a circuit in two forms | [`Datum`](../schemes/QuodSchemes/SumCheck/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/SumCheck/Text.lean) | [`Meaning`](../schemes/QuodSchemesTests/SumCheck/Text/Meaning.lean) |
| [`schnorr`](../schemes/QuodSchemes/Schnorr/schnorr.quod) | the signature of Schnorr: the definitions, the protocols and the relation. Its goal is stated in Lean | [`Datum`](../schemes/QuodSchemes/Schnorr/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/Schnorr/Text.lean) | [`Meaning`](../schemes/QuodSchemesTests/Schnorr/Text/Meaning.lean) |
| [`linear`](../quod/QuodTests/Cli/Linear/linear.quod) | one round about a product in the field, a small scheme that states two goals | [`Datum`](../quod/QuodTests/Cli/Linear/Datum.lean) | [`Text`](../quod/QuodTests/Cli/Linear/Text.lean) | [`Meaning`](../demonstrandum/DemonstrandumTests/Text/Meaning.lean) |
| [`row`](../quod/QuodTests/Cli/Row/row.quod) | an oracle message of four numbers of the field, asked at a position that the verifier draws | [`Datum`](../quod/QuodTests/Cli/Row/Datum.lean) | [`Text`](../quod/QuodTests/Cli/Row/Text.lean) | [`Meaning`](../demonstrandum/DemonstrandumTests/Text/Meaning.lean) |
| [`shapes`](../quod/QuodTests/Cli/Shapes/shapes.quod) | protocols of several forms, and no scheme | [`Datum`](../quod/QuodTests/Cli/Shapes/Datum.lean) | [`Text`](../quod/QuodTests/Cli/Shapes/Text.lean) | [`Meaning`](../demonstrandum/DemonstrandumTests/Text/Meaning.lean) |
| [`random_multiple`](../schemes/QuodSchemesTests/Support/RandomMultiple/random_multiple.quod) | a claim that an element is zero, in rounds of random multiples. Its [rules](#the-rules-of-a-text) are printed too | [`Datum`](../schemes/QuodSchemesTests/Support/RandomMultiple/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/Support/RandomMultiple/Text.lean) | the same `Text` |
| [`two_rows`](../schemes/QuodSchemesTests/Support/TwoRows/two_rows.quod) | a claim on the sum of two rows of a group, with a scalar that the prover samples. Its [rules](#the-rules-of-a-text) are printed too | [`Datum`](../schemes/QuodSchemesTests/Support/TwoRows/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/Support/TwoRows/Text.lean) | the same `Text` |
| [`inverses`](../schemes/QuodSchemesTests/Support/Inverses/inverses.quod) | a claim that two elements have inverses, in one round in which the prover speaks after the coin too. Its [rules](#the-rules-of-a-text) are printed too | [`Datum`](../schemes/QuodSchemesTests/Support/Inverses/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/Support/Inverses/Text.lean) | the same `Text` |
| [`forms`](../schemes/QuodSchemesTests/Support/Forms/forms.quod) | functions and protocols that the printer of [rules](#the-rules-of-a-text) takes in ways of their own, and no scheme. Their rules are printed too | [`Datum`](../schemes/QuodSchemesTests/Support/Forms/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/Support/Forms/Text.lean) | the same `Text` |
| [`uneven_blocks`](../schemes/QuodSchemesTests/Support/UnevenBlocks/uneven_blocks.quod) | blocks of one, three and one coin, a scheme with no goal | [`Datum`](../schemes/QuodSchemesTests/Support/UnevenBlocks/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/Support/UnevenBlocks/Text.lean) | the same `Text` |
| [`late_openings`](../schemes/QuodSchemesTests/Support/LateOpenings/late_openings.quod) | openings of two oracle messages at several places of a proof, a scheme with no goal | [`Datum`](../schemes/QuodSchemesTests/Support/LateOpenings/Datum.lean) | [`Text`](../schemes/QuodSchemesTests/Support/LateOpenings/Text.lean) | the same `Text` |

The first four are [the schemes](schemes.md) of the repository, and the others are texts of the tests.

## The text

- A name starts with a letter of the English alphabet and goes on with letters, digits and `_`. `a::b` is the
  name of a declaration that a library unit gives, of the query of a [kind](#kinds-of-oracle-message), or, in a bound,
  of a class of queries or of a setting of a use. A text uses such a name and gives it to nothing.
- A number has no zero in front.
- A suite starts after a line that ends with `:`, and is indented by four spaces. Inside brackets a line goes on at any
  column.
- `//` starts a comment. A comment holds no control character, and none that a viewer may
  show as nothing, as the end of a line or in another order.
- `<` and `>` are brackets, and the language has no other use for them. `<=` is one symbol, and stands before the
  bound of a goal alone. `size` is a word before `<` in a bound, and a name elsewhere.
- A string stands between two `"` on one line, and is a sequence of bytes. A character of ASCII that prints, and the
  space, is its own byte, but for `"` and `\`. Every other byte is written `\x0a`, with two digits and small letters.
  So two strings that differ are two sequences of bytes. A comment does not start in a string.
- `use`, `kind`, `relation`, `scheme`, `of`, `deployment`, `goal` and `oracle` are words where the grammar has them, and
  names elsewhere. The other words of the grammar are no names, and `bool`, `nat`, `bytes`, `index` and `Oracle`, the
  types of the language, are the names of nothing else.

## The grammar

`NL` is the end of a line. `suite` is `":" NL` with statements one suite further in, and `lines( … )` is `":" NL` with
the lines between the brackets one suite further in. Neither is empty.

```
file      = "module" name NL { "use" any number NL } { kind } { item }
kind      = "kind" name [ nats ] "=" expr NL
item      = [ "pub" ] ( type | def | protocol | relation | scheme )
type      = "type" name [ nats ] "=" expr NL
def       = "def" name [ nats ] "(" [ typed { "," typed } ] ")" "->" expr
            [ "asks" "(" any { "," any } ")" ] ( "=" "given" NL | ":" expr NL | suite )
protocol  = "protocol" name [ nats ] "roles" "(" role { "," role } ")"
            "(" [ port { "," port } ] ")" [ "->" ( port | "(" port { "," port } ")" ) ] suite
relation  = "relation" name "of" any ( ":" expr NL | suite )
scheme    = "scheme" name "of" any lines( "relation" "=" any NL
            "deployment" "=" any settings ( NL | lines( used { used } ) )
            { name "=" expr NL } { "goal" any "<=" expr NL } )
used      = name "=" any number [ settings ] NL
settings  = "(" any "=" ( number | string ) { "," any "=" ( number | string ) } ")"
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
operator  = "or" | "and" | "==" | "+" | "-" | "*" | "/" | "^"
primary   = number | string | "true" | "false" | any [ statics ] [ arguments ]
          | "(" expr ")" | "(" ")" | "(" expr "," ")" | "(" expr "," expr { "," expr } ")"
          | "[" expr { "," expr } "]" | "[" expr ";" expr "]" | "[" expr "for" name "in" "0" ".." expr "]"
statics   = "<" expr { "," expr } ">"
arguments = "(" [ expr { "," expr } ] ")"
```

From the loosest to the tightest, the operators are `or`, `and`, `not`, `==`, `+` and `-`, which bind alike, `*` and
`/`, which bind alike, and `^`. `or`, `and` and `^` group to the right, `+`, `-`, `*` and `/` to the left: `a + b - c`
is `(a + b) - c`. A comparison is not compared again, and `not` at its right side stands in brackets, `x == (not y)`.
Sizes, types, values and bounds share one form of expression, and the place says which of them is meant. `/` has a
meaning in a bound alone.

The suite `name suite` is the block of a role. It holds bindings, updates, samples and questions, and `@` stands
nowhere in it. A list of new names holds no name twice.

## Units

`use arithmetic 1` says that the text uses the unit `arithmetic` at its version 1. The units in use give the text its
vocabulary, beside [the kinds of oracle message](#kinds-of-oracle-message) that the text itself declares: the types,
the functions, the operations and the kinds of oracle message that they declare, those among them that a unit needs
from another one, in one order whatever the order of the lines. A text says nothing else of a unit. What a unit
declares is data that is given beside the text
([`UnitData`](../quod/Quod/Datum/Unit.lean)). Where the declarations of a unit depend on numbers, as those of a
line on the width of a slot, the unit is given at its numbers, and a line with `use` does not say them. A deployment
does ([Schemes](#schemes)), and the reader does not compare its numbers with those at which the unit is given.

A second line with `use` for one unit is refused. So is a unit that is not given, or is given at other versions alone,
and a name and version under which two units are given. A unit by itself declares whatever its declarations name, also
what is another unit's, and whatever it owns, or it is refused, whatever stands beside it. A unit that owns a kind of
oracle message is refused: no deployment takes one, and a text declares its kinds itself. Two units are refused that
declare one type, one function, one operation or one kind in two ways. One name may stand for one of each, and the
place in the text says which is meant.

What the units of an accepted text declare, together with the kinds of the text, passes the check of a vocabulary,
whatever else the text declares (`vocabulary_of_elaborateWith`).

A text is not asked which unit owns a declaration: it may use `group` alone, which declares the field too, and two
units that declare one function alike. Closing a deployment asks that of the units in it
([`UnitData.together`](../quod/Quod/Datum/Joined.lean)), and the assembly of a goal has one owner for each declaration
([`Ownership.valid`](../demonstrandum/Demonstrandum/Statement/Ownership.lean)).

### The operators of a unit

The functions of a unit that a text writes `+`, `-`, `*` and `^` are said by the record of that version of the unit
([`UnitRecord.operators`](../quod/Quod/Datum/Unit.lean)), which is found by the name and the version among the records
beside the text. A unit that has no record there has no operators, and nothing else beside a text gives it one. An
operator stands for a function that the unit owns, of two values and without a static argument, or the line with `use`
is refused. So is that line where two records have the name and the version of the unit, and so are units that give one
operator two meanings on values of the same types, however the units write these types. In an accepted text an operator
stands for a function that the units declare, and for one alone on two values of given types (`sound_of_usingAll`).

Which function an operator of a text stands for is found by the types of the two operands as they are written, as the
type of an argument is compared with that of a parameter. Where a unit gives `+` on `[index<i + 1> for i in 0..2]`, two
values of the type `[index<2 ^ i> for i in 0..2]` have no `+`, though the two are one type of values: the operator is
refused there, and so is the call of the function by its name.

In the library, `+`, `-` and `*` of `arithmetic` are the sum, the difference and the product of two values of the field
([`Arithmetic.operators`](../library/QuodLibrary/Arithmetic/Datum.lean)). Those of `prime_group` are the sum and the
product of two scalars, the sum of two elements, and the multiple of an element by the scalar on its left
([`PrimeGroup.operators`](../library/QuodLibrary/PrimeGroup/Datum.lean)).

Two functions of `arithmetic` have no operator. `field::inv(x)` is the inverse of `x`, and zero where `x` has none.
Modulo a prime only zero has none. No element is refused, so an interpolation gives a value even where two of its places
are equal. Whether `x` has an inverse is what `x * field::inv(x) == field::of(1)` says, and a verifier that divides by
what a prover sent is to ask it.

`field::of(n)` is the element that the natural `n` is. A number in a text is a natural, and no unit of the library has
an operator on a natural and a value of the field, so twice `x` is `field::of(2) * x`. The function takes any value of
the type `nat`: a number, a parameter, a static natural or the index of a loop. No unit has an operator on two of these,
so `field::of(x + 1)` is refused at the operator. The core has functions for their sum and their product, `nat::add` and
`nat::mul`, so the element of `x + 1` is `field::of(nat::add(x, 1))`. It has none for a difference. What a text computes
from static naturals alone can be a [size](#sizes-and-types), which has differences and powers of 2: with
`def element<n: nat>() -> field: field::of(n)` the element of `n - i - 1` under `for i in 0..n` is
`element<n - i - 1>()`.

The unit `group` says `+` and `*` for the sum of two elements and the multiple of one
([`Group.operators`](../library/QuodLibrary/Group/Datum.lean)). What is done with two scalars is of `arithmetic`, which
a text uses beside it. The unit is in no catalogue and has no record in the library: its functions take values of the
arithmetic's field, and a unit of a catalogue knows only of the types that it supplies itself what they stand for. So
[the records](../schemes/QuodSchemesTests/Support/Units.lean) beside which `just data` and `just path` read the texts of
the schemes (`textRecords`) have one of this unit, with these operators, beside those of the library.

The operators are in no bytes, so no digest of the language, of a program, of an instance or of a release tells a
record from one with other operators. The operators of a unit stand in the module of its declarations. The native cases
rest on that module, so their index has a digest of its definitions. So `just check` finds that the operators are
others and asks for `just cases`, and it does not judge them. What refuses a wrong one:

| What is wrong | What refuses it |
|---|---|
| the record of `arithmetic` has two of the functions under its operators exchanged, and the data of the texts is written again | the law of the unit, `operator_law` in [`Arithmetic`](../library/QuodLibrary/Arithmetic/Unit.lean): over the meaning of the unit, at every two values, the function under `+` gives the sum by the operation of the type, the one under `-` the difference, and the one under `*` the product |
| the same, and the data of the texts is as it was | the test of the [data of a text](#the-data-of-a-text): the kernel finds that the text gives other values |
| two functions of `prime_group` are exchanged | the law of this unit, `operator_law` in [`PrimeGroup`](../library/QuodLibrary/PrimeGroup/Unit.lean), for its four operators, at every two scalars and two elements |
| the functions under the two operators of `group` are exchanged | the law of this unit, `operator_law` in [`Group`](../library/QuodLibrary/Group/Spec.lean), for its two operators. The reader refuses the text of the signature of Schnorr too, at an operator, since the two functions take values of different types |
| a record says an operator for a function that its unit does not own, or for one that is not of two values | the reader, at the use of the unit. A test of [the records](../schemes/QuodSchemesTests/Support/Units.lean) refuses it too (`operated`), whether a text uses the unit or not |
| a text writes an operator that no record of a unit in use has for the types of the two operands as they are written | the reader, at the operator |

## Kinds of oracle message

A text declares a kind of oracle message by the function that reads a message of it:

```
kind entries = sequence::item<4, nat>
kind codeword<k: nat, width: nat> = sequence::item<2 ^ k, [field; width]>
```

A reader takes a message and what it is asked at, and gives the answer. So its two parameters and its result are the
types of a message, of a question and of an answer, and the line does not say them: a message of the first kind is four
naturals, a question is a position among them, `index<4>`, and an answer is a natural. A
[protocol](#protocols) sends a message with `as oracle entries`, and asks one with `entries::query`.

The reader is a function of the language or of a unit in use, with its static arguments, and no definition of the text,
whose code no vocabulary holds. It has a value at each question, so a function that may decline is refused, and it is
no function that statements alone have. A message, a question and an answer hold no oracle message. The type of an
answer shows by its form that it has a value whatever the static naturals of the kind are: `index<n + 1>` does, and
`index<n>`, which is empty at zero, does not. Each static natural of the kind makes a difference to an argument of the
reader, so `n` cannot stand in `k + 0 * n` alone; this is asked of a line, and the check of a vocabulary does not ask
it of a kind that is written in Lean. A line that breaks one of these rules is refused at the reader or at the natural.
A type of [another class](#sizes-and-types) than the reader takes is refused where it stands.

The lines stand after those with `use` and before every other declaration, so all declarations of a text have one
vocabulary. A line does not have the types that the text names, and writes them out. A kind has its name like any other
declaration ([Names](#names)), and no `pub`. A text that uses a unit which names a kind has this kind, and declares no
other one of the name. Nor does it declare a kind `entries` where a unit in use has an operation `entries::query`: `ask`
could not say which is meant.

A kind has no meaning of its own: what an answer is, its reader says. This is why a text can declare one, and no
primitive type, primitive function or operation, whose meanings are given in Lean. The kinds of an accepted text are
those of its lines, in their order. Each has the name of its line, as many static naturals and the reader that the line
names, and the vocabulary has it under its name (`kinds_of_elaborateWith`).

## Names

A declaration speaks of the declarations before it, and no two declarations have one name. A name that a text gives
stands for one thing: no static natural, parameter, role, port, result, index or value is given a name that is in
scope, that of the declaration itself, or that of a declaration before it, of a unit or of the language (`coin`). Only
a `mut` name changes, and only by `:=`.

The names in a head are kept in what the text gives; of the static naturals of a kind, their number is kept. A name
that a body gives is bound in the body, and which name it is makes no difference to what the text gives.

`y = x` gives a second name to a value that has one, and makes no statement; so does a pattern that names the
parts of a named tuple, and a part is computed where its name is read. A second name that nothing reads is
refused, and so is a `mut` that nothing updates.

## Sizes and types

A size is made of numbers, static naturals, `+`, `-`, `*` and powers of 2, and two texts of one size give one
datum. Each difference is a size by itself, at all values of the static naturals and whatever stands beside it:
`n - 1` is refused, and so are `n - 1 + 1` and `(0 - 1) * (0 - 1)`, and `n + 1 - 1` is `n`. Under `for i in 0..n`,
`n - i` is at least 1, so `n - i - 1` is a size, which is written in this order: `n - 1` is refused there too.

The numbers in a size are computed when the text is read, so no size is taken that is above `2 ^ 65536`. A static
natural counts as one there, and so does zero: `2 ^ n` is a size, and `2 ^ 65537`, `2 ^ (n + 65536)` and
`(2 ^ 65536) * (2 ^ 65536)` are refused. Under `for i in 0..n` the items or rounds before this one count as one, and so
do those after it, so `i` counts as 1 and `n - i` as 2, whatever `n` is. What a loop carries is asked also before the
first round, after the last, and where two rounds are done or two are left. And where a declaration is used, its types
are asked at the static arguments: what a type stands for, what a definition takes and gives, and what a protocol
takes, gives and says. The sizes in the body of a definition are not asked at a use.

The types are `bool`, `nat`, `bytes`, `index<n>` (the naturals below `n`), tuples, `[t; n]`, sequences whose
type depends on the position, `[t for i in 0..n]`, `Oracle<kind<…>>`, the types of the units and the types that
the file names. Each static natural of a named type makes a difference to it.

A function, an operation or a kind of oracle message that takes a type says of which class the type is
([`TypeClass`](../quod/Quod/Datum/Vocabulary.lean)):

- Any type that it takes shows by its form that it has a value whatever the static naturals are: `index<n + 1>` does,
  and `index<n>`, which is empty at zero, does not. So `xs[0]` is refused where the items of `xs` are of the type
  `index<n>`. The form decides: `[index<n>; n]` is refused too, which has a value at every `n`.
- *Data* holds no oracle message besides. What is sent as it is or in private is data, and so is what `==` compares.
- The values of a type of *coins* can be drawn: `bool`, `index<e>` where `e` is never zero, a type that its unit
  declares so, and tuples and sequences of these. `draw`, `sample` and `size` take such a type.

A type of another class is refused where the text writes it, and at the value, the index or the operator where the text
writes none.

## Definitions

A body ends with `return`, or it is one expression after the colon. Expressions are computed left to right,
what an operation or a call is given before it.

- `and`, `or` and `if` compute the operand or the branch that decides and no other. `==` compares two values of
  one type of data. A number and a static natural stand for values of the type `nat`, and a string for its bytes, of
  the type `bytes`.
- `+`, `-`, `*` and `^` stand for functions of the units in use, and the types of the two operands say which. With
  the [operators](#the-operators-of-a-unit) of `arithmetic` and `group`, `z * g` is `field::mul(z, g)` of two values of
  the field, and `group::scale(z, g)` where `g` is of the group. The code is the same as with the name of the function.
  An operator that no unit in use gives for the two types as they are written is refused. There is no negation of a
  value.
- `xs[e]` reads the item at an expression of static naturals that is known to be below the length. Under
  `for i in 0..n`, `xs[i]` with `n` items reads the item that the round is given.
- `ask` puts a question of a unit, or the query of a kind, `codeword::query`. `asks (…)` lists what a definition
  asks; a list that differs from what the body asks is refused, and with no list the body says it. A definition
  that is `= given` has no body here and is taken by its head.
- The code of a definition declares what the definition mentions and what one of these declarations mentions in turn,
  and nothing else of the vocabulary of the text. So a unit that a text uses besides changes no code that does not
  mention it. The code has a slot for each definition that it calls, in the order in which the first calls of them are
  computed: `g(h(x))` has `h` before `g`. The names of what fills the slots stand beside the code.
- `Def.least` gives any definition with these declarations alone, and `Description.least` and `Resolved.least` do the
  same. Two headers under which the check passes one body have the same least one where one vocabulary holds both
  (`Def.least_eq`). Checked code in hand means the same with its least headers (`meaning_least`), and it means the same
  at every deployment that has its declarations and gives its functions the same meanings,
  [whatever other units stand there](composing-code.md#the-units-that-stand-beside-code).
- The vocabulary of a definition declares each operation that its own interface, a slot or a package lists,
  performed or not ([the rule](composing-code.md#listing-an-operation)). A text lists only what its units, its lines
  with `kind` and the language declare. Data that is written by hand is refused for an operation without a declaration.

A loop carries the `mut` names that its body updates, in the order in which they are declared, and collects one
name: `collect (rows = row)` is the sequence of the values of `row`. A loop that does neither is refused.
`carry (t: Table<n - i>)` writes the type of a carried name before the round `i`, where it depends on `i`.

## The functions of the language

Beside the functions of the units in use a text has these, which the [core](../quod/Quod/Datum/Core.lean) of the
language declares. Their static naturals stand before the type of an item.

| Function | Type | Meaning |
|---|---|---|
| `x == y` | `(T, T) -> bool`, for a type `T` of data | whether the two values are equal |
| `bool::or`, `bool::and` | `(bool, bool) -> bool` | of two values that are both computed, where `or` and `and` [compute what decides](#definitions) |
| `bool::not` | `(bool) -> bool` | |
| `nat::add`, `nat::mul` | `(nat, nat) -> nat` | the sum and the product |
| `nat::lt` | `(nat, nat) -> bool` | whether the first is below the second |
| `bounded::natural<n>` | `(index<n>) -> nat` | the position as a natural |
| `bounded::is<n>` | `(nat, index<n>) -> bool` | whether the natural is the position |
| `bounded::add<m, n>` | `(index<m>, index<n>) -> index<m + n>` | the sum |
| `bounded::left<m, n>` | `(index<m>) -> index<m + n>` | the same position |
| `bounded::pair<n, k>` | `(index<n>, index<k>) -> index<n * k>` | the first times `k`, and the second |
| `bounded::split<n, k>` | `(index<n * k>) -> (index<n>, index<k>)` | the quotient and the remainder by `k` |
| `bounded::reverse<n>` | `(index<n>) -> index<n>` | `n - 1 - i` |
| `bounded::bits<n>` | `(index<2 ^ n>) -> [bool; n]` | the bits, the lowest first |
| `xs[e]` | | the item at a position known statically |
| `sequence::item<n, T>` | `([T; n], index<n>) -> T` | the item at a position of the run |
| `sequence::update<n, T>` | `([T; n], index<n>, T) -> [T; n]` | one item replaced |
| `sequence::append<m, n, T>` | `([T; m], [T; n]) -> [T; m + n]` | the first, then the second |
| `sequence::chunks<n, k, T>` | `([T; n * k]) -> [[T; k]; n]` | `n` rows of `k` |
| `bytes::concat` | `(bytes, bytes) -> bytes` | the bytes of the first, then those of the second |
| `format::write<p, T>` | `(T) -> bytes`, for a type `T` of data | a value as bytes, in the format at the profile `p` |
| `bounded::of<n>`, `format::read<p, T>`, `coin::decode<T>` | a case of a variant, which [no expression of a text opens](#what-has-no-form-in-a-text) | the natural as a position, where it is below `n`; a value back from bytes, for a type `T` of data; the coin that bytes reduce to, for a type `T` of coins |

Sizes are sums, products and powers of two. Positions and sequences follow them. The static naturals of a function name
the sizes in the order of the values that carry them, the outer first: `bounded::pair<n, k>` takes a position below `n`
and a position below `k`, `bounded::split<n, k>` returns that pair, and `sequence::chunks<n, k, T>` returns `n` rows of
`k` items. Code that takes the rows of a level, splits a position and pairs it again writes the three calls at one pair
of static naturals. A product of sizes is one size in either order, so the order is a convention of the declarations.

A difference of two naturals and a division of a natural with no bound are not declared: each comes with its first use,
in a form whose result type says where it has no answer. A position that is already below a product divides by
`bounded::split`.

## Protocols

```
module schnorr

def check(h: group, a: group, c: field, z: field) -> bool:
    return group::exp(group::generator(), z) == group::mul(a, group::exp(h, c))

protocol schnorr roles(P, public V)(h: group @all, x: field @P):
    r @P <- sample field
    a <- send group::exp(group::generator(), r) to V
    c <- draw field from V to P
    z <- send field::add(r, field::mul(c, x)) to V
    guard @V check(h, a, c, z)
```

**Who holds a value.** `@P` says that `P` computes a value and holds it, and so does the block of `P`. `@all`,
or neither, says that everyone computes it, which takes values that everyone holds. A message is held by
everyone, and a private one by its sender and its receiver. `b @P = y` marks a name for a value that `P` holds,
and makes no step. A `mut` name is updated where it is held: in the block of its role, or outside of every block.
Where a loop gives the items of a sequence that two roles hold, one of them takes the items: `b @P = a` before
the loop says which.

**Messages.** `send e from P to V` is from `P`; without `from` it is from the one role that holds all that `e`
reads, and it is refused where that is no role or several. A message is to everyone else: with more than two
roles, `to` names all of them or is `all`. A `privately` sent message is to one role, and no public verifier
sends or gets one. `as oracle codeword<n, t>` sends an oracle message. `draw t from V to P` is a coin of a public
verifier, of a type whose values [can be drawn](#sizes-and-types).

**Checks.** `guard @V` is of the one public verifier and reads what everyone holds. `guard @V f(…)` tells the
definition `f`. Another expression, or a suite, is made a definition: its static arguments are those of the
protocol and, for each loop around it, the rounds done and the rounds left; its arguments are the values that it
reads, in the order in which they were bound. A choice between two expressions is made one in the same way.

Everyone computes the arguments that `guard @V f(…)` gives the definition `f`, and the decision alone computes the rest
of a check. So where a function of a unit has no value at some arguments, it makes a difference how a check is written.
With an `inverse` that has none at zero, the prover stops at `guard @V near(inverse(h), a, h)` where `h` is zero, and
sends no message after it, and it goes on after `guard @V inverse(h) * a == h`. No unit of the library has such a
function: `field::inv` gives zero at zero.

**Loops.** A loop carries its `mut` names, each held as before the loop. `collect (point = c)` is the sequence of
what the rounds say or draw under the name `c`, which everyone takes out of the transcripts after the loop. A
private value of the rounds is not collected, and neither is a result of a call: whoever holds it keeps it in a `mut`
sequence that grows by an item a round, `nonces := sequence::append<i + 1, 1, field>(nonces, [k])`. A loop that
carries nothing and in which nothing is said, drawn, checked or called is refused.

**Calls.** `(s, t) <- rounds<n>(claim, table) roles (P = A)` names the players as theirs `=` ours. A role without
an entry is played by the role of the same name, and is refused where there is none. An argument is computed by
whoever holds the port: everyone, or the player of its role. `() <- …` stands for a protocol without results. Of
several results, a name that nothing reads is refused, and `_` stands for it.

A role that is called and has no port there starts with an empty tuple, and so does the claim where the protocol
called has no port `@all`. The text has no place to write one. It is the empty tuple with which the player of the
role, or everyone, starts here, where that has no port; and else one that the player, or everyone, computes for the
call. No value that the text names is taken for it.

**Ports and results.** The ports of one holder are one value: the port itself, or a tuple of several. The same
holds for the results. An empty tuple stands for a holder without ports or results. The names of the ports and of
the results are kept in what the text gives.

`return` lists the results in the order of the head. A body may give a value the name of the result that it returns
it for. `return (a, b)` under a head `-> (b: …, a: …)` is refused, since `a` is there the name of another result.

## Relations

```
relation Zero of Opening:
    nought = 0
    zeros = (values[0] == nought and values[1] == nought and values[2] == nought
        and values[3] == nought)
    return if claim then zeros else false
```

A relation says which witnesses are witnesses of a claim of a protocol. It is code of two parameters: the claim, which
is what everyone is given at the ports of the protocol, and the witness, which is what its one role beside the public
verifier is given. The body reads the ports and the static naturals of the protocol by their names, gives `true` or
`false`, and asks no operation. It is checked as code that runs, and so calls no function that nothing implements,
which a unit may declare for statements alone. A protocol with more roles, without a public verifier, or whose verifier
is given something alone, has no relation in a text. A relation is not called, and a scheme alone names it.

## Schemes

```
scheme Entry of Opening:
    relation = Zero
    deployment = line(purpose = "\x03", format = 0):
        line = transport 1 (slot = 32, hash = "sha2-256.mgf1")
        entries = tree 1 (digest = 32, hash = "sha2-256.mgf1")
    lines = line::queries + 4
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    hashes = entries::queries + 6
    roots = line::queries * 2 + 2
    collision = 1 / 2 ^ 256
    goal soundness <= lines * guess + hashes * (3 * hashes + roots) * collision
    goal completeness <= 0
```

A scheme says what is claimed of a protocol and how the protocol is deployed. It names a protocol without results and a
relation of this protocol, and the text gives the code of all that the two call. The static naturals of the scheme are
those of the protocol. They are in scope here as in a relation, so neither the scheme nor a declaration before it has
the name of one. Nothing else in the text speaks of a scheme.

**The deployment** is data that the author chooses ([`Deployment`](../quod/Quod/Datum/Deployment.lean)). The carrier
says how a proof reaches the verifier. With `transcript(format = 0)` the proof is the transcript, given whole. With
`channel(format = 0)` the verifier hears the prover as it speaks. With `line(purpose = "\x03", format = 0)` the proof
is chunks, and the coins are drawn from a line that starts at the purpose. `format` is the profile in which values are
written as bytes.

Each line under the carrier uses a unit: a key for the use, the unit at its version, and what the use gives the unit.
What a unit asks for is in its record ([`UnitRecord`](../quod/Quod/Datum/Unit.lean)), which is given beside the text:
first a number for each of its settings, by name and in the order of the record, and then `hash = "…"` for each
function on bytes that the unit leaves open, the name of what computes it. A text may leave out what computes the
functions of a use, all of it, and the deployment is closed only when it is there
([`DeploymentChoices.close`](../quod/Quod/Codec/Deployment.lean)).

What a use is in the deployment is the part of its unit. The transport of a line is the use whose unit is a transport:
a line has one, and the other carriers have none. A commitment is used under the key of the kind of oracle message that
it serves: `entries = tree 1 ( … )` says that the messages of the kind `entries` are sent as roots of this tree, and
`entries::queries` is the class of the queries of its hash. The [description](#what-a-description-holds) of the scheme's
protocol declares this kind, as it does where the protocol, or one that it calls, sends a message of the kind or takes
one. Otherwise the commitment is refused, also where the text declares the kind. The deployment holds the kind whole, as
the description has it, so what a kind is stands in the digest of an instance. A text may leave out the commitment to a
kind. The deployment then has no such kind, and the scheme has no instance there. Two uses have two keys, and the order
of the lines makes no difference. A unit that a deployment uses need not stand in a line with `use`, which gives a text
the names of a unit. Where it does, the deployment has it at the version of that line, or it is refused. The key of a
use is a name of the deployment alone, and may be the name of something else that the text declares.

The reader asks nothing of the units of a deployment together. Closing asks whether they stand together
([`UnitData.together`](../quod/Quod/Datum/Joined.lean)). Two uses of one unit, at one version or at two, are refused
where the unit declares under its own name, and stand together where it declares under the keys of its uses, as a tree
does. The programs of a scheme are generated and checked in what the units of its deployment declare
([`CheckedScheme.deployed`](../demonstrandum/Demonstrandum/Statement/Published/Scheme.lean)). So a scheme has an
instance only where these units have each declaration that its protocol, its relation or what they call declares, as the
text has it. A unit that the text uses and none of these mentions needs no line in the deployment.

The reader asks no range of a number. Closing a deployment asks whether each unit takes the numbers of its uses, and a
scheme has an instance only where its coins can be drawn from a slot of the line. Any string is taken as the name of
what computes a function, by the reader and at the closing. The command `erat` refuses to run a deployment that names a
function which it does not have.

A text does not say how many coins a block has: whoever closes the deployment gives that number. Nor does it say the
digests that fix the version of a unit or an instance, which are computed.

**A goal** claims a property of the scheme, `soundness` or `completeness`, up to an error, its bound. A scheme has at
most one goal of each property. A bound is made of numbers, of the static naturals of the protocol, and of these:

- `line::queries` is how many queries of the class `queries` the player may make at the use `line`. The record of a
  unit says its classes.
- `line::slot` is the number that the deployment gives the use `line` for its setting `slot`. The name of an
  implementation is none. A unit of which two settings or classes have one name is refused in a deployment.
- `size<T>` is how many values the type `T` has, where `T` is a type of which a verifier can draw a coin: `bool`,
  `index<n>` where `n` is not zero whatever its naturals are, a type that a unit declares so, as the library does
  `field`, and tuples and sequences of these. It is written over the static naturals alone. A guess of a coin is one in
  the size of its type, so the bound of a scheme over a group reads `size<field>`. `size<group>` is refused. It would
  count the elements of the group, which need not be the order of a generator, and a text has a name for neither.

`+` and `*` are of any two bounds, `^` of two naturals, and `/` divides by a natural. A natural is what is written with
no class and no `/`. `a / b` is a ratio where `a` is a natural, and else it is `a * (1 / b)`. There is no `-`.

**A part of the bounds** can have a name, in a line of its own between the deployment and the goals:

```
    lines = line::queries + 4
    guess = 1 / size<field>
    goal soundness <= lines * guess
    goal completeness <= 0
```

The name is that of no static natural, use or other part, and of no declaration before the scheme. The words
`relation`, `deployment` and `goal` begin the other lines of a scheme and are the names of no part. A bound is read with
the names of parts in it written out, each as what its expression is and not as the characters: `lines` is one factor
here. So the data has a part as often as the bound reads it, and parts that each read the one before twice give data
that doubles with every line. A part is over those before it, and one that no part after it and no goal reads is
refused. A type reads static naturals alone: `size<index<k>>` is refused where `k` is a part, and so is an index in a
type that has the name of a part. The data of the text holds neither these names nor the order of their lines.

**The numbers of a scheme** are the settings and the sizes that its goals read. No program takes them as a static
natural. The data lists each once, in the order in which the goals read them with the names of parts written out
([`Number`](../quod/Quod/Datum/Goal.lean)): a size by its type, and a setting by the key of the use and the place that
the record of the unit has for it. An error reads the first of them as the parameter after the last static natural. So
the goal is the same datum whatever the field is and however wide the slots are.

A goal is published at the static naturals alone
([`GoalPublished`](../demonstrandum/Demonstrandum/Statement/Published/Goal.lean)), at which an error that reads a
number of the scheme has no value. So `just path` finds a goal with such a bound incomplete, and a scheme whose goals
are to be published writes these numbers out.

The reader does not ask whether a bound holds, nor whether a divisor is zero. At static naturals at which one is, as
in `1 / 0`, the bound has no value, and no model covers the goal
([`Model.covers`](../demonstrandum/Demonstrandum/Statement/Coverage.lean)).

## What a description holds

A description declares what it mentions, as the code of a definition does. So a scheme declares the kinds of oracle
message of its own protocol, and those of another protocol of the text ask nothing of its deployment. A description has
a slot for each definition that it calls and for each that is made of a check, a choice or a collected name, in the
order in which the first calls of them are computed.
Statements are computed in the order of the text. The arguments of a call and the results are computed left to right,
whoever holds them, and what an operation or a call is given before it. The definition that collects a name stands
after what the body of its loop calls. The protocols called are numbered in the same way. The names of what fills the
slots, or the code of what has no name, stand beside the description.

## The data of a text

A proof speaks of data in Lean and of no text. The data that a text gives is printed as a module of Lean that stands
beside the text: the text [`linear.quod`](../quod/QuodTests/Cli/Linear/linear.quod) has its data in
[`Datum.lean`](../quod/QuodTests/Cli/Linear/Datum.lean), and so has [each text of the
repository](#the-texts-of-the-repository). `just data` writes these modules, and nobody edits them, so the limit on the
lines of a source does not hold of them. The texts of the schemes and of their tests are read beside [one list of units
and one of records](../schemes/QuodSchemesTests/Support/Units.lean) (`textUnits`, `textRecords`). A module declares the
digest, the kinds of the text and the vocabulary, and then what the definitions, the protocols, the relations and the
schemes give, of each sort in the order of the text:

| Name | Value |
|---|---|
| `fileDigest` | the SHA-256 of the file |
| `entries.kind`, for a kind of oracle message `entries` | the kind that the line declares |
| `linear.vocabulary`, for the text `module linear` | what the units in use declare, and the kinds of the text |
| `check.code`, for a definition or a relation `check` | its code, with the declarations that it mentions |
| `Round.description`, for a protocol `Round` | its description, with those that it mentions |
| `check.linked`, `Round.linked` | the same with everything that it calls |
| `Entry.stages`, `Entry.relation`, `Entry.choices` and `Entry.goals`, for a scheme `Entry` | its stages and its relation with everything that they call, what it chooses of the deployment, and its goals |
| `Entry.numbers`, for a scheme with such numbers | the numbers that its goals read after the static naturals |
| `Entry.scheme` | the scheme, one record of these ([`Scheme`](../quod/Quod/Description/Scheme.lean)) |

A definition that is `= given` has no code and so no data, and what calls it has no `.linked`. The head of the module
names both. The lines with `use` and the names of types have no data of their own.

The programs of the roles are no part of the module: the projection of the printed protocol gives them. The opened entry
takes them from there in its module [`Generated`](../schemes/QuodSchemes/OpenedEntry/Generated.lean), and the proofs of
the scheme say what they do.

**The kernel ties the two.** A [test of each text](#the-texts-of-the-repository) reads the file. It takes the text as
the numbers of its characters, and the kernel finds that these are the characters of the string that Lean reads from
the file. Then it finds that under each of its names the text gives the values that the module declares there. The test
also asks that the module is, word for word, the one that is written from the text. So nothing rests on the printer:
where it writes another value, or a value under another name, the test fails. That the data says what the text means is
another question. Of the code of the definitions and the relations and of the programs of the protocols [it is
proved](#what-a-text-says), and of the schemes it rests on the frontend.

Lake builds the test again when what the module gives its importers changes. So in a tree that was built before, two
changes build no test. One is of the file of the text alone. `just check` finds it [with no
build](development.md#the-checks-of-just-check). The other is of a comment or of a private declaration that is written
into the module by hand. It changes no value. The test refuses it in a tree where the test was not built, and
`just data` writes the module without it: where every module is the one of its text, `just data` leaves each file as it
is.

`just check` does not say whether a scheme fits a text that was changed and whose module was written again. The build of
the scheme says it of what the proofs are about: the checks, the relation, the bounds and the numbers of the deployment.
A goal takes a hash as a random function, so its proof does not read the name of the function that computes the hash. An
instance has this name. So where the text names another, a theorem at the digest of the instance does not build. A
change that the proofs take can also give other programs, as the exchange of two lines does that do not read each other,
or another purpose where the scheme has its purpose from the text. The test that pins the digests of the scheme's
programs refuses that (`QuodSchemesTests.<scheme>.Digest`).

## The rules of a text

A proof about a protocol is by its steps: at each call, at each check and at each round of a loop. The steps are in the
text, so `just data` writes this part of a proof too, as modules beside the module of the data. An author is left with
the mathematics: a relation at each call, an invariant of each loop, and a count of the coins that pass a round. The
texts with such modules are those whose data has one of the namespaces in `ruled` and `ruledTests`
([`WriteData`](../schemes/QuodSchemesTests/Support/WriteData.lean)). These are the text of
[sum-check](../schemes/QuodSchemes/SumCheck/sum_check.quod) and four of the tests,
[`forms`](../schemes/QuodSchemesTests/Support/Forms/forms.quod),
[`random_multiple`](../schemes/QuodSchemesTests/Support/RandomMultiple/random_multiple.quod),
[`inverses`](../schemes/QuodSchemesTests/Support/Inverses/inverses.quod) and
[`two_rows`](../schemes/QuodSchemesTests/Support/TwoRows/two_rows.quod).

| Module | What it has |
|---|---|
| `Functions` | each definition and each relation of the text as [typed code](composing-code.md), and as a function of Lean over any types with the operations of the unit |
| `Decisions` | the same of what a protocol checks in place and of what it decides |
| `Decided`, `Steps` | that the protocols decide what these functions say, and what each step gives that everyone takes |
| `Nodes` | the rules at the nodes of each protocol, with what they leave open |
| `Rules` | for a protocol `P` the rule `P.sound`: evidence of `P` at relations of an author, from evidence of what `P` calls. A round with one coin has `P.sound_few` too, from a count of the coins that pass |
| `SpokenSteps`, `SpokenRules` | what the steps of the roles that speak give, and for a protocol `P` the proposition `P.Passes`: by the functions alone, over any such types, each check is true. Where it holds, these roles pass |
| `Stated` | of each scheme the types of a claim and of a witness, its bound, and the numbers of its statements that the library has no name for |
| `Records`, `SpokenRecords` | what the relation of a scheme says of typed values, and what an author gives for its goals (`R.Soundness`, `R.Completeness`) |
| `Published` | the goals of each scheme, proved of the instances that its record makes |

The last four are there where the text has a scheme. `Published` reads two modules that an author writes:
`Author.Relations`, with the relation of a scheme `R` in a reader's words (`Author.R.Related`), and `Author.Given`,
with `Author.R.soundness` and `Author.R.completeness`. All these modules but `Published` have the namespace of the data
with `Rules` behind it.

The rules are over one unit, which the text uses. Over the arithmetic of a field the functions are over any ring `F`,
and over a group with its scalars they are over any ring `F` and any module `G` over it. Which function an operator
calls, and at which types, is read from the unit itself. What its types are in Lean is said by one module of the library
for each of the two ([`Arithmetic`](../library/QuodLibrary/Arithmetic/Unsized.lean),
[`PrimeGroup`](../library/QuodLibrary/PrimeGroup/Unsized.lean)), and the printer is given the names that stand there
(`algebras`, beside `ruled`). An author writes `Author.R.Related` over the types whose values the relation of the text
has, by the same letters, since the published statements give these types by name. The statements are at the numbers of
the text over which an author proves, such as the modulus. One that the library names has that name, and any other has
the name of its setting behind that of the scheme, `R.modulus`. Its value stands in `Stated` alone, and an author writes
the name too.

A theorem of `Published` is about the instance at every size, and names no digest. The statement at the digest of one
instance, as a [release](releases.md) lists it, takes a few lines more, which nothing prints: those of
sum-check stand in [`Released`](../schemes/QuodSchemes/SumCheck/Released.lean).

A claim of `random_multiple` is that an element of the field is zero. In each round the prover says the element, and the
verifier takes a random multiple of it as the next one.
[What its author gives](../schemes/QuodSchemesTests/Support/RandomMultiple/Author/Given.lean) is that the loop keeps an
element at zero, and that an element that is not zero has a multiple that is zero at one coin alone:

```lean
theorem one_coin (claim message : F) (nonzero : claim ≠ 0) :
    {coin : F | Multiple.check claim message = true ∧ message * coin = 0}.ncard ≤ 1

Multiples.sound answers n (kept := fun _ state => state = 0)
  (fun _ _ => Multiple.sound_few answers one_coin) fun last => (is_zero_iff last).mp
```

Its [published statements](../schemes/QuodSchemesTests/Support/RandomMultiple/Published.lean) follow, with an error of
one over the size of the field for each round and each query of the hash, and
[a test](../schemes/QuodSchemesTests/Record/OverLine.lean) has them at three rounds.

Something may be said after the coin too. Then the count is of the coins after which something can be said that passes.
A claim of `inverses` is that two elements have inverses. The prover says an element, hears the coin, and says for each
of the two a factor that takes it to the sum of what was said and of the coin. Where one of the two is zero, its product
with any factor is zero, and the sum is zero at one coin alone. That is what
[its author](../schemes/QuodSchemesTests/Support/Inverses/Author/Given.lean) gives:

```lean
theorem one_coin (values : F × F × Unit) (shift : F)
    (none : ¬ ∃ inverses, Inverse values inverses = true) :
    {coin : F | ∃ answers, taken values answers (shift + coin) = true ∧ True}.ncard ≤ 1

Divides.sound_few answers one_coin
```

A role that speaks may sample a value of its own, in a protocol that is called, before a call and in a loop too. What is
asked where its roles pass is then asked for every value of the sample, as it is for every coin. In `two_rows` the
prover says the sum of each row and a scalar of its own, and the verifier adds its coin to that scalar. At this point a
multiple of the second row goes into the first one. That the sum goes the same way is what
[its author](../schemes/QuodSchemesTests/Support/TwoRows/Author/Given.lean) gives for completeness, at each scalar `own`
of the prover and at each coin:

```lean
Sums.Passes.spoken answers fun own => ⟨related, fun coin =>
  decide_eq_true (added_folded (F := Scalar I) n _ _ (own + coin))⟩
```

Evidence of a protocol is used again where another one calls it. The loop of sum-check keeps that the claim of a round
is the sum of the table with the first variables at the coins, and a polynomial that is not the right one has the same
value at no more coins than its degree. That is
[evidence of `SumCheck`](../schemes/QuodSchemes/SumCheck/Author/Soundness.lean) for any table, from a claim on its sum
to a claim on its columns at the point of the coins. `Table` takes it at the table of its claim. The tree of products
takes it at each layer, for a table of three columns, and its author adds the end of a layer, where one coin at the most
lets a false claim pass. A circuit takes it at each layer of gates in the same way. And `Circuit` takes the evidence of
`OutputAt` at the point that the verifier draws, to which its author adds that each coin of the point hides a wrong
output at one element at the most.

Where one loop stands in another, an author gives an invariant of each, and that of the inner one may speak of the round
of the outer one. `Repeated` of `two_rows` samples a scalar and has such loops, and
[a test](../schemes/QuodSchemesTests/Support/TwoRows/Loops.lean) proves with its two rules what becomes of a row whose
sum is zero and of one whose sum is another.

Nothing rests on the printer, since Lean checks each theorem of these modules like any other. What the printer has no
rule for it leaves out, and a comment says at that place what it is and why; the command prints the same sentence.
Among these are

- a definition that is `= given`;
- a branch, as `if`, `and`, `or` and `not` are. The functions `bool::and`, `bool::or` and `bool::not` are none;
- a string that is written out, and a function of naturals or of bytes other than one that takes a natural to the
  elements of a unit, as `field::of` does;
- an equality of sequences, and a function of the unit that its module in the library does not have;
- an `index` that a protocol gives or that a role computes: a printed function gives a natural for it, and nothing says
  that this is below the bound;
- a loop over an array that the verifiers hold;
- a scheme that is not over the line and the unit.

Some protocols have a speaking rule and none of soundness:

- one that says or draws something itself and has a call or a loop too;
- one in which a call or a loop stands before one that starts at a coin;
- one in which a loop that starts at a coin stands in another loop;
- one that reads a value from before a loop in a round of it, behind a call or a loop there;
- one with a loop in a loop where the inner one, or the invariant of the outer one, reads a value from before both.

The printed theorems have names of their own: of variables, of constants of the library, and words of Lean. A static
natural of a protocol with such a name has a prime behind it there, `count'` for `count`. A function with the name of a
variable has its namespace before it where the variable stands beside it. So has a function `check` in the theorems of a
protocol `P`, of which a printed function is called `P.check`. Nothing is printed of a function with another of these
names, as `listed` is one. Nor is anything printed of a protocol or a record with the name of a variable or of a
namespace of the libraries, with a word of Lean, or with a part of a printed name, as `Evidence` is one, nor of a
function, a protocol or a record with two underscores in a row in its name. The printer does not look for a word of Lean
with an underscore in it, as `set_option`: Lean refuses the printed module of a text that has one for a name.

## What a text says

The data is what the frontend makes of a text. What the text means is said apart from it, in
[`Demonstrandum.Text.Meaning`](../demonstrandum/Demonstrandum/Text/Meaning.lean), by recursion on the tree of the text.
There a size is a natural, a type is a type of values, and a definition is a function that asks its questions in the
order in which they stand. An operator of a unit is the function that the record of the unit gives it at the types of
its operands, and `==` compares data.

A protocol is said once for all who take part. What a statement says is what everyone knows after it, the names with
their types and with who holds each, what it puts on the wire, and what a side does. A side is some of the roles
together, which run the protocol, or the decision, which comes afterwards and reads what was said in public. The side
that has the sender says a message, and the others hear it. A step of one role is taken by the side that has the role.
A loop is one entry of the wire, with an item for each round, and so is a call. So the programs of a protocol are one
function at different sides.

Of the frontend the module has the parser and nothing that comes after it. It has nothing of a description and nothing
of projection, and `just check` keeps it so.

**The code means what the text says.** [Each text of the repository](#the-texts-of-the-repository) has a theorem of
this, `code_as_said`. For the equality of two logarithms it is the first of the two theorems that follow:

```lean
theorem code_as_said : Says equal_logarithm.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/EqualLogarithm/equal_logarithm.quod") [
      ⟨.definition key% "check", check.linked⟩,
      ⟨.live key% "Exchange" [key% "P"],
        Exchange.linked.roleProgram? equal_logarithm.vocabulary (.live [0])⟩,
      ⟨.live key% "Exchange" [key% "P", key% "V"],
        Exchange.linked.roleProgram? equal_logarithm.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Exchange", Exchange.linked.hearer? equal_logarithm.vocabulary⟩,
      ⟨.decision key% "Exchange", Exchange.linked.roleProgram? equal_logarithm.vocabulary .decide⟩,
      ⟨.definition key% "SameLogarithm", SameLogarithm.linked⟩] := by
  text_says

theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl
```

The first theorem speaks of the characters of the file, of the vocabulary and the code in the module of its data, and of
the records of the units. A line has a subject and its code:

| Subject | Code |
|---|---|
| `.definition` | of the definition or the relation with this name |
| `.live` | the program of these roles together, from the claim and what each of them starts with, to what was said, what everyone has of the results and what each of them has. Its naturals are the static ones of the protocol, and then an address for each role |
| `.heard` | what the public verifiers do, who hear and draw coins and nothing else: from the claim to what was said |
| `.decision` | the decision, from the claim and what was said to what everyone has of the results |

The code of the last three is what projection gives at the vocabulary of the text. The goals of a scheme name four such
programs ([`CheckedScheme`](../demonstrandum/Demonstrandum/Statement/Scheme.lean)). Its verifier is made of what the
public verifiers hear and of the decision. Its prover is made of the decision and of what the other roles do together.
And its keys, where it has a setup, are what all roles of the setup do together. The first theorem says:

- The parser makes a tree of the characters. Each definition with a body in the text has a line, and so has each
  relation. Each protocol has a line of what the roles beside its public verifiers do together, one of what all its
  roles do together, one of the decision, and one of what its public verifiers hear or of what they do.
- In each line the code passes its check in the vocabulary, and the types of the parameters and of the value are those
  that the text gives, at all static naturals.
- In each line, at all static naturals and at all arguments of these types, the text and the code ask the same questions
  in the same order. After the same answers they give the same value or end alike. This holds at every interpretation of
  the vocabulary: for any values of each primitive type, one at least, and for any functions that fit the declarations
  of the units. Code that passes its check ends with no fault there, so what the text says ends with none, and no line
  holds because both fail.

The second theorem says that each line has arguments at the naturals one: there each parameter has a type with a value.
It says nothing of other naturals.

The kernel computes the two sides at static naturals, arguments, answers and functions that are variables. Where the
number of rounds is one of these, it compares a round of the two loops, by a law of such loops
([`Loops`](../demonstrandum/Demonstrandum/Semantics/Loops.lean)). So the theorem fails where the frontend makes a
mistake between the tree and the code of one of these lines, as where it reads `and` for `or`, exchanges two operands,
or has a question asked at another place. And it fails where projection makes one between a protocol and a program, as
where a message in private goes to another role, or the decision leaves out a check.

Texts of the tests have the theorem too. One has [each form](../demonstrandum/DemonstrandumTests/Text/Forms.lean) that a
relation or a definition with a body can have, one [each form](../demonstrandum/DemonstrandumTests/Text/Protocols.lean)
of a protocol, one [the sequences](../demonstrandum/DemonstrandumTests/Text/Sequences.lean) that the rounds of a loop
pass on and collect, and one [rounds](../demonstrandum/DemonstrandumTests/Text/Layers.lean) that call a protocol with
rounds of its own, at another size in each. Other tests change a passage
[of the first](../demonstrandum/DemonstrandumTests/Text/Changes.lean),
[of the second](../demonstrandum/DemonstrandumTests/Text/Protocols/Changes.lean),
[of the third](../demonstrandum/DemonstrandumTests/Text/Sequences/Changes.lean) or
[of the fourth](../demonstrandum/DemonstrandumTests/Text/Layers/Changes.lean), and at each change a line is proved not
to hold.

The proof is the tactic [`text_says`](../demonstrandum/DemonstrandumTests/Support/TextLines.lean). It refuses another
statement, one with a premise, and a line with other code than the data has for its subject. Of public verifiers that
only hear and draw coins it asks for the line of what is heard, whose code the goals of a scheme name. Verifiers that do
more, as one does that holds a value, have no such code, and the line is of what they do.

What a protocol does has in it what the protocols do that it calls. The proof of a line does not go through that again:
it is over the lines of what is called, which say that the text and the code do the same there
([`TextCalls`](../demonstrandum/DemonstrandumTests/Support/TextCalls.lean)). Where there is no such line the proof goes
into what is called, which takes the kernel longer. It does so too where roles that do something together call a
protocol with other roles than the caller has, or say which role plays which (`roles (P = Q)`), or where the ports of
the protocol do not stand by their holders, those of everyone first.

The tactic can fail where a line holds. It compares two loops round by round, at values of the types that the text gives
the `mut` names before each round, and two numbers as sums of products. And where a size is the sum of a large number
and of a static natural, the kernel counts up to that number: at `index<4000 + n>` this takes seconds, and at
`index<2 ^ 128 + n>` it has no end.

`just check` asks for a theorem of each text in this one form: its name, and then `Says` of the vocabulary in the data,
of records, of the characters of the file and of lines, with nothing before the statement and nothing after it. And the
proof is this tactic alone. Right after the theorem of a scheme's text it asks for the second one, at the number one.

**What is published of a scheme is tied to its text.** The record of the text makes the instance and its prover at a
catalogue, and these run at what the catalogue means by the choices, which has more units than the text names. One law
takes the theorem of a text there, for every text and every record (`MadeAsSaid.of_says`, in
[`InstanceAsSaid`](../schemes/QuodSchemesTests/Support/InstanceAsSaid.lean)). What it gives of an instance and a prover
(`MadeAsSaid`) is this. The record makes the two at the naturals of the instance. The text declares a scheme under a
name that the statement gives, and no two declarations with one name. The programs of which the record makes the
verifier and the prover mean what the text says of the protocol of that scheme, and the relation of the record means
what the text says of its relation. There an operator stands for the function that the record of its unit says, and the
records are those that the catalogue has of the units of the instance. Each function has the meaning that the catalogue
gives it, and each operation that the text asks is the same one of the larger vocabulary, by the definitions of
[`Semantics/Over`](../demonstrandum/Demonstrandum/Semantics/Over.lean). Of the scheme the kernel decides that its record
makes the two, that the catalogue has the declarations of the text and gives it the same operators, and that the theorem
of the text has the lines. A [test](../schemes/QuodSchemesTests/Record/Said.lean) has this of each scheme that the
library publishes: of those of the text of sum-check, at every size at which the record makes an instance.

The law does not say that the choices of the record, the numbers in its bounds and its goals are those of the text. The
test of the [data of a text](#the-data-of-a-text) compares them with what the frontend makes of it. What a deployment
makes of the programs stands in no text, and the law says nothing of it.

A text says one thing of a subject: two programs that mean it take arguments of the same types and are one process at
each, at static naturals that both take (`SaysAt.unique`). That matters for the relation, since what it says does not
show in what a record makes: with a relation that always holds, the record of the opened entry makes the same instance
and the same prover. The test shows that this record is not of the text. Nor do the operators of a unit show there: at a
catalogue whose records say none, the record of the equality of two logarithms makes the same two, and they are not made
as its text says.

**What the theorem does not say.** Of some of these limits the tests have
[a case](../demonstrandum/DemonstrandumTests/Text/Statement.lean).

- How the characters become a tree is the parser's: that the tree has every token in order is proved of each accepted
  text (`tokens_of_parse`), and how an expression is cut into operands is compared in tests.
- The theorem takes the vocabulary as the data has it, with the kinds of oracle message that the text declares. And it
  takes for an operator the function that the record of a unit gives: that the one of `+` is a sum is a law of the unit.
- It does not say that the frontend accepts the text. The frontend alone judges whether an expression has the type that
  its place asks for. And some of what stands in a text is not compared, since no value and no question depends on it:
  what a definition lists after `asks`, the words `pub` and `mut`, to whom a message or a coin goes that everyone hears,
  and the role of a check.
- It says nothing of a scheme by itself. Nor does it say what holds of the programs of a protocol: that a decision
  accepts what an honest prover said, or that it seldom accepts what another one said, is what the goals of a scheme
  say.
- Of a protocol with several roles beside its public verifiers it asks no line of what one of them does by itself, with
  its messages in private to the others. A theorem may have such a line.
- Where a parameter has a type with no value, as `index<0>`, there are no arguments, and the line says no more than the
  types. Whether that is so is a matter of the text, since the types of the code are those of the text. `text_says`
  proves such a line as any other. The second theorem finds it where it is so at the naturals one, and not where it is
  so at others alone: `[[index<0>; i] for i in 0..n]` has a value where `n` is one, and none where it is two.
- A definition that is `= given` has no line. A text in which another definition, a relation or a protocol uses it has
  no theorem of this form, since the text does not say what the definition gives and the data has no whole code of what
  uses it. The first text of the repository that has to publish such a protocol needs a statement that takes the
  definition as something that is given.
- It is of one text. What the frontend makes of another text rests on the frontend until that text has its own.

## A value beside a text

What a scheme is run on, a claim and a witness, stands in no text.
[`Environment.value`](../quod/Quod/Frontend/Beside.lean) reads a value that is written beside a text as an expression,
at a type and over the declarations of the text. The expression starts at the first column of a line, and stands on this
line, or on several inside brackets. A place in a refusal is a place in the expression.

An expression `e` has beside a text the code that `def value() -> T: e` has after the last declaration, where the text
declares no `value`. This is proved of the tree of the text with this declaration at its end (`value_eq_last`), and
tests compare the two at written texts. So every rule on expressions holds for `e`: `(twice(3), "\x02")` is a value of
the type `(nat, bytes)` where the text defines `twice`. It is refused where it asks an operation, or calls a definition
whose code the text does not give, at the first call that does so.

An expression gives what literals, the functions in use and the definitions of the text give. Not every value has one:

- No literal is an element of `index<n>` or of a type of a unit. `bounded::of`, `coin::decode` and `format::read` make
  an index or an element of the field from values without one. Each gives it as a case of a variant, and no expression
  opens a variant. Of the units of the library's catalogue, `arithmetic` has a function that makes an element of the
  field from a natural, `field::of`. No other has one that makes an element of a field or of a group from values without
  one.
- A sequence that is written out has an item: `[]` is no expression, and a value of the type `[t; 0]` is what a
  definition of the text gives, by a loop of no rounds. Its items have one type, so `[[1], [1, 2]]` is refused.

So the claim of the opened entry has an expression, `true` or `false`, and so has its witness, such as `[0, 0, 0, 0]`.
The claim of a protocol that takes two elements of the field of `arithmetic` has one, such as `(field::of(3),
field::of(5))`. A claim with an element of the group of `prime_group`, or with a scalar of it, has none. [`just
path`](#from-a-text-to-a-verdict-and-its-theorems) reads a claim and a witness as such expressions, and takes the
[canonical bytes](proof-bytes.md#values) of a value that has none, as `erat` does of each. It takes them from a file as
well.

## From a text to a verdict and its theorems

`just path` runs a scheme of a text on a claim and a witness, and says which goals of the scheme are proved. Its words
are the file, the scheme, the static naturals as a text has them, with a comma between two (`-` where there is none),
the claim and the witness:

```sh
just path schemes/QuodSchemes/OpenedEntry/opened_entry.quod Entry - true '[0, 0, 0, 0]'
```

The text is read as `just data` reads it. The deployment that it chooses is closed at the library, and the verifier and
the prover are generated from the scheme at the naturals. The command prints the digests of the instance and of the
prover. The native tool `erat` makes a proof and verifies it, from the bytes of these programs. The verifier is run in
Lean on the same claim and the same proof, and the two verdicts are compared. Then each goal of the scheme stands beside
the name of the theorem that publishes it, which is that it states `GoalPublished` of it. A theorem at every size stands
there with the naturals that it is taken at.

The claim and the witness are [values beside the text](#a-value-beside-a-text). Where no expression gives a value, as
is so of an index, of an element of a group and of what holds one of these, it is written as its canonical bytes, an
expression of the type `bytes`: `"\xc8\x01"` is 200, of the type `index<256>`. `just path` with no words says how a
value of each type is written. Or the word is `@` and the path of a file, which has the [canonical
bytes](proof-bytes.md#values) of the value and nothing else. A file of more than 64 MiB is not read. The words of a
command can be read by others on the same computer, so a witness that is a secret is to be in a file that they cannot
read.

| The code of the exit | Where |
|---|---|
| 0, proved | both verdicts accept the proof, and for every goal that the text states of the scheme a theorem publishes it of this instance |
| 1, incomplete | both verdicts accept the proof, and no theorem publishes some goal, as with a smaller bound, or the scheme states no goal |
| 2, refused | nothing is run: the words are not those of the command, the text, the naturals, the claim or the witness is refused, the scheme has no instance, the relation does not hold of the claim and the witness, a natural in one of them is too long, or their types and that of the transcript are too large |
| 3, failed | anything else: a build that fails, the native tool gives no proof that it accepts where the relation holds, the two verdicts differ, and then both are said, or Lean is not done in time |

The output has a line that begins with `proved:` or with `incomplete:` where the code is 0 or 1. Where it is 2 or 3 the
errors say why. Where the command does not start, `just` ends with a code of its own, which is 1 where it finds no
`bash`. So take a scheme as incomplete where the line `incomplete:` says so.

**Which theorem is taken.** The library's theorems that state `GoalPublished` are read from Lean, with their proofs.
Some are about one instance. Others are about the instance at every size: they are over the static naturals of the
scheme, in their order, and may have premises. A program decides each premise at the naturals that the command is given,
and where all hold the theorem is taken there.

A theorem publishes a goal of the scheme where its instance, its relation and its goal with the bound are equal as data
to those of the text, and for completeness its prover too (`published_of_proved`, in `QuodSchemesTests.Support.Path`).
Soundness holds whatever the prover is. A text with a smaller bound, with another relation or with another prover can
have the same instance. So where a goal has no theorem, the command names those about this instance that are near, each
with what is another in it. A theorem at every size is named only where the relation is the same. With another relation
its premises are not decided, since that may take too long at the naturals of another scheme.

**Which theorem is not found.** One that says a goal in other words, as one at the digest of the instance does, or one
that says it through a definition. One that has a premise which no program decides, or that is over something else than
naturals, a prover and premises. One whose relation or whose goal is over any of these. One that rests on an axiom
beside `propext`, `Classical.choice` and `Quot.sound`, as one with a hole in its proof does, or that has a premise which
is decided by what rests on such an axiom. And one whose naturals are not the static ones of the scheme in their order,
such as a theorem about `2 * n` rounds that is over `n`. Where it is over as many, it is taken at the static naturals as
they stand, so one that has two of them exchanged is found where the two are equal. The tests of the opened entry have a
theorem with such a premise, one with such an argument, one over its relation, one over its goal and one on such an
axiom, and ask that the library has none. So where a goal is incomplete, this list has no theorem for it, and no more is
said.

**The bound in numbers.** Under the theorem of a goal stands how large its bound is at these static naturals: where a
player asks at most 2^64, and where it asks at most 2^80, queries of each class that the bound reads, of all these
classes at once. Each class is of queries to a hash: that of the line, or that of a commitment. The equality of two
logarithms has

```text
soundness: QuodSchemes.EqualLogarithm.Published.sound_goal
  bound: at most 2^-191.9 at `line::queries` = 2^64, at most 2^-175.9 at 2^80
```

The bound is computed with nothing rounded, and lies between two powers of two whose exponents are a tenth apart: this
one is above 2^-192. That the bound of the theorem lies there, and that nothing else which the command can compute is
true of it, is proved (`boundOf_holds` and `Magnitude.Holds.unique`, in `QuodSchemesTests.Support.Bound`). Nothing is
proved of the words that it makes of that, which tests compare with examples. A bound above 1 says nothing of a
probability, and `above 1` stands there. Where a product or a power in the bound is estimated at more than 2^20 bits,
from the bits of its factors or of its base, it is not computed and the line says so: a bound of `1 / 2 ^ n` has a
number for `n` up to 524,288. A goal that no theorem publishes has no such line.

**How large a scheme it runs.** The types of the claim, the witness and the transcript have at most 65,536 parts
together at the static naturals, a sequence with one for each item, so sum-check of a table has one for each entry of
the table and more. A larger one is refused before anything is made for its rounds. How large the numbers are that these
types have there is not asked, nor is the setting of a deployment. So at the type `index<2 ^ n>` and an `n` of eleven
digits, or at a `slot` of eleven digits, Lean ends and the code is 3. Lean is slow at the largest size, since it hashes
the claim and what was said again for each block of coins.
[`just measure-lean`](native-side.md#programs-written-by-hand) measures its verdicts. The command waits 600 seconds
until Lean has read the claim and the witness and asked the relation of them, as long again for its verdict, and as long
again until it has found the theorems and computed their bounds. Another number of seconds can stand as a last word, and
near the largest size one has to: a verdict of Lean on the tree of products at 15 variables takes more than 600 seconds.
Where Lean is not done, the command fails and says so, whatever the native verdict is. How long the native tool takes is
not bounded. The native tool is given a limit on the bytes of a file and of a value, which stands in the line
`accepted:`. By itself it has one of 1 MiB, so for a larger claim `erat verify` is to be given one too. Lean reads the
proof as it reads a file of the caller: where it has more than 64 MiB, the command fails.

A natural in the claim or in the witness has at most 16,384 digits to the base 128, which are the bytes of its
[canonical form](proof-bytes.md#values), and so has the length of a string. Lean reads and writes a natural by a step on
the whole of it for each digit, so the time grows as the square of the digits, and so does the memory of a write. A
longer one is refused before it is read. In a proof there is no such bound: a natural there is read and not written, and
the wait for the verdict bounds the time.

Of the rounds of a loop those are counted there that give the transcript a part. The stack of Lean has nothing of a
round that performs no operation, such as each in a function of a text that asks nothing, so it does not bound their
number. With a loop of 4,194,304 such rounds in what the verifier checks, the command ended in about a minute.

**An instance without a run.** `just instance` takes the file, the scheme, the static naturals and a folder that is not
there. It says the digests and the theorems as `just path` does, ends with the same codes, and runs nothing:

```sh
just instance schemes/QuodSchemes/SumCheck/sum_check.quod Table 2,3 table-2-3
```

To the folder it writes what [`erat`](releases.md#the-command-erat) reads of the instance and of its prover, so
`erat prove`, `erat verify` and `erat show` take it as `--release table-2-3`. Its list of theorems has no line, since a
line there names a theorem at a digest, and the theorems that are found here state goals. So `erat check` refuses the
folder. The transcript alone is to have at most 65,536 parts, and the claim and the witness can be larger. The command
waits 600 seconds until Lean has made the instance, and as long again for the theorems and their bounds. Here too
another number can stand as a last word. A folder is left behind where writing it fails, and one that is whole where the
theorems are not found in time.

**What "proved" rests on.** The command takes the theorems as the build leaves them. It asks what axioms each rests on,
with what decides its premises, and takes `propext`, `Classical.choice` and `Quot.sound` and no other. It does not ask
whether the kernel checked them, and a source of Lean can add a theorem with no such check. `just check` refuses the
ways to do this that a reading of the sources finds, and `just check-sandbox` has the kernel check every declaration
again. So "proved" rests on these two as well, in the tree that the command runs in, and it runs neither.
`just check-published` does what the second does for the published theorems and all that they rest on. What decides a
premise need not be among that.

Whether the instance, the relation and the goal are those of a theorem, and whether its premises hold, is decided by
Lean's evaluator, which is a program beside the kernel. In the tests the kernel decides it too, at the static naturals
that stand there: at 2,2 for `Table`, at 2 for `Tree` and at 1,1 for `CircuitAt` and for `Circuit` of the text of
sum-check, and for the text of the opened entry, which has none (the module `Path` of each). At other naturals, and for
the equality of two logarithms, "proved" rests on the evaluator alone. It computes the bounds in numbers too, and in the
tests the kernel computes those of the two texts that have no static natural. For a definition the evaluator can run
other code: where a theorem says that the two are equal (`csimp`), which the kernel checks, and where an attribute alone
names it (`implemented_by`, `extern`), which `just check` refuses.

**What "proved" does not say.** The goals that are proved are those that the text states. Of a property that it states
no goal of, nothing is claimed: a text with one goal alone, soundness or completeness, is proved by this one. The
theorems are about the instance, and none is about the claim that is run. In them the hash of the line and that of each
commitment are random functions, each for itself, also where the deployment names one function for several. A player is
bounded by its queries and not by its time. The digest stands for the instance as far as SHA-256 has no collision. The
verdict of this proof is compared with the one in Lean (`Quod.Datum.Instance.verdict`). That the native tool gives the
same at every claim and proof is not proved.

Both commands take a scheme over a line, at the transport and the commitments of the library that its deployment names.
They refuse another deployment: a scheme over a channel or over the ideal transcript has no program to run by itself.

## What has no form in a text

A text that writes one of these is refused, like every other that the grammar or a rule does not have.

- **A setup.** A scheme is of one protocol. A text does not say that another one is its setup, nor where the output of a
  setup enters.
- **A goal that takes an algorithm.** Knowledge takes an extractor, and a claim under an assumption takes the reduction
  to the problem. No goal of a text names one, and no bound has the advantage against a problem or a square root.
- **Declarations with a meaning in Lean.** A primitive type, a primitive function or an operation is declared by a unit,
  and a text uses it.
- **Parameters that linking binds.** Only static naturals stand between `<` and `>` in a head. A definition or a
  description over a type, over a set of operations or over a protocol that it calls has no text.
- **Branches with statements.** `if` stands between two expressions. There is no `if` with suites, no variant, no
  `match` and no statement that ends a run, and the roles of a protocol take no branch.
- **A literal of another type.** A number is of the type `nat` and a string of the type `bytes`. An element of
  `index<n>` or of a type of a unit is not written out: a text has it from what it is given, from a message, a coin or a
  function.
- **An item beside that of the round.** Under `for i in 0..n`, `xs[i + 1]` is refused, and so is `xs[i]` where `xs` has
  more than `n` items. The function that reads an item asks for a length that is written as the position, one and the
  items after it, and types are compared as they are written: with `i` in it such a sum is not written `n`.
- **A sequence by a rule as a value.** `[t for i in 0..n]` is a type. A loop with `collect` gives the value.
