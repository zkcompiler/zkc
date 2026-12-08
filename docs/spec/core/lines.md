# Core language: the lines of a scheme

A scheme is a protocol of an admitted program with a
[declaration](contracts.md#the-declaration). The declaration does not rewrite the
program. It gives the scheme its *lines*: channels through which the two roles of
the scheme run the meaning that the program already has. Two lines are the only
steps of compilation that change what a security statement has to assume: the line
that tells the public coins (Fiat–Shamir) and the transport (serialization).

## A deployed role

A scheme with a proof has two online roles, the prover and the verifier. Each runs
its own [meaning](meaning.md) of the entry protocol, the process that projection
gives it, under the scheme's lines:

```text
prover   = derived samples ( retry ( writer ( lines over the prover's meaning ) ) )
verifier = the proof opened ; reader ( lines over the verifier's meaning ) ; the transport's end
```

`lines over a role's meaning` is the scheme's *constructed* role, at a
[world](#two-worlds): the role as written under the scheme's own lines, with its
messages as values. The stage `constructed` of a goal speaks about it, and the
deployed role is the constructed role under the transport.

The prover runs alone and returns its outputs and a proof. The verifier runs alone
on a proof and accepts by returning. The two never exchange a message: every
message of the prover to the verifier is in the proof, and every coin of the
verifier that the prover hears is obtained by each of the two from what was sent.

An interactive scheme has no lines. Its roles run as they are, against each other.

## Lines

A line is a pair of channels: one on the protocol's process and one on each role's.
A channel answers every effect of the process above it by a process of its own
over the effects below it, with a state that it carries from one effect to the
next. A line consists of the following.

| Part | Content |
|---|---|
| State | a type, and its start from the scheme's inputs, or the stop of that start |
| On the protocol | a channel on the events of the protocol |
| On each role | a channel on the role's effects, with the role's view of the protocol's state |
| The law | at every event, each role's clause is the projection of the protocol's clause for that role, at related states |
| Blame | every stop of the protocol's clause names the prover, the verifier or both |

For every list of lines and every admitted program, each of the two roles under its
sides of the lines is a projection of the protocol under the lines, on its part of
one input, and the protocol under the lines stops naming a role of the protocol.
The laws are stated at one effect and are lifted once, so a line is added above or
below another without a new argument. The lines are a list, the nearest to the
program first.

What a line adds is told apart from every event of the program by its
[occurrence](language.md#sites): a line puts what it adds under a frame of its own
key, and no occurrence of a program's meaning is under such a frame. The keys of
the lines are made from the parts of the declaration (the construction, the layout,
the samples, each grind and each commitment), three for each part: what the prover
tells under, what the verifier tells under, and the line's own stops. No two are
equal.

The transport, the retry and the derivation of the samples are not lines in this
sense. The transport is a writer on the prover and a reader on the verifier, whose
state on one side is no view of a state of the protocol; the retry is a function
around the prover; the derivation of the samples is a channel on the prover alone.

## The record

The declaration is resolved against the admitted program once, into a record. The
record holds every definition of the program that a line applies, each as a
reference whose signature was checked, so that a second reader of the record, such
as a back end that writes a verifier, looks nothing up again.

| The record holds | For |
|---|---|
| the entry, the prover and the verifier | every scheme with a proof |
| the layout's unit, and the layout's leaf at each leaf type of each type that the proof holds | the transport |
| the slots and types that the proof holds, in the order of the protocol | the transport |
| the equality of a carried coin's type, and the definition that recovers a message | the transport of a layout that carries or recovers |
| the suite's `start` and `absorb`, the bytes of the session, the leaves of the suite's unit layout | the telling line |
| which messages are absorbed, and the plan of each coin, with the suite's `squeeze` at each coin's reach | the telling line |
| the plan of each sample, and the declared definition that derives the samples, at each sample's reach | the derived samples |
| the bound and the site of the retried attempt | the retry |
| each commit line with the `answer` of its kind, and the member of a line's module for each request of the entry that the line serves | the service of the [commit lines](#the-commit-lines) |

A slot is the keys of the lines that added an event and the site of the program's
event that it was added at. Every entry of the record is at a slot of the program;
what a line adds is at no such slot and is never read as the program's event at
that site.

The resolution refuses a declaration by a named check, with the site of the first
event that fails it where the check is of one event. Among the checks: every role
of the scheme is online, and exactly two; a message is the prover's to the
verifier, and a coin that a role hears is the verifier's, heard by the prover; a
guard of the reason `abort` is the prover's alone and is inside the retried
attempt, and no function has one; no input of a derived scheme is the verifier's
alone; the layout has a leaf for every leaf type that the proof needs, and the
suite's unit layout for every leaf type that is absorbed; every coin has a plan
under the suite, every decoder a bound above zero, and the suite a `squeeze` at
every coin's reach; the sites that the layout carries and recovers are coins and messages
of the right roles, each once; and the checks of the [commit lines](#the-commit-lines). A
record that passes holds, as a proposition, that
its tables cover every event of the entry's shape that a line reads and, for a
derived scheme, that each label that the line computes (of a message that is
absorbed, of a coin that is derived, of an input of the statement) is shorter than
`2^64` bytes, the bound of the length of what the unit layout writes, that two
messages that are absorbed at one site have one type (the label of a message names
its site alone), and that two derived coins at one site have one type, one law and
one reach (the question of a coin names its site and its reach).

The resolution is two steps. The first reads the entry's shape and the declaration's
fields and names *what the scheme asks* of its modules, with no member looked up:
who proves and who verifies; what the proof holds, by site and type; the statement's
types and the messages that the transcript absorbs; the coins that are derived and
sampled, each with its law and its type; the requests of the commit lines, each with its
line and its form. A leaf is asked at each leaf type of what
is held and of what is absorbed, and a coin by the *plan* of its type: the tree
that [reads its value](#the-plan-of-a-coin), with a place where each decoder reads. The
second step looks each asked member up in the declaration's modules. The first step
is available by itself, with every check of the resolution that looks no member up:
a producer that has a protocol and has yet no declaration asks it which members a
declaration must name, and what it is answered does not depend on what the
declaration's modules name. Where the suite binds a decoder to a coin's law, that
decoder gives the coin whole and the plan of its type is not read.

## The line that tells the public coins

A scheme whose construction is derived has one line of its own. A coin of the
verifier that the prover hears is no event of the deployed roles: each of the two
draws it from what was sent, and tells it to the lines below.

The line's parameter is the suite. A suite consists of the following members, and
the record names them one for one.

| Member | Signature | Role |
|---|---|---|
| `State` | a type | the transcript |
| `Units` | a layout | how what is absorbed is made units |
| `start` | bytes → `State` | the state of the proof's identity and session |
| `absorb` | `State`, units → `State` | the state after units |
| `squeeze` at a count `k` | `State` → `State`, `k` units | the units of one coin, and the state after them |
| a decoder | `k` units → a value, or nothing | a value of a law from `k` units |
| a bound for each decoder | a natural, at least one | how many times the decoder may be tried for one value |

### The schedule

The line is one schedule over the members. Nothing in it depends on the protocol
beyond the order of its events.

1. **Start.** The state is `start` on the bytes of the session: the versioned
   canonical [proof identity](package.md#identities) `zkc.core.proof/0`, which fixes
   the declaration, its application bytes and the closure of the entry, with the
   session's tag where the declaration has one. A tag adds to the identity and never
   replaces it.
2. **The statement.** Each input that both the prover and the verifier hold is
   absorbed, in the order of the entry's signature, under the label of its number
   (`zkc.core.stmt/0` and the number).
3. **A message** of the prover to the verifier is absorbed after it is given, under
   the label of its site (`zkc.core.msg/0` and the site, with the applications that
   reach it). A message that no coin follows is not absorbed (Chiesa and Orrù
   (2025), Construction 4.3), consistently through applications.
4. **A coin** of the verifier that the prover hears: the label of its site is
   absorbed (`zkc.core.draw/0` and the site), the units of the coin's reach are
   taken by one `squeeze`, the value is read from them by the coin's plan, and each
   of the two roles tells the value to the lines below, at the coin's occurrence
   under the role's key of the line.

*Absorbing* a value under a label is one call of `absorb` on units: the label, as
bytes, by the [format](#the-format-of-a-type) of a collection of bytes under the
suite's unit layout, and then the value by the format of its type. So what is
absorbed is self-delimiting where the unit layout's leaves read back what they
write, and the suite sees units only. A value that does not cross stops both roles
`refused` at its occurrence.

Iteration numbers are not absorbed: the messages and the coins before an event
already separate two iterations.

### The plan of a coin

The plan of a coin is decided by the resolution, from the coin's law and type, by
the first of these that applies. Its *reach* is the most units that reading a value
by it takes.

| The coin | Its plan | Its reach |
|---|---|---|
| a law that the suite binds to a decoder | that decoder | the decoder's count times its bound |
| the suite's unit, or a sized collection of it | the units, as they are | their number |
| a Boolean | an index below two, by its plan | that plan's |
| a sized collection | element by element; of no element, nothing | the number of elements times the element's |
| a tuple | component by component | the sum of the components' |
| any other type | the suite's decoder with that result | the decoder's count times its bound |

A coin with no plan refuses the declaration.

The units of a coin's reach are obtained at once, by one `squeeze` at the reach,
and the value is read from them in order. A decoder of the count `k` is applied to
the next `k` units. When it gives a value, that is the value, and what follows in
the plan reads on from the unit after them. When it gives nothing, it is applied to
the `k` units after those, as many times as its bound; at the bound the prover and
the verifier both stop `exhausted`, at the coin's occurrence under the line's own
key. A bound of `1` stops on the first rejection. A suite whose decoder always
gives a value never stops there. Units of the reach that the reading does not come
to are not used. A coin whose reach is zero asks as the others do, for no unit:
one `squeeze` at the reach `0`, or one request.

So every coin at one site takes the same number of units of the suite, whatever
values the decoders give, and what the suite is asked for does not depend on a
value that was read.

What a decoder's distribution is, and how far from the coin's law, is no part of
the line: the suite states it, and a statement of soundness uses it.

### Two worlds

The source of the units of a coin is the one thing that a world decides. Every
statement about a scheme names its world.

| | The state | Absorbing units | The units of a coin of the reach `k` |
|---|---|---|---|
| Derived | the suite's `State` | `absorb` | `squeeze` at `k` |
| Asked | the transcript: each absorption's units, with the reaches of the coins that took units after it, in order | the transcript with one more entry | the answer of a service to the bytes of the session and the transcript with that coin |

In the asked world the suite's `start`, `absorb` and `squeeze` are not applied.
The unit layout, the labels, the plans, the decoders and their bounds are the same,
so the two worlds differ in the source alone and the line's law is one argument.
The verifier asks, and the prover hears the answer: one request of the protocol
for each coin, at an occurrence of the request's own (the
coin's, under the line's key).

The question holds everything that the suite's members are applied to in the
derived world. So the derived line is the asked line answered by the service that
replays the question on the suite: `start` on the bytes, then `absorb` and
`squeeze` in the transcript's order. A run of the verifier in the asked world
against any other service is its run with that service in place of the suite's
function of the transcript, which is the form in which a statement idealizes the
suite. The prover hears an answer and sends no question; what answers a prover that
runs alone is fixed by the statement that uses the asked world, from the transcript
that the prover's side of the line holds.

## The transport

Every message of the prover to the verifier is carried in one proof, a sequence of
units. The transport's parameter is the layout.

### A layout is its leaves

A layout consists of a type of units and, for each *leaf type*, a writer and a
reader.

| Leaf | Writer | Reader |
|---|---|---|
| the natural below a bound `s`, for each bound | a number below `s` → units | units → the number and how many units it took, or nothing |
| a nominal type of the vocabulary | a value → units | units → the value and how many units it took, or nothing |

A reader cannot stop: units that are no value give nothing. The law of a leaf is
that for every valid value the writer gives units, and the reader on those units
followed by any others gives the value and the number of those units.

### The format of a type

The writer and the reader of every other type are composed of the leaves, by the
cases of the type. Nothing is generated and no layout has a member for a composite.

| Type | Written as |
|---|---|
| `index<s>` | the natural below `s` |
| `bool` | the natural below `2` |
| `nat` | the natural below `2^64` |
| a collection with a size | its elements, one after another; nothing where it is empty |
| a collection without a size | its length, as the natural below `2^64`, then its elements |
| a tuple, a record | its components or its fields, one after another |
| a variant of `k` alternatives | the number of its alternative, as the natural below `k`, then the payload |
| a nominal type | its leaf |

The format checks what it writes and reads: a number that is not below its bound
is not written, whatever the leaf would do with it, and a number that a leaf reads
out of its range is not read. The domain of a format is the values that *cross*:
the valid values of the type whose every `nat` and every length of a collection
without a size is below `2^64`.

A format has three refusals, none of which names a place: a value that does not
cross, units that are no value, and a stop of a leaf's function. Where every leaf
that a type reads has the leaf's law, the format of the type reads back every value
that crosses: what it wrote, followed by any units, is read as the value and those
units. The same holds for the stronger law, that a reader accepts only what the
writer wrote, where the leaves have it.

### Writing and reading a proof

The transport gives a refusal its stop.

| Event | The prover's writer | The verifier's reader |
|---|---|---|
| a message of the prover to the verifier that the proof holds | appends the units of the value; a value that does not cross stops `refused` at the message | reads a value of the type from the units that are left; units that are no value stop `reject` at the message |
| a coin that a line told, at a site that the layout carries | appends the units of the value | reads a value and compares it with the told one by the type's equality; a difference stops `reject` |
| a coin that a line told, elsewhere | nothing | nothing |
| the end | returns the units as the proof | units that are left stop `reject` |

A layout may *recover* a message: the proof omits it, and the verifier computes it
by a declared definition from the statement, in order, and the values that the
proof holds, in order. Such a proof is read whole before the verifier runs, in the
order of the protocol's events, and a message or a carried coin is then the value
read for its slot. A shape with a recovery is straight, with its events at
distinct sites.

Under the layout's law (each leaf of the record has the leaf's law, and the
equality holds of a value and itself) the transport carries: what the prover's
writer wrote for the messages and the told coins of a run whose values cross, the
verifier's reader reads back value by value, accepting every told coin, and
nothing is left. For a layout that recovers, this holds where each recovered
message is what its definition computes.

## The canonical layout

The layout `zkc::layout::canonical` has bytes for its units. Its leaves are the
natural below a bound in the fewest bytes that hold every number below the bound,
least significant first, and the codec of each nominal type of the vocabulary. The
format of a type is the [composition](#the-format-of-a-type) over those leaves.

| Type | Bytes |
|---|---|
| `index<n>` | the number in the least `k` bytes with `n ≤ 256^k`, least significant first. `index<1>` takes no bytes, a byte one, `index<2^64>` eight, `index<2^65>` nine. A number not below `n` is not read |
| `bool` | as `index<2>`: one byte |
| `nat` | as `index<2^64>`: eight bytes, least significant first. A `nat` that is not below `2^64` is not written |
| a collection with a size | its elements, one after another |
| a collection without a size | its length as a `nat` (eight bytes), then its elements. A collection whose length is not below `2^64` is not written |
| a tuple, a record | its components or its fields, one after another. The tuple of no component, and every type built from parts of no bytes, takes no bytes |
| a variant | the number of its alternative, from zero, as `index<k>` for a variant of `k` alternatives, then the payload of the alternative |
| `nonzero<F>` | as `F`; zero is not read |
| an element of a prime field | its natural in the width of the field, least significant first. A natural not below the order is not read |
| an element of an extension | its coefficients, lowest first, each as an element of the base |
| a point of `bls12-381.g1` | 48 bytes, the compressed form of the ZCash serialization format (draft-irtf-cfrg-pairing-friendly-curves-11, appendix C). Bytes that are not those of a point of the group are not read |

The domain of a format is the values that cross: the valid values of the type whose
every `nat` and every length of a collection without a size is below `2^64`. No
writer drops a part of a value of its domain, and no value is written as another; a
value outside the domain is not written.

A format has two laws.

- *Round trip of a prefix.* For a value of the domain and any bytes after it, the
  reader on what the writer wrote, followed by those bytes, gives the value and
  those bytes.
- *Canonical.* When the reader on bytes gives a value and the bytes after it, the
  value is of the domain and the bytes are what the writer writes for it, followed
  by the bytes after it.

So the writer is injective on the domain, the bytes of one value are never a proper
prefix of the bytes of another, and what a reader accepts does not depend on what
follows the value. The laws of a type follow from its structure: each way of
building a format (a number below a bound, a pair, a tuple, a repetition of a
fixed count, a repetition after its count, a choice behind its tag) has the two laws
when its parts have them.

The laws of a type with a point of G1 in it take one hypothesis, by name: the bytes
of a point of the group are read back as the point. It rests on the arithmetic of
the base field of the curve. That the reader of a point gives only a point of the
group, from exactly the bytes that the writer writes for it, takes no hypothesis.

## The limit on the work of reading

The width of a value on the wire and the work of reading it are different
quantities. A value of no bytes is a value, and a collection of them is its length
and nothing else, so a length of a few bytes can ask for any number of elements.
The reader of a format is the mathematical one: a counted collection reads as many
elements as its count, of whatever width, and ends by the count.

An executor reads under a limit on the number of elements of collections that one
reading of a value builds. The reader under a limit agrees with the reader whenever
it answers, with a value or with a refusal. When the limit is reached the run ends
with the limit: an end that is neither a return nor a stop of the program, since
the proof was not checked to the end. It is never reported as a reader that had no
value.

The limit holds wherever a format reads: in a function, and under the transport of a
role, so a verifier ends with the limit on a proof whose length asks for more elements
than the limit, of whatever width. A program that waits for a message that is never sent,
a value of a type with no value included, is waiting, and is not at the limit.

## The derived samples

A scheme may derive the prover's private coins. A coin of the prover that nobody
hears is then no request to the world: it is read by a plan of the same kind as a
public coin's, with the suite's decoders and their bounds, from the units that a
declared definition gives. (The *sampler* of [a run](meaning.md#runs) is
another thing: what answers the draws and the samples that a process asks of the
world. A scheme that derives its samples asks it for no private coin.)

| Operand of the definition | Content |
|---|---|
| the prover's inputs | every input that the prover holds, in the order of the entry's signature |
| the session | the bytes that the telling line starts on |
| the place | the versioned tag `zkc.core.sample/0`, then the path that reaches the coin (each application, each iteration and each attempt, in order), then the coin's key, as canonical bytes |
| the attempt | the number of the retried attempt that the coin is in |

The definition is applied once for a coin and gives the units of the coin's reach,
from which the value is read as a public coin's is. A coin whose reach is zero
applies no definition. The declaration names a definition for each reach that a
sampled coin has. The
bytes of two places are equal only for one occurrence, so a coin asked in another
iteration, under another application or in another attempt is sampled from other
bytes. A decoder that gives nothing at its bound stops the prover `exhausted` at
the coin. The session's bytes keep one secret under two schemes from one nonce.

## The retry

A scheme may retry one attempt of the prover, up to a bound. The retry is a
function around the prover under its lines and its writer: an attempt that stops
with the reason `abort` leaves nothing in a line's state or in what was written,
and the next attempt begins with both as they were at the attempt's beginning, at
the next number. At the bound the prover stops `exhausted` at the attempt. A stop
of a line is never an abort, so no line is the reason for another attempt.

The retried prover returns what its attempt that returns, under the lines and the
writer from their first states, returns, after the attempts that abort.

## The commit lines

A scheme may have commit lines. A commit line names the sealed type of its token,
three requests (`commit`, `opening`, `check`), a commitment module, and the
`answer` of the oracle's kind. The requests of the lines have distinct keys and
the lines distinct sealed names, and no line names a site of a key: the type of a
commitment's key is the unit.

A request of the entry is a line's where it has the line's key and the types of
that request. The operand is the tuple of what the module's member takes, and the
result is what the member gives, with the digest at the line's sealed type on the
program's side and at its representation on the member's:

| request | operand | result | member of the module |
|---|---|---|---|
| `commit` | `(key, data, blinding)` | `(sealed digest, state)` | `[key, data, blinding] → [(digest, state)]` |
| `opening` | `(key, state, [position; n])` | `proof` | `[key, state, [position; n]] → [proof]` |
| `check` | `(key, sealed digest, [position; n], [row; n], proof)` | the unit | `[key, digest, [position; n], [row; n], proof] → [bool]` |

A member that is generic in the number of rows is one definition for each number,
found at the request's number by its signature. The kind's `answer` is a function
from a data and a position to a row, and each request of a line is at its types.
The requests of one line are at one instance of its module: one type of the
digest, of the kept part and of the blinding, and one type of the proof at each
number of rows. The instance is read from the line's requests, in the order of the
entry's events: the first request that names a type gives it, and a request that
names another refuses the scheme at its site. It is not read from the module,
which has a member for each number of rows.

In a scheme with a commit line every request of the entry is a line's: nobody
hears it, it has the key and the types of one line's request, and the verifier
asks no `commit` and no `opening`. Any other request refuses the scheme. This rule
at an event is written once: the resolution refuses by it, and the record's check
is that its table of requests is what the rule finds at the entry's events, in
their order, with that the lines are apart. So the
verifier obtains a token only as an input or as a message, never from a service,
and a `check` gives it nothing to read: every request of the verifier is a
`check`, and every `check` of it is on a token that it was given or got. A scheme
with no commit line is as before: its requests are asked of the world.

The service of the lines answers each of those requests in place by the module's
member: it gives the member the request's operand, and replies with what the
member gives. For a `check` it replies with the unit where the member gives
`true`, and stops the role with the reason `reject` at the request's occurrence
where it gives `false`. A stop of the member is the role's stop. The service is
under the deployed role, outside the scheme's own lines, its transport, its retry
and its sampler:

```text
served prover   = service ( the deployed prover )
served verifier = service ( the deployed verifier )
```

For a scheme with no commit line the service answers nothing and the served roles
are the deployed roles. Not stated: that a run of a served role is a run of the
deployed role with its requests answered below by a world that computes the same
members; and nothing yet relates a `check` that returns to the `answer` of the
kind, which is what the ideal stage of a commitment is to say.

## What is stated of every scheme

- **The lines.** For every admitted program and every list of lines, each role
  under its sides is a projection of the protocol under the lines, and the protocol
  under them stops naming a role. This holds in both worlds of the telling line.
- **The transport.** Under the layout's law, what the prover's writer wrote is read
  back by the verifier's reader, for wires of one run whose values cross.
- **The retry.** The retried prover returns as its returning attempt does.
- **No abort from a line.** The telling line, the transport's writer and what they
  compute never stop with the reason `abort`.
- **Completeness on a run.** Take a scheme that declares no samples, and the
  protocol under its lines with the retried attempt at a number. For `k` below the
  retry's bound, or `k = 0` with no retry: where at each number before `k` it stops naming
  the prover with the reason `abort`, and at `k` it returns, on runs whose messages and
  told coins cross and, at `k`, whose recovered messages are what their definitions
  compute from the statement and what the proof holds of that run: under the
  layout's law the prover under its lines, alone, returns its part of the result at
  `k` with a proof, and the verifier, alone on that proof, returns its part. With a
  retry, the shape reaches the retried attempt at most once on a path. The
  statement is of one run and asks nothing of another value of a public coin, so it
  holds of a protocol whose abort reads its challenge.
- **Accepted, a coin is exhausted, or every attempt aborts.** Take a scheme that
  declares no samples, whose coins are derived or which is authored, at inputs whose
  statement crosses, and what the world gives beside the coins that a role hears: the
  other coins, and the answers to requests. With a retry, the shape reaches the
  retried attempt at most once on a path, and the interactive protocol is taken with
  that attempt at each number below the retry's bound; with no retry it is taken as
  written, at the one number `0`. Suppose that at each number, on every run of the
  interactive protocol whose coins that a role hears are any values that their laws
  allow and whose other given values are those: the protocol returns outputs that a
  condition holds of, or, where the scheme declares a retry, stops naming the prover
  with the reason `abort`; each message of the prover crosses; at each coin that a
  role hears, every valid value of the coin's type is one that its law allows, and
  crosses; and each message that the layout recovers is what its definition computes
  from the statement and what the proof holds of that run. Then, under the layout's
  law, one of three holds. At some number, before which the protocol under the
  scheme's lines aborts at every number, the prover under its lines, alone, returns a
  proof on which the verifier under its lines, alone, returns its part of outputs
  that the condition holds of. Or at such a number the scheme is derived and the
  reading of a coin stops `exhausted`. Or the scheme declares a retry and the protocol under its lines aborts at
  every number below the bound. Nothing is supposed of a run of the scheme.

- **The question of a coin names the statement and everything that the verifier has
  got from the prover.** In the world that asks a service, on every run of the
  verifier under its line, whatever it is given for the prover's messages and for
  the service's answers: the question of each coin is the session's bytes with the
  transcript of the statement and of what the verifier has seen up to that coin, in
  order: each message that it has got from the prover, with its site and its value,
  and each coin that the prover hears, with its site and its reach. A message that is got after the last question is in no question.
- **The question determines them**, for values that cross. Where the suite's unit
  layout reads back what it writes (each label of the scheme, and each value that
  crosses of the statement's and the absorbed messages' types): two statements of
  the entry's types whose values cross and two such sequences whose messages' values
  cross, with one question at a coin, are the same statements and the same
  sequences. So two runs of a verifier that ask one question, each at a coin, have
  one statement and have got, up to those coins, the same messages in the same
  order, with the same coins of the same reaches; the answers that the
  service gave to earlier questions are not in a question. That the values which a verifier is
  given cross is a condition of this statement and is not stated of the transport.
- **The question names the scheme.** The session's bytes that a resolved record of a
  derived scheme asks with are those of its declaration's session, which are
  different for two declarations and for one declaration over two sets of
  definitions that it reaches, where the vocabulary's encoding is injective. So the
  verifiers of two schemes ask no question in common at a coin. A request that a
  program makes of the same service by itself is not a coin's, and nothing is
  stated of it.
- **What a deployed verifier draws is the suite's replay of its question.** The
  verifier of a derived scheme where the coins are derived does what its line of
  the asked world does under a service that answers each coin's question by the
  suite's own members: `start` on the session's bytes, then `absorb` on each entry
  of the transcript and `squeeze` at each of its reaches, in order. Every run of
  the deployed verifier that returns is a run of the asked one with the same
  messages, in which the units of each coin that the prover hears are that replay
  of the session, the statement, every message got and the coins asked before. The deployed verifier may stop with a stop of the suite's `start` or
  `absorb`, and nothing is stated of the asked one then; where it returns, the
  two return the same.
- **No two coins of one run ask one question.** A transcript has, beside each
  entry's units, the reaches of the coins that asked after it, so each coin of a run
  asks with a transcript that records one coin more than any before it. The
  questions of one run of the verifier at its coins are all different, whatever the
  values and whatever the suite's unit layout; and so are the questions that the
  coins of a deployed verifier's returning run replay.

When a protocol is complete for a condition on its outputs is in
[the chapter on meaning](meaning.md#runs). Nothing is stated here of soundness,
knowledge or zero knowledge: those are statements of the asked world about the
service, made outside this specification.

## After the lines

The deployed prover and verifier are processes of one role each. How a role's
process under its lines is lowered to native code is not part of this
specification.
