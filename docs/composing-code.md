# Composing checked code

One example ties the contracts together. A loop reads a cell whose type depends on the
round. A helper takes the round number as a parameter. A sender calls the loop and sends
its result. One caller uses the same sender at two lengths. Another installs a package
that handles a send locally and uses the loop to update its state.

The [example and its proofs](../demonstrandum/DemonstrandumTests/Semantics/Function.lean)
show that extracting the helper preserves the process for every interpretation, including
failed calls. At lengths one and two a particular reader produces two different bits.
At the same length twice the sender still sends twice.

## Supplying a primitive

A primitive can inspect its declared naturals and the types of its declared families.
For a family of arity zero it can ask only for the type at `[]`. If the family came from a
loop, an extra argument could otherwise displace the current index. The written code
could then agree at every legal use and still change behavior after helper extraction.

Use [`FunctionMeaning`](../demonstrandum/Demonstrandum/Semantics/Spec/Function.lean).
Its input is `DeclaredStatics`. Read a family with its position, its arguments and a proof
of their count. Use `inputs.values` for the representation expected by type evaluation.

| A primitive's domain | How to supply its meaning |
|---|---|
| Can construct a result at every instance with typed arguments | `.total` with the result function |
| May decline a call by its declaration | `.guarded` with the proof of the guard and an option-valued function |
| Unguarded and some raw instances have an empty result type | `run` with the proof `defined` that it answers whenever the result type has a value |

The check of a unit's vocabulary requires `FunctionDecl.canReturn`. An unguarded declaration can rely
on the classes of its parameters and on the values it takes. For example, a function can
pair a supplied index below `n` with a Boolean even if `n` could be zero. A function that
takes no values cannot promise that index at arbitrary `n`. The
[structural check](../quod/Quod/Datum/Ty/Facts.lean) recognizes a sequence of literal
length zero even at an empty item type, including inside another sequence. Its item must
still be in scope. The check does not assume that an input sequence has a first element
or that a variant chose a particular case.

For checked calls the [domain law](../demonstrandum/Demonstrandum/Semantics/Checked/Function.lean)
supplies the result condition from typed inputs. The call does not traverse the result type
to decide that condition. Checking admission of a ground operation can still inspect its
types. The [existence theorem](../demonstrandum/Demonstrandum/Semantics/Signature.lean)
gives an interpretation over inhabited carriers and supplied formats. It makes no claim
about the computation, format laws or security of a particular implementation.

## Calling a core function

The [core](../quod/Quod/Datum/Core.lean) declares the functions on the language's own types,
and every unit has them in scope. A function is the core's when three things hold.

- Its meaning reads only the language's own types. Of a primitive type it reads only what an
  interpretation gives every primitive type alike: its format and its equality.
- Code cannot write it, or can write it only through a check that cannot fail or through a
  loop or a branch whose only purpose is plain data.
- It is total. A partial operation says so in its result type.

A composition of core functions is written as code. A unit declares no function that the core
has. The structure of a primitive type (a field's arithmetic, a group's law, a hash) and the
structure of a protocol stay with a unit.

Sizes are sums, products and powers of two. Positions and sequences follow them. The static
naturals of a function name the sizes in the order of the values that carry them, the outer
first: `bounded.pair` at `(n, k)` takes a position below `n` and a position below `k`,
`bounded.split` at `(n, k)` returns that pair, and `sequence.chunks` at `(n, k)` returns `n`
rows of `k` items. Code that takes the rows of a level, splits a position and pairs it again
writes the three calls at one pair of static naturals. A product of sizes is one size in either
order, so the order is a convention of the declarations.

| Function | Statics | Type | Meaning |
|---|---|---|---|
| `data.eq` | a type of data | `[T, T] → bool` | whether the two values are equal |
| `bool.or`, `bool.and`, `bool.not` | | | |
| `nat.add`, `nat.mul` | | `[nat, nat] → nat` | |
| `nat.lt` | | `[nat, nat] → bool` | whether the first is below the second |
| `bounded.of` | `n` | `nat → variant [unit, bounded n]` | the natural as a position, where it is below `n` |
| `bounded.natural` | `n` | `bounded n → nat` | the position as a natural |
| `bounded.is` | `n` | `[nat, bounded n] → bool` | whether the natural is the position |
| `bounded.add` | `m`, `n` | `[bounded m, bounded n] → bounded (m + n)` | the sum |
| `bounded.left` | `m`, `n` | `bounded m → bounded (m + n)` | the same position |
| `bounded.pair` | `n`, `k` | `[bounded n, bounded k] → bounded (n * k)` | the first times `k`, and the second |
| `bounded.split` | `n`, `k` | `bounded (n * k) → tuple [bounded n, bounded k]` | the quotient and the remainder by `k` |
| `bounded.reverse` | `n` | `bounded n → bounded n` | `n - 1 - i` |
| `bounded.bits` | `n` | `bounded (2^n) → sequence bool n` | the bits, the lowest first |
| `sequence.get` | the position, the items after it | | the item at a position known statically |
| `sequence.item` | `n` | `[sequence T n, bounded n] → T` | the item at a position of the run |
| `sequence.update` | `n` | `[sequence T n, bounded n, T] → sequence T n` | one item replaced |
| `sequence.append` | `m`, `n` | `[sequence T m, sequence T n] → sequence T (m + n)` | the first, then the second |
| `sequence.chunks` | `n`, `k` | `sequence T (n * k) → sequence (sequence T k) n` | `n` rows of `k` |
| `bytes.concat` | | `[bytes, bytes] → bytes` | the bytes of the first, then those of the second |
| `format.write`, `format.read` | a profile, a type of data | | a value as bytes, and back |
| `coin.decode` | a coin type | `bytes → variant [unit, T]` | the coin that bytes reduce to |

`data.eq` compares values of one type of data. It is the equality of the typed values: the
carrier of a primitive type is the mathematical object, and an interpretation says how its
equality is decided ([`Interpretation.equal`](../demonstrandum/Demonstrandum/Semantics/Spec/Interpretation.lean)).
Any two decisions of one equality agree, so that field carries nothing to trust. A relation
coarser than equality, between two representations of one element, is a unit's function.
No code compares two handles.

`coin.decode` reads all of its bytes as one natural, the low byte first, and gives the value of
the type at the residue of that natural modulo the number of the type's values. A Boolean and a
natural below a bound have their values in order by themselves. For a primitive type an
interpretation says how many values there are and which one is at each natural below that number
([`Interpretation.ranks`](../demonstrandum/Demonstrandum/Semantics/Spec/Interpretation.lean)),
with a proof that each value is at exactly one. The function gives no coin where the bytes are too
few for the number of values (`reduces`), at a primitive type that the interpretation does not
rank, at a sequence and at a tuple.

The functions on sequences do not read an item, so the item's type may hold a handle.

`bounded.add`, `bounded.left`, `bounded.pair` and `bounded.split` have a result type with no
value by its form where a bound is zero. Their arguments have no value there either. A core
function returns at every typed argument by
[a theorem about its meaning](../demonstrandum/Demonstrandum/Semantics/Checked/Function.lean),
and the rule on the form of a result is a rule of a unit's functions.

A difference of two naturals and a division of a natural with no bound are not declared:
each comes with its first use, in a form whose result type says where it has no answer. A
position that is already below a product divides by `bounded.split`.

## Listing an operation

The vocabulary of an item declares every operation that an interface of the item lists, whether or
not a body performs it. This is asked of the signature of a definition, of a slot and of a package,
and in a package also of the operations that it provides and of the kinds that it holds. A core
operation is declared everywhere, and the operations of a kind are declared with the kind. In the
same way it declares every primitive type and every kind that a written type names, the function
that reads a kind, and every function and operation that a body uses. The
[check](../quod/Quod/Datum/Check/Code.lean) names one that has no declaration, as what it is, and
the place that has it: `.undeclared (.kind key% "codeword") "slot"`. An operation of a kind is named
as its kind. Where several have none, it is the first in the order in which the check reads.

So code that performs nothing itself, and calls a helper that asks a hash, declares the hash. The
least vocabulary of an item (`Def.least`) has what the interfaces list. An item that passes its
check passes it with a part of its vocabulary exactly where that part is a vocabulary that passes
its own check and declares what the item mentions
([`Def.check_iff`](../quod/Quod/Datum/Check/Header.lean)). What a part declares, the whole
declares alike: a vocabulary that declares an operation with another reply is no part, and the law
says nothing of it.

A parameter of an interface is bound where the code is used, by operations that the item does not
know. They are declared in the vocabulary of the use, as a family's type is written in it
([`Header.fits`](../quod/Quod/Datum/Resolved.lean)). The item is the same under every binding and
need not declare them.

## The units that stand beside code

Code names a vocabulary, and a deployment has a larger one, with the functions and the operations of
the line, of a hash and of the other units. What the code means does not depend on them. At every
interpretation that holds the vocabulary of the code and gives its functions the same meanings, code
that passes its check is one process, which asks the same operations of the same values. This is
[`meaning_over`](../demonstrandum/Demonstrandum/Semantics/Over/Meaning.lean). It holds at all static
naturals and values, also where the code ends with a fault, and also under packages.

So what the code of a text means is computed once, at the vocabulary of the text, and is said of
every deployment that has this vocabulary with the same meanings. The
[equal ratio over the line](../schemes/QuodSchemesTests/EqualRatioLine/OwnVocabulary.lean) is
computed so over any field, where the text has the functions of the field alone, and is read at the
deployment with the transport beside them.

Two things are asked beside that the deployment has the vocabulary of the code, and
[each is needed](../demonstrandum/DemonstrandumTests/Semantics/Over.lean).

- The code passes its check in the smaller vocabulary. Code that calls a function which it does not
  declare ends with a fault there, and may have a value at a deployment that has the function.
- The deployment gives each function of the smaller vocabulary the meaning that it has there
  (`Interpretation.Has`). The key of a function alone says nothing of what it computes.

The law is about the process. How its operations are answered, as what a table of a hash holds or how
a coin is drawn, is said of the world that the process runs in, and not here.

## The function that code is

Code names a value by its position and says the length of each sequence in its type. A proof about
what the code computes wants the function.
[*Typed code*](../demonstrandum/Demonstrandum/Semantics/Unsized/Code.lean) is code with the shape of
each value beside it, where a sequence has a value at every natural and no length. Its function
(`Function.value`) is defined by recursion on it, so at given typed code it unfolds to the function
that an author would write. Whether typed code is a definition in hand is a closed question
(`Function.is`), which the kernel decides.

Where it is, and the definition passes its check,
[`Function.meaning_eq`](../demonstrandum/Demonstrandum/Semantics/Unsized/Means.lean) says what the
definition means at typed arguments, at every value of its sizes: that function, of what the code
reads of the arguments, written at the type of the result. Of an argument the code reads the value
without its lengths, with some value past the end of a sequence, or any value without lengths that
the argument is written of (`Shape.Written`).
[`Judgement.meaning_eq`](../demonstrandum/Demonstrandum/Semantics/Unsized/Decides.lean) says it of
code that may reject: it computes a value or nothing, and rejects where there is nothing.

Two things are asked, and
[each is needed](../demonstrandum/DemonstrandumTests/Semantics/Unsized.lean).

- The definition passes its check. Code that reads past the end of a sequence is typed code, whose
  function has a value there, and the code ends with a fault.
- The functions that the typed code calls are those of the interpretation (`Interprets`). Over the
  arithmetic they are the sum, the difference and the product of a ring and the element that a
  natural is, and [`Arithmetic.means`](../library/QuodLibrary/Arithmetic/Unsized.lean) is the
  theorem at every interpretation that has them, whatever units stand beside.

Typed code covers a part of code, which its module states, and for code that may reject
[`Decision`](../demonstrandum/Demonstrandum/Semantics/Unsized/Decision.lean). Code with a search, a
variant or a handle, and code that performs an operation, is outside.

## Keeping a value for each handle

A package answers operations by code with a state. An operation of a kind of oracle message
makes a handle or is asked through one, and a package gives a kind one of two meanings.

- It *serves* the kind. Its bodies read the name of a handle and make the handle that a natural
  names, and its state keeps whatever a name stands for.
- It *holds* the kind: `Package.holds` lists the kind with the type of the value that is kept of
  each handle. The interpreter makes the handles and keeps the values in a table beside the
  state. It gives none of these handles to a body of the package, so none can read, count or
  compare their names.

| Body of | In scope after the state | What it gives with the next state, where the kind is held |
|---|---|---|
| `receive` | nothing | the value kept of the new handle |
| `send` | the payload | the value kept of the new handle |
| `query` | the value kept, then the index | the answer |

The name of a handle is its place in the table, over all the kinds that the package holds. A
query at a name past the end or at a handle of another label ends with a rejection. The table
starts empty where a body is run under the package and is gone at the end of the run, whose value
is the body's result and the last state. The choice is made kind by kind. A declared operation and
a kind that is not held are answered from the state and leave the table as it is, so for a package
that holds nothing the table takes no part
([`evalPackage_none`](../demonstrandum/Demonstrandum/Semantics/PackageStep.lean)).

A name there means a place in that package's table and nothing to any other code. So checked code
has one property, whatever it is composed of: **a handle of a kind that a package holds is made by
that package alone, and reaches no operation, package, slot, parameter or result outside it.** It is
[proved](../demonstrandum/Demonstrandum/Semantics/Checked/HeldHandles.lean) of every run in the
instance of a definition (`code_holdsApart`) and of a package (`package_holdsApart`), where the
code in hand is checked (`Resolved.checked`). The rules of the
[check](../quod/Quod/Datum/Check/Code.lean) are for it.

Of a package that holds a kind:

- Each kind is held once, is declared, and has a body for `query`. The type of the value kept is in
  scope over the package's static parameters followed by the kind's.
- The state and every value kept are data. A type parameter is data where its class is, the kind's
  own parameters included.
- The package provides no declared operation with a parameter whose type may hold a handle of a held
  kind.

Of a body under such a package:

- No value in scope at the run and no result of the body may hold a handle of a held kind. A type
  parameter counts as holding one unless its class is data.
- Of the operations around the run it may perform only those that are of no held kind and that take
  no handle of one. That goes for what the body performs by itself, through a slot and through a
  parameter of an interface, which may be used there only directly, where its bound is `queries`. An
  operation with a parameter at a type parameter that is not data is refused at every type.
- It stands in no body that makes handles of a held kind, and a package that it runs another body
  under holds those of the held kinds that it serves. A package that relays the queries of a held
  kind serves it and is refused.

The signature of a package shows the keys of the held kinds, and a package fills a slot only where
the two signatures show the same keys in the same order. The signature of a slot for a definition
does not show which packages its filler runs bodies under. So an instance is checked for that:
where one of its packages holds a kind, no filler of the instance reaches a package that serves
the kind and does not hold it (`Header.fillersApart`). The condition is asked of all the fillers of
the instance, whether they are called under the package or beside it.

The check tests refuse one case for each rule
([the package](../quod/QuodTests/Datum/Check/Holding.lean),
[where its handles may not go](../quod/QuodTests/Datum/Check/Confined.lean)), and the
[runs](../demonstrandum/DemonstrandumTests/Semantics/Checked/Holding.lean) show the names, the
rejections and what refused code would do. Checked code under any checked package is safe,
whatever the package holds, by the
[law of a checked package](../demonstrandum/Demonstrandum/Semantics/Checked/Package.lean).

## Replacing a filler

Use [`Environment.Agree`](../demonstrandum/Demonstrandum/Semantics/Checked/Congruence.lean)
to compare fillings of a checked definition or package. Families must agree at the
arities of the header, and slots and packages must have the same meanings. When the
families stay in place, `Environment.Agree.of_fillings` reduces this to ordered pairs of
fillers and their leading size arguments. Apply `meaning_congr` or
`packageMeaning_congr`. Check the interfaces of both instances independently.

Equality of processes preserves the operation nodes and exits. Local work needs its own
argument. The [cost bound](../demonstrandum/Demonstrandum/Semantics/Spends.lean)
on operations does not reconstruct attempts to evaluate pure primitives.

## Filling what code leaves open

A definition or a package names what it leaves open: naturals, families, interfaces, slots and
packages. [Code in hand](../quod/Quod/Datum/Resolved.lean) is the definition with all of them bound,
each filler code in hand too, at leading naturals written over those of the code that holds it. It
is a tree with no name to look up, and a statement speaks of code in that form.

- `Resolved.fits` asks that each family is of its class, that each parameter of an interface is
  bound within its bound, and that each filler has the type of its slot at its leading naturals. The
  order of the fillers is that of the slots.
- [`Resolved.checked`](../quod/Quod/Datum/Check/Code.lean) asks it of the code and of every filler
  below, in one vocabulary, and checks the code of each.
- A filler of two slots stands in the tree twice, and each call of it is a call of its own. An
  implementation with the right types can still behave differently: the check does not compare what
  two fillers do.

For a description whose protocol slots are filled see
[the next guide](descriptions.md#fill-a-protocol-slot).

The [digest of code in hand](../quod/Quod/Codec/Digest.lean) is SHA-256 over its parts. A definition
or a package is hashed alone, and a node has the digest of its part, what the part is bound at, and
the digests of its fillers with their leading naturals. So a part that is used twice has one digest,
and a change of a part touches the digests on the way to the root and no other.
`Resolved.eq_or_collide` says what an equal digest tells: the two pieces of code are one, or two of
the sequences of bytes that were hashed for them (`Resolved.inputs`) are different and have one
SHA-256. The digest says nothing of whether the code is checked. An
[instance](../quod/Quod/Codec/Instance.lean) names a verifier by it, and a
[release](development.md#releases) has the sequences of bytes behind it.

## Reading a decision

A message label determines its types. A `QueryPosition` adds proof of admission to the
index at the use. The [reader laws](../demonstrandum/Demonstrandum/Semantics/Kind.lean)
relate a written call under the caller's binders to the read at a ground label. Each
kind supplies explicit static arguments to an unguarded function. Its parameter and
result types after substitution must agree with the payload, index and answer. For
example, a block at parameters `(row, n, T)` can use the core sequence reader at
`(n + 1, T)`. The row is still part of the label checked at each query.

At a given view, prove `ReadsFrom sent process` by following the actual answers of the
store. Each requested name must have a message of its label at that position. The
[decision theorem](../demonstrandum/Demonstrandum/Bridge/Program/Decision.lean) compares a run
against this store to the ideal interaction with the same ordered messages. Both may
append further messages and the ideal table may use arbitrary salts. The result covers
adaptive queries, rejection and missing verdicts. The comparison alone assumes a view
and a table.

For a [selected public decision](../demonstrandum/Demonstrandum/Bridge/Program/PublicDecision.lean),
`Execution.run_selected` derives the restriction to queries and shows that the run
preserves both the table and the service state. With the matching live verifier of a
checked description and a successful positioned hearing, `selectedDecision_issued` derives
`ReadsFrom` for the returned view. Every handle used in a query was issued after the initial prefix,
even when an earlier message has the same type. The [worked example](../demonstrandum/DemonstrandumTests/Bridge/Program/PublicDecision.lean)
uses the programs of a checked description.

More generally, [`Model.runs_no_fault`](../demonstrandum/Demonstrandum/Bridge/World/Safety.lean)
rules out a fault in the support of any checked entry that reads the world's table rightly
(`Execution.readsRightly`), run with the right number of static arguments, well-typed
inputs without handles and the interface coverage checked by `Execution.covers`. Checked
code may have a package that makes handles of a kind, from names or for the values that it
keeps, and then a name that it asks the table at need not have been issued. The entry reads the
table rightly where it makes no handle (`Resolved.makesNoHandle`), so every name that it asks at
was issued, or where the operations of its interface hold no query of a kind, so it asks the
table at no name, whatever handles it makes. The programs of a checked description make no
handle. This leaves rejection and stopping possible.
Every successful return also reads at the declared result type.
[Selected goals](selected-goals.md) supply the other hypotheses of the theorem
for the entries the game runs, including a proof returned by the prover; that the
generated code reads the table rightly is decided on the code.

For an actual output value, `idealInteraction_accepts_value_iff` needs no prior
access proof. At a fixed view and table the query-only computation returns the value
exactly when the ideal interaction accepts it. Either result implies `ReadsFrom`.
An arbitrary process can also write, so this comparison requires the read-only
restriction. The [tests](../demonstrandum/DemonstrandumTests/Statement/Store.lean)
include a successful sender that cannot serve as an ideal decision.

[An absent name](../demonstrandum/DemonstrandumTests/Bridge/Program/Named.lean) illustrates why
access matters for the other verdicts. The ideal lookup rejects every output at that
position. The code runner faults, even if the continuation would ignore the answer.
The fault is a missing verdict. The game of soundness counts it for no one.

## Comparing role deployments

A deployment fixes which roles run together and in which order the sides answer.
[Comparing a link with the program of its union](descriptions.md#compare-separate-and-joint-runs)
requires a schedule, a law for each allowed exchange of requests and a choice of exit labels.
A local stop can precede a rejection when the roles run apart. The two runs then agree
on acceptance and end differently: one has no verdict and the other rejects. Every game
of a property reads a run at acceptance, so a comparison that preserves acceptance and the
other winning conditions carries a bound from one deployment to the other. A proof using
it must still relate the players, budgets, observations and distributions of the two games.

In the [broadcast example](../demonstrandum/DemonstrandumTests/Semantics/RoleOrder.lean)
all programs and the decision come from one checked description. The two judges use
different slots. One stops on a false bit and the other rejects it. Changing the order
of the sides changes the verdict even with a stateless handler, while the two runs agree
on acceptance. Exchanging the two local calls in the description
keeps every single-role program, the signature and the decision identical. The two
combined programs give different verdicts on the same input. The theorem `noRecovery`
rules out reconstructing the combined verdict from just that information.
