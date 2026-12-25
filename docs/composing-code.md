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
operation is declared everywhere, and the operations of a kind are declared with the kind. The
[check](../quod/Quod/Datum/Check/Code.lean) refuses the first operation without a declaration by
its key, or by the key of its kind, and says which place lists it: `.undeclared key% "draw" "slot"`.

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

## Linking a stored entry

Call `store.link vocabulary entry` in program mode. Its checked result gives both
`result.code` and `result.tag naturals`. Use `store.resolve vocabulary entry` for an optional
definition alone, or `scheme.tag store vocabulary` for an optional verifier tag. Pass
`statement := true` only to link code for a statement. A statement itself uses code in hand
and imports no store.

- A reachable name must have exactly one occurrence. Unrelated components and storage
  order have no effect on success, code or diagnostics.
- Every edge keeps its position and leading arguments. A shared child is checked once
  during linking. Each occurrence still has its own call. A cycle, a protocol edge on a
  definition or package, a wrong kind or a binding that does not fit prevents linking.
- [`Store.resolve_eq_some_iff`](../quod/Quod/Store/Link.lean) characterizes success by a
  checked vocabulary, [finite bindings](../quod/Quod/Store/Binding.lean) to the actual open
  items and recursive code checks. A [raw walk](../quod/Quod/Store/Graph.lean) alone
  can traverse a cycle. It succeeds exactly when each reached name occurs once.
  `Store.walk_error` locates a reachable missing or duplicate name on failure.
- Given `h : store.walk entry = .ok walk`, `(Store.coverage h).agrees` justifies using
  `Store.mk walk.finished` in place of the original store. Its `below` lemma gives the
  same agreement at every reachable child. See
  [linking from the completed items](../quod/QuodTests/Store/Order.lean).

For a [protocol root](descriptions.md#link-a-protocol-root), use `store.linkDescription`
or select a batch with `store.programs`. A protocol edge must designate a linked
description. A verifier tag still requires a linked ordinary definition.

The [verifier tag](../quod/Quod/Store/Tag.lean) hashes the ordered first visits and the
supplied naturals with the same framing as before. It does not check the number of entry
arguments, the calling convention, the prover, keys or goals.

Each [digest](../quod/Quod/Bytes/Digest.lean) occupies exactly 32 bytes. The tag input
determines both lists uniquely. For two successful links in one vocabulary,
`Resolution.eq_or_conflict_of_tag_eq` says that an equal tag gives the same entry,
naturals and resolution unless different tag inputs have equal digests or a shared
name denotes different items across stores. The [same-store
proof](../quod/QuodTests/Store/Order.lean) excludes the latter case within a single store.
Two [raw stores](../quod/QuodTests/Store/Resolution.lean) can disagree that way.
Trust in those names requires canonical bytes and recomputing each digest at ingestion.
The comparison makes no assumption about collision resistance.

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
uses programs retrieved from a checked store.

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
