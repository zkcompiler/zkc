# The native side

`erat/` is a Cargo workspace: a second implementation of what a compiled program needs to run.
Nothing of it is proved. [Its tests](#tests-of-the-native-side) compare it with Lean's definitions
on cases that Lean writes.

This page is for whoever changes it. [The page on releases](releases.md) says how its command `erat`
proves and verifies with files. A path such as `run/src/machine.rs` is below `erat/`.

## The crates

| Crate | Folder | Holds |
|---|---|---|
| `erat-code` | `code/` | code in hand as data, with the reader and the writer of its canonical bytes |
| `erat-run` | `run/` | the interpreter of code in hand, the formats of values at bytes, and the functions of the core and of the units |
| `erat` | `tool/` | deployments: the units that a program takes its functions and its hashes from, and the rule by which an operation becomes the input of a hash; the samples of a prover; programs and instances of schemes from a release, each by its digest; and the command `erat` |
| `erat-cases` | `cases/` | what the tests of the others share: the cases that Lean writes and what reads them, and makers of programs, uses of units, releases and runs of a command |
| `erat-by-hand` | `by-hand/` | [four protocols as a person writes them](#programs-written-by-hand), to be timed beside a run |

No crate has `unsafe` code, and the first two use no standard library. The workspace depends on
`num-bigint` and `num-traits`, since a natural of code has no bound, on `sha2`, an
implementation of SHA-256 that is not Lean's, and on `getrandom`, which gives the random bytes of
the operating system. `erat-by-hand` alone has `fiat-crypto` too, and nothing that makes or checks a
proof for a user depends on it.

A change of the canonical bytes in `Quod.Codec` is made in the table of `erat-code` too, and one
of the meaning, of a function of the core or of a unit in `erat-run`; the cases are written again
with it (`just cases`).

## The reader and the digest of a program

**The reader** (`erat-code`) gives code in hand from its canonical bytes and back (`decode`,
`encode`). Each type is one table (`code/src/code.rs`) with the order of its fields and the tags
of its cases, from which the type, the reader, the writer and the names come. The tests ask for
the feature `words`, which gives the names of what a tree holds and is off for a user of the
crate.

It gives the answer of Lean's reader on all bytes but one kind: it refuses code that is
nested deeper than `erat_code::DEPTH`, 128 levels, which bounds its stack. Each record and each
case that stands in another counts as one level, so 61 branches in each other are read, each a
statement in a body, and 124 fillers in each other; the programs of the schemes are at most 22
levels deep. Lean reads deeper code. Here such code is refused, with a reason of its own
(`TooDeep`), and is never read as other code.

**The digest of a program** names it in a [release](releases.md). `Quod.Codec.Digest` defines it: a
SHA-256 for each definition and each package, and one for each of them in use, over a record that
names by digest what it is made of (`erat_code::Node`). The bytes of each say which kind of item
they are (`erat_code::ItemKind`). The tool is given a digest, which a test of a scheme pins
(`QuodSchemesTests.<scheme>.Digest`) or the record of an instance names (`Quod.Codec.Instance`), and
takes the program from the items with these SHA-256 (`tool/src/release.rs`, `Release::program`). So
it runs the program that was hashed, or two sequences of bytes have one SHA-256.

## The interpreter

**The interpreter** (`erat-run`) runs code in hand at naturals on arguments, each the bytes of a
value of its type, and gives the bytes of the result (`Program::run`). `run/src/machine.rs` follows
`Demonstrandum.Semantics.Spec.Eval` form by form. A run of code that Lean's check accepts ends as
the meaning does, with a result, a rejection or a stop, or it is refused with a reason (`Refused`),
or it is not run to its end for want of something that the machine is to give, such as memory
(`NotRun`), or of a sample (`NoSample`): none of these three says what the program means. It is
refused where a value is above the limit that the caller gives (`Limit`), where bodies are run in
each other deeper than `erat_run::DEPTH`, 128, where packages hand on a type of more than
`erat_run::TYPE_DEPTH`, 128, levels, where the code declares what no unit in use declares alike,
where an instance binds a primitive type that none declares, and where nothing answers an operation.
The declarations are compared before anything is run. What no package of the program provides is
answered by the caller (`World`).

The limit is one number: the most bytes of a natural and of a string of bytes, the most items of
a sequence and the most rounds of a loop. A value that is read from bytes in one step, an argument
among them, the reply of a hash and a sample have no more items than that in all their sequences
together. Of a primitive type and of a type of bounded naturals the limit is asked before a value is
made, of the greatest natural that a value may have and of the bound, so it refuses each value of
the type or none. Of the arguments of each unit in use it is asked before anything is read. A run
makes each value with the limit at hand, and what is surely above it, such as a power of two
at a long exponent, is refused before it is computed. The equality of two types may be above the
limit too, as where the bound of one is such a power: then the run is refused, and the types are
not taken for different ones.

The limit is for what an argument may say, which is how long naturals and strings are. It bounds
neither the memory nor the time of a run. These are the program's and its units': the code and its
naturals say how many values it makes, of what types, in how many rounds, and over how many places a
sum in a size goes, and the arguments of a unit how long its functions and the test of a value take.
To read an element of `prime_group` is to take a power by the order, for each element that a claim
or a proof has. Its time goes by the bits of the order and by the square of those of the modulus: it
is eight times as long where both have twice as many, and may be hours where both are far below the
limit. A value takes forty bytes beside what it holds. A sequence that is made of naturals below
256, such as a digest, holds one byte for each, and any other holds a value for each item; it holds
values still where an update leaves nothing but such naturals in it. A program can make many values
in one step, or one that holds another twice at each of many levels; such a run takes long, or ends
for want of memory without a result. The two depths bound the stack: 2 MiB hold a run of checked
code, in a build without optimisation too.

The interpreter asks nothing of the check, so it is for code that Lean has checked: a run of code
that the check refuses may end otherwise than its meaning, and may exhaust the stack.

## The units and their types

**The units** (`run/src/unit.rs`). What a unit declares at a use is data: its types, functions and
operations, and all that they are written over. Its record in Lean gives them
(`Quod.Datum.UnitRecord.declares`), and a [release](releases.md) has them under the digest that the
pin of the use names. So an operation needs nothing here but the hash that the use names. A kind of
messages is declared by no unit: the commitment that serves it holds it in the record of the
deployment, and a program that takes a kind is to have it in the same words. A unit that declares no
function and no primitive type, as the commitment in the clear, is run with no line of Rust that
speaks of it: what a commitment computes is in the code of a program. What no data gives
stands in a row of `erat_run::LIBRARY`, which is found by the name and the version of the unit: a
function for each that the unit declares, and the primitive types at the arguments of a use, which
are to be those that it declares there. A unit that declares a function or a primitive type and has
no such row is refused. The row holds the digest of the meaning that its functions are written for,
as the unit's record in Lean has it (`Quod.Datum.UnitRecord.meaning`), and a use whose pin names
another is refused. Where that digest changes, a test fails until the row has the new one: whoever
writes it there reads whether the functions still have the meaning.

**The values of a primitive type** are known by naturals (`erat_run::Primitive`). The row of the
unit gives the number of bytes in which each is written, the low byte first, and which naturals are
values:

- each below a size, the rank of its value, as a presented type has it in Lean
  (`QuodLibrary.Arithmetic.Presented`). A coin and a sample of such a type are drawn by the rank.
- those below a size that pass a test, for a type of Lean that has no ranks
  (`Demonstrandum.SuppliedType`). Bytes of another natural are refused as no value of the type, in a
  claim, a witness and a proof alike. Such a type has no coin and no sample, and is declared so.
- each that the bytes hold, for such a type whose values are all the strings of so many bytes.

A use is refused where no natural is below the size, or where the bytes do not hold each that is.

The unit `arithmetic` has one type, the field, with ranks, and takes both numbers from its use. It
computes with ranks modulo the first number, so its elements are the integers modulo that number.
The element of a natural is the remainder of the natural. An inverse is found by the extended
algorithm of Euclid, and where an element has none it is zero, as in Lean
(`QuodLibrary.Arithmetic.inverses`): the modulus may be no prime.

The unit `prime_group` has two, and takes four numbers: a modulus, an order, and the bytes of an
element and of a scalar. The scalars are such a field modulo the order. An element of the group is a
residue below the modulus whose power by the order is one, which is tested; zero is none. The sum of
two elements is the product of the residues, and the multiple of an element by a scalar is the
power. The time of a power tells of the scalar, which may be a witness.

The units `tree` and `flat` have one, the digests of a use, each a string of as many bytes as the
use says, one at least. A program asks the hash at digests that are sequences of bytes, and says
a digest as a value of the type, whose format is the bytes: the format of a sequence takes two bytes
for each byte from 128 up. The two functions of the unit go between the two. The type and the
functions stand under the key of the use, as the operations of the unit do.

Whether the modulus of a field is a prime is not looked at here, and of a group neither whether the
two numbers are primes nor whether it has as many elements as its order. A theorem over them asks
for it.

## The hash of a deployment

**The rule of a hash** (`tool/src/rule.rs`). An operation of a unit whose use names a hash is
answered by that hash at one sequence of bytes. In Lean the rule is `Demonstrandum.HashRule.input`.
[The page on the bytes of a proof](proof-bytes.md#the-question-and-the-reply) says what these bytes
are, and [`Demonstrandum.Statement.Rule`](../demonstrandum/Demonstrandum/Statement/Rule.lean) which
operations have such an input and what is proved of the rule. An operation that has none is refused.

Where a line goes on, the full pieces that it has stay at the front of the input, with the tag
before them, and nothing that stands there tells the static values or the reply
(`Demonstrandum.HashRule.write_of_front`). So a hash that takes its input from the front goes on at
the next question of a line from where it was. In `erat` the world of a run keeps for each operation
its first argument at the last question and the state of the hash behind the full pieces of that
argument (`Front` in `tool/src/rule.rs`). Where the first argument of the next question begins with
these pieces, no byte of them is hashed again, and elsewhere the hash begins again. The two are
compared by their bytes where they do not stand in one place, so what a world answers does not say
what it was asked before.

The line of a proof has the whole claim in it, goes on with each message and is asked at each block
of coins. It is hashed once in a run, where the run holds it. A message is put behind it in the
buffer in which it stands, so it is not copied for that (`Text::then` in `run/src/value.rs`). A
string is a part of such a buffer and keeps the whole of it, which is no longer than the limit.

One hash is known by a name, `sha2-256.mgf1`. The functions that are known stand with their names in
`Demonstrandum.HashRule.functions` in Lean and in `HASHES` in `tool/src/hash.rs`, and a test
compares the names and the numbers of bytes. A name that is not known answers nothing: there is no
case of it, and `erat` refuses it. What a use answers to an operation of its unit, from the input to
the value, is `Demonstrandum.HashRule.answer`, and the cases are written with it. That the function
in Rust is the one in Lean is not proved: the cases compare the two at each hash that they ask. A
statement asks a random function instead, and that a hash at these inputs is as good as one is
assumed and not proved.

What is published of an instance asks that the hash of each use answers every operation that its
unit declares, and that the declarations show it (`Demonstrandum.HashRule.answerAll`). `erat` asks
the same of the deployment of an instance (`Hash::answers` in `tool/src/hash.rs`) and refuses the
instance where it is not so.

A hash whose input is elements of a field, and no bytes, has no name here. How an operation becomes
such an input would be another rule beside this one, with laws of its own.

## The samples of a prover

**The samples of a prover** (`tool/src/sample.rs`) are drawn from random bytes that the caller gives
(`Random`), such as those of the operating system (`System`). A natural below a bound is drawn from
as many bits as the greatest one has, and drawn again where it is not below the bound; where 256
draws give none, or the source fails, the run ends without a sample. So each value is as likely as
each other one, whatever was drawn before it, as a sample is in Lean
(`Demonstrandum.Sampling.draw`). That rests on the source: each string that it gives is to be as
likely as each other one of its length, whatever it gave before. A verifier has no source: its world
answers hashes alone. Nothing hides a sample or a witness from one who measures the time of a run or
reads its memory: the arithmetic of `num-bigint` does not take the same time for each value.

## Programs written by hand

`erat/by-hand` has the prover and the verifier of four schemes as a person writes them, from the
texts and from [the page on the bytes of a proof](proof-bytes.md): the equality of two logarithms,
sum-check of a table, and two that call it, the tree of products and the outputs of a circuit. It
takes no code from the other crates of the workspace, so it shows what it costs that `erat` runs a
program from its bytes.

`just measure-native` times the two sides in one process (`tool/benches/times.rs`). It prints two
tables with a row for each instance. The first one is in microseconds, and has the equality of two
logarithms as it is released. The second one is in milliseconds, since a claim there grows as two to
a number: sum-check of a table with two columns and the tree of products, at 10 to 20 variables, and
four layers of a circuit, at widths 3 to 7. The recipe makes these claims, and the records but those
of the circuits: a circuit has other programs at each width, so Lean writes these instances
(`erat/cases/timed/`). It takes a quarter of an hour.

- *Opened* is what `erat` takes to read the items of the release and to open the instance, once for
  any number of proofs.
- *Proved* is from a claim and a witness to a proof, which neither side verifies. The command
  `erat prove` verifies its proof too.
- *Verified* is from a claim and a proof to the verdict.
- *In words* is the program by hand with another arithmetic. It has five words of the processor for
  an element of the field, and its products and sums are those of the crate `fiat-crypto`, which are
  for this one modulus. *By hand* has naturals of any size there, as `erat` has, so beside it the
  interpreter is seen alone, and *In words* shows what the arithmetic takes.

Both sides take their numbers from `num-bigint` and their hash from `sha2`, and in one process they
run one copy of that code. A verdict on two logarithms has ten powers in a group of 4,096 bits and
little beside them. Neither side hashes a full piece of the line twice.

How long the powers take rests on where their code stands in memory, by a quarter and more. So the
recipe builds each function at a multiple of 64 bytes, and the tables of two commits can be
compared. The build of `cargo build --release` is another one. Nor do the tables say how fast a
program can be: these are written plainly, and compute the values that the text does, each once and
some by a shorter formula. Two steps of a circuit they leave out.

One is at the gates. A gate has a kind and two places, and all of these are elements of the field.
Where they are zeros and ones the program by hand looks the gate up at its row of the table, and
where they are not it goes through all rows, as the text does for every gate. So a circuit has two
rows at a width: with gates of any elements both sides go through all rows, and with gates of zeros
and ones the table shows what such a lookup saves. The other is at the outputs, which are in the
claim: the prover of the text computes them from the layer below and does not use them.

`just measure-lean` times the verdict that an instance has in Lean, which `just path` compares with
that of `erat`. Its table has sum-check of a table and the tree of products, at 10, 12 and 14
variables, in seconds. The claims are made for it, so they are not those of the other table, and
`erat` makes the proofs. Lean interprets the code of this project, so a verdict takes more than a
thousand times as long as with `erat`. With one variable more it takes more than twice as long, and
the tree of products at 15 variables is beyond the 600 seconds for which `just path` waits. The
recipe takes some twelve minutes where the schemes are built.

No theorem is about a program by hand. Its tests (`tool/tests/by_hand.rs`) ask for the verdict of
Lean on each claim and proof that the cases have at its instances, and that it and `erat` take the
proofs of each other. In a proof of sum-check they write each element in turn as a number that is
not below the modulus, which `erat` and each program by hand are to refuse. Among the mistakes that
`just test-native` seeds are checks that such a program leaves out, since one that asks less would
be faster. The tests also run the program that measures, for one turn and with no table.

## Tests of the native side

`just cases` writes what the definitions of Lean do (`QuodSchemesTests.Support.WriteNativeCases`),
and the tests in `erat/` compare the crates with it. `erat/cases/` holds a file of text for each
kind of case, with bytes in hexadecimal, and the folder of each [release](releases.md) its examples:

| File | Holds | Compared |
|---|---|---|
| `tree.txt` | programs: ten small ones that together hold every form of the language, each list of a node with several items, and lengths of two digits (`QuodTests.Codec.Forms`); and those of the schemes, of each scheme the verifier and the prover whose digests its tests pin | the bytes written back, the words of the tree, and the digest of the program |
| `read.txt` | copies of the programs with a byte changed or left out, or cut | the tree that is read, by the front of the SHA-256 of its words and of its digest, or the refusal with its reason |
| `forms.txt` | each constructor and structure of the data and of a node, with the names of its parts | the tables of `erat-code` |
| `runs.txt` | runs of each function of the core at the edges of its domain, of each form of the language, of forms in one another, and of packages with their handles | the end of the run with its result, and each operation asked, with its static values and its arguments |
| `hashes.txt` | operations that a hash computes, at types and lengths of many shapes, types that hold a handle among them, under tags of up to 300 bytes, and the functions of the unit `transport` | the same, with the input of the hash and what it gives |
| `names.txt` | the names of the functions of a hash that are known, each with the greatest number of bytes that it gives | the names and the numbers in `HASHES` |
| `outputs.txt` | what each of these functions gives of an input of 65,537 bytes, and outputs of 257 and of 65,537 hashes of an input of three, each by the front of its SHA-256 | what the function of that name in `HASHES` gives |
| `answers.txt` | declarations of operations, with each form of a type as an argument and as the reply, and whether each shows that the function that is known answers the operation wherever it is asked | whether it shows that of the hash in `HASHES` |
| `fields.txt` | modulo six primes, the largest of 521 bits, and modulo nine other numbers, from 1 to one of 4,096 bits, the functions of the unit `arithmetic`, and the equality, the formats, the coins and the samples of what holds an element; and the prover and the verifier of sum-check of a table at two of the primes, at the smaller one with four sizes of a table, one of them a row alone, as in `schemes.txt`, but for the longest proofs, of which one byte in nine is changed | the same |
| `groups.txt` | over the residues modulo 23 with the order 11, over the group of an election system, of 4,096 bits, and at six edges of the numbers, among them an order above the modulus, an even modulus of more than one word and an order longer than the modulus: the functions of the unit `prime_group`, the equality of elements, and the formats of elements and scalars at values, at bytes of no value and at bytes too few or too many; and the prover and the verifier of the equality of two logarithms over the line at the first two of the groups, as in `schemes.txt`, but for the proof at the longer one, of which one byte in 210 is changed | the same |
| `digests.txt` | at digests of 1, 2, 32 and 33 bytes: the two functions of the units `tree` and `flat` between a digest and its bytes, each alone and after the other, the equality of digests, and their format at digests, at bytes with more after them, at bytes too few and at none; and that no coin gives a digest | the same |
| `schemes.txt` | the prover and the verifier of the opened entry: honest runs, each proof with bytes changed (each byte of the first proof and one in nine of the others), cut and made longer, and at another claim and another input of the run | the same |
| `units.txt` | the units of the library, each with its version, its part and the digest of its meaning | the rows of `erat_run::LIBRARY`: one for each unit that declares a function or a primitive type where a run uses it, and no other |
| `deployments.txt` | records of deployments, closed ones and others, among them one with each commitment of the library to the kind of the opened entry and one with commitments to two kinds, with the words of each, and whether the functions that it names answer all that its units declare | the bytes written back, the words, and whether the deployment is served |
| `declarations.txt` | what the units of these deployments declare, as a release holds it, for each pin that is the digest of something | that a deployment is served where Lean closes it and the functions that it names answer, and beside [those that are served and not closed](releases.md#what-a-theorem-asks-of-an-instance-and-what-erat-asks) alone |
| `interfaces.txt` | programs by what each may ask, at a deployment of the cases that has no kind of messages and at one that has a kind: each operation of the model and of an interaction, named in the interface of the program or filling one of its parameters; with each whether the check takes it, whether the model answers all that it may ask, whether it may ask nothing of an interaction, and whether the deployment carries it as its verifier | of those that the check takes, that an instance with the program is opened where the model answers and nothing is of an interaction, but for a query of a kind, and nowhere else; and that a verifier which accepts everything is run, of which all is so but that it is carried |
| `release/` | a release of instances that are tried and that the [releases](releases.md) do not have: one of sum-check of a table with three columns, three of a circuit by its outputs, one of these with no layer and one with layers of a single gate, one of sum-check of a table over three elements, where a proof of a false claim is accepted, one of a circuit over 256 elements, whose runs have 24 blocks and where a proof with a bit turned is accepted, and one of each of two schemes of the tests, one whose coins are drawn in blocks of one, three and one, and one whose proof ends with three openings of commitments of two units | what its digests lead to, whole |
| `timed/` | the instances of a circuit that [`just measure-native`](#programs-written-by-hand) times, with what is not in `release/` of what their digests lead to | at the least of the widths, that the two sides take the proofs of each other |
| `examples.txt` of `release/` and of each release | the [examples](proof-bytes.md#the-examples-of-a-release) at each instance that is tried, which are those of the releases and of `release/` | the tag, and each verdict; where there is none, the refusal of the claim |
| `instances.txt` | the examples whose proof is that of Lean's prover, true claims and false ones, each by its instance and its name, with the prover, a witness and whether the prover samples | what the command `erat` says of the proof, and the proof that it makes, which is another where the prover samples |
| `verdicts.txt` | other strings of bytes given as a claim and as a proof at the same instances, each pair with the verdict of the instance (`Quod.Datum.Instance.verdict`) or with none: claims with the proofs of others, strings that are no proof, and strings that are no claim | the verdict; where there is none, the refusal of the claim |

The words of a tree are the names of its constructors and fields and what they hold, in the text
that Lean derives from the definitions (`QuodTests.Codec.Words`). A reader that takes one tag
for another of the same shape writes every program back as it was; its words are others.
`forms.txt` and the words hold the records of a deployment and of an instance too.

A case of a run (`QuodSchemesTests.Support.RunCases`) holds all that the run is given: the bytes of
the program with its digest, the units of its deployment with what each declares, the kinds that
stand beside them, the naturals, the arguments and the answer to each operation. The programs are
code that the check accepts, but for some of `runs.txt` that show how a handle is found. No case
ends in a fault, where the two sides are not to agree. A run that the interpreter refuses at its
limits has no case either, since Lean's meaning has no limits. Tests of the crate ask for each
refusal; that a run of some code which the check refuses ends in a fault where its types do not
hold; that programs which make a longer value, by a function, by a form of the language, by a size
or at a primitive type, are refused at a limit of one less than they need, and at no higher one;
that a string which a hash is asked at is not copied for it, nor a line for a message behind it;
that a string says the same whatever is put behind it; that every case of `runs.txt`,
`hashes.txt` and `fields.txt` ends as in Lean or is refused at each of 23 limits, from none to a
mebibyte; and that the deepest run computes with the deepest code within three quarters of the stack
that is said to hold it.

What a hash gives is compared with Lean at each question of a run, from a world that keeps what it
was asked before. Other tests of `erat` ask a world a list of questions in which each comes after
each other one, and compare what it answers with what a new world does. They also count the bytes
that a hash goes through as a line goes on.

What a prover samples is told in a case, since no hash gives it. Other tests of `erat` draw samples
from a source that gives each string of a length once, and ask that each value comes as often as
each other one; ask that no limit refuses one value of a type and gives another; and prove the
equality of two logarithms with the random bytes of the operating system.

A case of the command (`QuodSchemesTests.Support.ReleaseCases`) stands in files, and the tests run
`erat` on them as a program of its own. They ask that a proof is made and verified with the verdict
that Lean has, that each way to end has its code, and that a file or a word of the command that is
wrong in one place is refused. Other tests run it on small verifiers that are written for them: they
ask that each byte of a file counts, that a file above its limit or with no end is not read, that an
instance is opened within the limit of its runs, that a file that is there is not written over, that
a part of a proof never stands at its path, and that what is not said is not done. Where the system
is to fail in one of them, as where it gives no random bytes or does not keep a file, a function
that `cc` builds is loaded in the place of the system's; these tests are on Linux alone. Tests of
the crate make other releases and deployments, part by part, and ask for each refusal.

Other tests of `erat-code` ask that bytes that Lean gave no answer for are answered with no panic,
that nesting is refused beyond the limit within the stack of a thread, that a length that the
bytes claim allocates nothing, and that a refusal is printed in a line.

`scripts/check_native_tests.py` seeds the mistakes of `scripts/native_mistakes.py` and
`scripts/native_tool_mistakes.py` in copies of the workspace, one in each, and asks that a test
fails on each copy. With `--every` it also exchanges each two neighbouring tags of every table and
each two neighbouring parts of one type. With parts of names, of sources or of mistakes, it tries
those alone. A copy holds the workspace, and the [releases](releases.md) stand beside it as they do
beside the workspace.

The first run in a tree looks for each mistake with the whole lists of tests for its source, one
after the other until a test fails. It keeps which test that was in the target directory of Cargo.
The next run tries that test first, alone, and the lists where it does not fail. So each run reports
a mistake that no test finds, and those after the first take less time.

The cases are right for the definitions that wrote them. `erat/cases/sources.txt` holds a digest of
the definitions of each module that they rest on, without its theorems and comments, and one of each
file of the package: the version of Lean, from which it derives the words, its options, and the
versions of the libraries from elsewhere. It also holds the digest that `QuodSchemesTests.Axioms`
pins beside the number of the language, which is of every declaration that the verdict of an
instance goes through. `just check` and `just test-native` refuse a change of one until `just cases`
has written the cases again (`scripts/check_native_cases.py`). They also refuse a file of cases that
is changed, left out or added by hand: the index has a digest of each file, and nothing writes it
but `just cases`, which puts Lean's files in the place of those that are there. An index that is
computed by hand to fit such a file passes, since neither builds Lean. Then the tests find a case
that says something else than the crates do, but not every case that is left out. `just cases` finds
both.

Lean says which modules these are, and no list is kept by hand. The command that writes the cases
goes through the terms that it is made of, and writes the module of each definition that it finds
there (`QuodSchemesTests.Support.Sources`). Where Lean compiles a function as another one, it goes
through that one as well, and it refuses a function of this package with no term that says what it
computes. So no definition that a case is computed with is left out when the cases are written. The
test `QuodSchemesTests.Support.Sources.Compiled` asks that the list has the module of each function
that the compiled code of the command calls. A macro and a coercion leave no name in a term, so the
modules that Lean recorded as used where it made these terms are taken too. The record is of more
than these, so some modules are there in vain.

The index is of texts and not of terms. Lean may make another term of a text that is as it was,
since it reads the text with things of other modules that the term need not name. For example:

- an instance, a notation or a name that an imported module has more or fewer, or another priority
  of an instance;
- an import more or fewer;
- a type or a pattern that Lean unfolds, a notation that a coercion is written with, or code that
  makes a term, where one of them has changed.

`just check` tells such a change only where it changes a definition in a module of the list, and the
new term may name a definition of a module that is not there. `just cases` writes what Lean makes
then, and it changes no file where the cases are right, so run it on a change before it lands. Of
the declarations that a verdict goes through, the build of `QuodSchemesTests.Axioms` tells a term
that is another, since the digest that it pins is of their terms.

The last line of the index is the digest of the others. So two branches that each wrote the cases do
not merge without a conflict there, since no tree had the definitions of both when the cases were
written. `just cases` on the merged tree resolves it, and writes over what a conflict leaves in the
files of cases.

The same check compares the digests of the programs in `tree.txt` with those that the tests of each
scheme pin, and refuses a scheme whose verifier or prover is not there or has another digest. A test
of `erat` makes a release of each program in `tree.txt` with a digest for each item, and asks that
the digest that Lean gives leads to the program in it.
