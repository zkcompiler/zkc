# Releases

A release has the programs and the instances of what the schemes of a text publish, as data for
whoever runs them outside Lean. The command `erat` [reads it](#the-command-erat), shows its
instances, and makes and verifies proofs at them. It is a folder of `releases/`, by the name of the
folder that the text has in `QuodSchemes`, with three files:

- `theorems.txt` has a line for each published theorem, `sound NAME INSTANCE` or
  `complete NAME INSTANCE PROVER`, with the digests that its statement names, in the order of the
  names. A name has the visible characters of ASCII and begins with that of the theorem's module,
  which ends at `Published` or at `Released`;
- `items.txt` has every sequence of bytes that those digests lead to, each once, one on a line, in
  lower-case hexadecimal: the record of each instance, what each unit of its deployment declares,
  and the nodes, definitions and packages of its verifier and of the prover. They stand in the order
  in which the theorems lead to them: a record, what its units declare in the order of its pins, and
  its verifier, and of each part its definition or package, its node, and then what fills it;
- `examples.txt` has proofs at the instances that the theorems name, each with its verdict, with
  what the hash of the line is asked at and with the coins that are read, for whoever
  [writes a verifier of their own](proof-bytes.md#the-examples-of-a-release).

## What a release says

None of the files is trusted. Whoever holds a digest from a theorem takes the item that hashes to
it, finds in the record of the instance the deployment, the naturals and the digests of what the
units declare and of the verifier, and goes on from there. What a unit means is in no item. The
record has a digest of it, and who computes the functions of the unit compares it with that of the
meaning that they are written for. No digest covers the examples: they are a test, and no part of
what a theorem says.

**What a release does not say.** The theorems that it lists are published. That no other theorem
speaks of the instance is not said. A theorem that names neither form, over bodies that are all
seen, is neither listed nor refused: one about an instance in hand (`Instance.Sound`), which a
scheme proves before it publishes, and one that writes out what a form says. Nor is what a module
keeps to itself, such as a private theorem, which no other module can name.

**What the digests do not hold.** The number of the language stands for the declarations of `Quod`
and `Demonstrandum` that give code its meaning, a published statement its content and an instance
its verdict, and the pin of a unit for those of the unit. None of them sees the version of Lean, the
two requirements, or what runs the code outside Lean. And a theorem is one at the library's
catalogue. Another catalogue with the same records and other meanings, such as one whose transport
makes other verifiers, has the same instances with the same digests, and a theorem there says
something else. So whoever relies on a theorem reads it and builds it at a revision of this
repository; a release says which programs it is about.

## When a release is given out

The folders of `releases/` are of the tree that they stand in. They
are written again where a program, a unit or the language changes, so a revision of this repository
has the releases that fit its theorems and its command `erat`. A release that is given out apart
from its revision may be read beside another one. The first that is fixes what its numbers stand
for: the version of each unit that it names, and the number of the language. None is given out.

## At another size

A statement in a release names the digest of an instance, and so it is about
one size. What is published of the text of sum-check [holds at every
size](language.md#the-rules-of-a-text) at which the record makes an instance and the numbers of the
goal cover its protocol, and the release has each of its four schemes at one size: a table of eight
rows, eight values, one layer of two gates at a point, and two layers of two gates. The statement at
the digest of another size follows as these do in
[`QuodSchemes.SumCheck.Released`](../schemes/QuodSchemes/SumCheck/Released.lean), with the static
naturals of that size and with the two digests that
[`just instance`](language.md#from-a-text-to-a-verdict-and-its-theorems) says there. The kernel
computes the digests again. The folder that `just instance` writes is a release for `erat prove` and
`erat verify`, but for the line of the theorem.

## The command `erat`

The command `erat` proves and verifies with files. In `erat/`,
`cargo build --release --locked --package erat` makes it, as `target/release/erat`:

```
erat verify --release DIR --instance 0x… --claim FILE --proof FILE [--limit BYTES]
erat prove  --release DIR --instance 0x… --prover 0x… --claim FILE --witness FILE \
            --proof FILE [--limit BYTES]
erat show   --release DIR --instance 0x…
erat check  --release DIR
erat help
```

| Code of the exit | Means |
|---|---|
| 0 | the proof is accepted; of the other commands: it is done |
| 1 | the proof is rejected; of `prove`: this claim and this witness give no proof that is accepted |
| 2 | nothing is decided, and the reason is given: a digest that the release does not have, bytes that are not canonical, a language, a format, a unit, a pin or a hash that is not known here, a hash that does not answer all that its unit declares, a claim that is no value of its type, a file or a value above its limit or above what this machine holds, or other words than the commands take |
| 3 | a file is not read or not written, what is done is not said, the system gives no random bytes, or a program stops or faults |

Any other code is no answer: the command itself came to an end without one, as where the system has
no memory for it. A verdict and what is done are said on the output, and a refusal and a failure
among the errors. The path of a file and a key of a record are said in quotes, with what is not seen
in them written out, so neither says anything in the place of the command.

Of a release the command reads `items.txt` and `theorems.txt` (`erat/tool/src/release.rs`), each of
64 MiB and 65,536 lines at the most. A name in it has ASCII characters that are seen and no
other, so that no name looks like something else. An item is taken by its SHA-256 alone, from the
digest that is asked for on, so what a digest leads to is what was hashed for it. The digest to ask
for is the one that stands in the statement of the theorem. The folder of an instance that is not
released is written by [`just instance`](language.md#from-a-text-to-a-verdict-and-its-theorems),
with no theorem in its list.

`check` is given no digest and begins at those that `theorems.txt` names. It asks that each theorem
leads to an instance that is served, that each of completeness leads to a prover of it, and that no
item is left. It runs no program, but it reads the types that the programs take at the naturals of
the instance, so how long it takes rests on the release. It says what [no command
asks](#what-a-theorem-asks-of-an-instance-and-what-erat-asks) of an instance, and that the theorems
are not looked up in Lean. It tells each instance that no theorem of soundness is named for, as
`show` does.

An **instance** (`erat/tool/src/instance.rs`) is served where the release has all that its digest
leads to, its language, its format of values, its hashes and the rows of its units are known here,
its proofs are carried by a line, and its programs may ask nothing but a hash and a sample. All that
`erat` asks stands [in a table](#what-a-theorem-asks-of-an-instance-and-what-erat-asks) beside what
a theorem asks.

The digest of an instance fixes its record. What a record names by a number is known here and is not
in it. The number of the language stands for the meaning of code, for the rule by which an operation
becomes the input of a hash and for the function of each name of a hash, and the number of the
formats for the format of values. An instance with another number is refused.

`show` says what the record of an instance has, the type of a claim, and the theorems that the
release names for the instance. Of a kind of messages it tells the key alone and says so. Of a type
it tells the first 64 types inside it, and of a type of sequences the first eight items. The purpose
of the line, the number of the coins and the arguments of the units are what the record says. The
verifier hashes the purpose that its code holds, and the programs are run with what the units
declare. The command compares neither with the record, which the text says beside the purpose and
beside the coins.

A claim and a witness are the format of a value of their types, at the naturals of the instance. A
proof is its bytes alone. A program of the instance runs with the tag of a run
(`Quod.Datum.runTag`), which stands in what is hashed for each coin. So the tag binds a proof to the
instance where the verdict rests on a coin. Where it rests on none, as with sum-check of a table of
one row, the verifier of another instance may accept the same proof.

Within its limit, `verify` gives the verdict that the instance has in Lean
(`Quod.Datum.Instance.verdict`). That is compared on cases and not proved. Lean has none where it
does not close the deployment, where this does not carry the verifier, and where its check does not
take the verifier. There the command may give one.

`prove` asks for the digest of the prover, since a prover is given the witness. It draws samples
from the operating system, and gives out a proof only where the verifier has accepted it. The proof
is written to a new file beside its path, `erat-N.part`, which is given its name at the path only
when it is whole. So nothing but a whole proof ever stands there, wherever the command is stopped;
the part beside it may be left then. Where `prove` fails it leaves no proof at the path, also where
it only fails to say that there is one. Where something is at the path, or its folder takes no new
file or no second name of one, `prove` fails before the prover runs, and leaves what is there as it
is. Only a regular file, or a link to one, is read, since another may have no end.

The limit of a run is 1 MiB where `--limit` gives none, and a file of a claim, a witness or a proof
has no more bytes. The instance is opened within it: it is asked of its naturals, of the arguments
of the units that it is deployed with, and of each size in the types of what its verifier and a
prover take and give, but for the type of an item of a sequence. A size in such a type, or in the
body of a program, is computed where a run needs it, and the limit is asked of it there. It is not
asked of the number of the coins, with which nothing here computes. `show` and `check` open an
instance within 1 MiB.

`verify` and `prove` run no code but what a digest of their words leads to, and do not know whether
one was published. So how long it takes to open an instance and to run it, and how much memory,
rests on the digest that is given, as what an accepted proof says does. The limit is of each natural
that an instance has, and not of how many it has: to open a record of 15 MiB that has a natural for
each byte takes 1.5 GiB of memory. A record has no more than 16 MiB.

## What a theorem asks of an instance, and what `erat` asks

Whoever makes the record of an instance makes the release too. So nothing that `erat` asks of the
two shows that an accepted proof says something: a verifier may accept everything. A theorem at the
digest shows it, and it asks more of the instance than `erat` does. `erat` refuses what it would run
otherwise than Lean means it, what it cannot run, and what the release answers with no second copy
of a definition of Lean. What is left is the theorem's: an instance of which it is not so is served,
and no theorem is about it.

| A theorem asks (`Quod.Datum.Instance.RunsAt`) | `erat` asks | Served, and no theorem is about it |
|---|---|---|
| that the numbers of the language and of the format of values are those that are known, and that a line carries the proof | the same | nothing |
| that the uses of units are in the order of their keys, each with a pin, and that no unit declares a kind of messages | the same | nothing |
| that the hash of a use is known and answers every operation of its unit (`Demonstrandum.HashRule.answerAll`) | the same | nothing |
| that the library has the unit of a use, for the part in which it stands, at these arguments, and with the meaning that its pin names | the same of a unit that declares a function or a primitive type, which has a row here; nothing of another | a unit that the library has not, one that is for another part, the commitment in the clear with an argument, and one whose pin names another meaning |
| that a pin names what the unit declares at its key, its arguments and the number of the coins | that the release has what the pin names, since the programs are run with that | pins for another number of coins, and a unit that declares what another one does |
| that what the units declare is a vocabulary together with the kinds of the commitments (`Quod.Datum.UnitData.together`), and that the catalogue gives it a model | that none declares a name of the core and no two declare one name, and that each declares in the same words what another is written over | a kind that is read by a function which no unit declares, that gives this function other static arguments than it takes, or one more, that has other types than it takes and gives there, that has a type which nothing declares or one that is not well formed over its own numbers and types, whose answer has no value, or that holds a handle |
| that the deployment carries the verifier (`Demonstrandum.Catalogue.carries`): that it is what the line makes of some programs, with the purpose, the format and the checks of the commitments that the record names | nothing; `show` says beside the purpose that it is not compared with what the verifier hashes | each other verifier, one that accepts everything among them |
| that the programs are code which Lean's check takes (`Quod.Datum.Resolved.checked`) | how many naturals they take, and that the units declare alike each type, function and operation that they say they use, and a commitment holds each kind that they say in the same words | a program with a value of a wrong type |
| that a program may ask nothing but what the model answers, and nothing of an interaction (`Quod.Datum.Resolved.alone`) | the same of code that the check takes, when an instance or a prover is opened | nothing |
| that the verifier takes a tag, a claim and a proof and gives the empty tuple, and that a prover takes a tag, a claim and a witness and gives a proof | the same | nothing |
| that each run of the verifier ends with an acceptance or a rejection (`Demonstrandum.Model.total`) | nothing; a run that ends otherwise gives no verdict | a verifier that stops at some proof |
| what a claim says, and how often a false one is accepted at the most | nothing | each instance that no theorem of soundness names |

Seventeen of the deployments of [the cases](native-side.md#tests-of-the-native-side) are served and
not closed by Lean. `erat/tool/tests/closing.rs` names them, each with what it shows, and asks that
no other is. `erat` also refuses what a theorem may be about:

| Refused | When |
|---|---|
| a release that has not all the items, or that is above its size | the instance is opened |
| a unit that declares a function or a primitive type and has no row here, and one that takes a hash and declares no operation; none of the library's is such a unit | the instance is opened |
| a primitive type that has no natural below its size, one whose bytes do not hold each that is, or more bytes than a `usize` counts | the instance is opened |
| a program that may ask a query of a kind which no package in it answers | the instance or the prover is opened |
| a verifier that draws a sample | it draws one |
| what is above the limit of a run, and what stands in each other deeper than 128 levels | the instance is opened, or it is read or run |

**What to ask of Lean.** Whether a theorem is about an instance, and what it says of an accepted
proof, is read in its statement, with the digest that `verify` is given. The name of a theorem of a
release begins with the module to import, which ends at `Published` or at `Released`:

```lean
import QuodSchemes.EqualLogarithm.Published

#check (QuodSchemes.EqualLogarithm.Published.sound :
  Demonstrandum.Sound QuodLibrary.catalogue 0x… _ _ _ _ _)
#print axioms QuodSchemes.EqualLogarithm.Published.sound
```

The first is an error where the theorem is at another digest, and the second is to name `propext`,
`Classical.choice` and `Quot.sound` alone. Of an instance that no theorem names, Lean says whether
one may: `Quod.Datum.InstanceRecord.read` gives the record from the item of the instance, after its
first two bytes, and `record.deployment.closed QuodLibrary.catalogue.records` is true where the
library closes the deployment. `Quod.Datum.Instance.wellFormed QuodLibrary.catalogue` asks this, the
hashes and the purpose of an instance with its verifier in hand. Neither says what an accepted proof
is worth. `just path` has Lean close a deployment before it runs `erat`.

**What to ask of the claim.** A verdict is of the claim that is given, and a theorem of soundness
bounds how often a false one is accepted. Neither says that it is the claim which somebody means. At
the equality of two logarithms all four elements stand in the claim, and of any two elements `g` and
`h` the claim `(g, h, g, h)` is true, with the witness 1. So whoever asks for a verdict makes the
claim from what they know, or compares each part of it with that.

## How the releases are written and checked

Lean writes the three files. `just releases` writes the first two from the published theorems. `just
cases` writes the examples, which are among the [cases of the native
side](native-side.md#tests-of-the-native-side) and rest on no published theorem, and makes the
folder of a release that has none. So for a new release run `just cases`, and then `just releases`.
No command takes a folder away.

`QuodSchemesTests.Support.Releases` names the releases, each by the records of the schemes of one
text that are released, with the static naturals of every instance. The rest is computed
(`QuodSchemesTests.Support.ReleaseFiles`): `Quod.Datum.Scheme.made` (`QuodSchemes.Record`) gives the
instance of a record at naturals and its prover, at the library's catalogue and with the library's
list of what makes provers, and closes the deployment at the widest block of coins that the verifier
draws. The theorems are those of the schemes (`#published_theorems`): every theorem whose statement
is `Sound` or `Complete`, whatever its name is. The command that lists them refuses one at another
catalogue than the library's, with a digest that is no numeral, over an axiom beside the three, or
with a name that a line of the release cannot carry. It refuses as well what has one of the two
forms in its type and is no theorem of it, as a statement with a premise, or one that names a form
through a definition or a structure. And it refuses a statement over a definition whose body it does
not see, whatever else it says, since that body may name a form: what a scheme's theorem names
stands in an exposed section.

What ties a release to the theorems, in this order:

1. the kernel checks each theorem, which names its instance by digest;
2. `QuodSchemesTests.Axioms` reports the theorems with their digests, so a build with another list
   fails;
3. `just check-digests` compares the releases with that report, and computes each digest again from
   the items;
4. `just test-native` checks each release with the command: it is whole, and has a theorem of
   soundness of each instance. With its items, proofs of its examples are made and verified as in
   Lean, one that is accepted for each prover that a theorem names, and each example is given its
   verdict, as is each other pair of a claim and a proof that the [native
   cases](native-side.md#tests-of-the-native-side) have at its instances.

`just releases` fails where the instance of a released scheme is named by no published theorem,
where a theorem names another prover than the generated one, and where a published theorem of the
schemes that the module of the releases imports is in no release. The check says that of every
theorem in the audit's report. It refuses a release with no theorem, and a theorem in the folder of
another scheme.

A released scheme is over a line, and the purpose of the line is that of one scheme. The module of
the releases does not build where a scheme is over none, where two are at one purpose, where one has
no list of naturals or a list twice, where a release has no scheme, and where two releases have one
name. A line starts from its purpose, and the tag follows. In a run the tag is a digest of the
digest of the instance, and tells the lines of two schemes at one purpose apart. In the games the
player chooses it, so the theorems speak of lines at every tag, and there the purpose alone keeps
the lines of two schemes apart. What is chosen of a deployment stands in the text, so a protocol at
another slot or at another modulus is another text: it has a purpose of its own and is a release of
its own. Its theorems stand in a namespace of their own too, since the check takes the folder of a
theorem from the name after `QuodSchemes`.

The [index of the native cases](native-side.md#tests-of-the-native-side) ties `examples.txt` to
Lean. `just check` refuses an example that is changed or left out, and one that was written by a
definition with another text. After a change of such a definition run `just cases`. `just check`
builds no Lean, so it need not find an example that is changed or left out by hand in the release
and in the index alike. It finds one where [the rules for the bytes of a proof](proof-bytes.md),
which it runs on every example, give something else.
