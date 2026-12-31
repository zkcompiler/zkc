# The bytes of a proof

Where a scheme is [deployed over a line](language.md#schemes), a proof is a string of bytes, and the
verifier reads each random value that it needs from a hash of what came before it. This page gives
the rules for these bytes: how a proof is cut into messages, what the hash is asked at, and how a
random value is read from its reply. It is for someone who writes a verifier of their own, in any
language, for an instance of a [release](development.md#releases).

The rules are given in words, and those of the line in Python too, which takes nothing but
`hashlib`. `just check` runs this Python on [examples](#the-examples-of-a-release), which Lean
writes into each release. Nothing compares the words with the Python: were they to say another order
of the bytes of a coin or of the counter, or other bytes at the front of a record or before a tag,
each check would pass. The rules are those of definitions in Lean, which each section names.
Examples prove nothing: where this page and Lean differ, the theorems are about what Lean says.

## Words

| Word | What it is |
|---|---|
| unit | a part of the library that a text uses by its name and version, such as `arithmetic`, which is a field, or `transport`, which reads coins from a hash |
| static natural | a number that an instance fixes and that stands in no proof, such as how many rounds there are |
| instance | what a theorem is about: the verifier of a scheme at its static naturals, with the units that it uses |
| claim | what a proof is to show. In the text it is what everyone is given at the ports of the protocol: the port itself, or a tuple of several. The verifier is given it beside the proof |
| coin | a random value that the verifier draws |
| line | the bytes that say which instance and claim the proof is for, and then each message so far. A coin comes from the hash of these, with [more in front of them](#the-question-and-the-reply) |
| commitment | a message that a unit such as `tree` makes, and that stands for values which the prover keeps. Where a text gives this name to a plain message, that is a message like any other |
| opening | one of these values, the answer, with evidence that it is the one committed to |

## What this page does not give

- **What a verifier hears, draws and decides.** That is its program. An instance has the digest of
  it, a release has its code in the bytes that `erat` reads, and the text of the scheme says it to a
  reader, in [a language of its own](language.md).
- **What a unit means**, such as the arithmetic of a field, or the check of an opening and what it
  asks its hashes. That is said in Lean, and an instance has the digest of it.
- **Which claim is meant.** A verdict is of the claim that the verifier is given, and
  [whoever asks compares it](development.md#what-a-theorem-asks-of-an-instance-and-what-erat-asks)
  with the one that they mean.

So a verifier that is written by this page is meant to hash and to draw as the one in Lean does.
Whether it checks what the scheme checks is for its author to see to.
[The last section](#a-whole-verifier) has a whole verifier for one scheme. No theorem is about a
verifier that is written by hand.

## Naturals, frames and lists

A **natural** is written in base 128, the lowest digit first, with 128 added to each digit but the
last:

| Natural | Bytes |
|---|---|
| 0 | `00` |
| 127 | `7f` |
| 128 | `80 01` |
| 300 | `ac 02` |
| 100000 | `a0 8d 06` |

A **frame** of some bytes is their number, as a natural, and then the bytes. A **list** is the
number of its items, as a natural, and then the items. A **name** is the frame of its characters,
which are ASCII.

```python
from hashlib import sha256


def natural(value):
    digits = [value % 128]
    while value := value // 128:
        digits.append(value % 128)
    return bytes([digit + 128 for digit in digits[:-1]] + digits[-1:])


def frame(data):
    return natural(len(data)) + data


def listed(items):
    return natural(len(items)) + b"".join(items)
```

Each natural has one form. A last digit of 0 after another digit, as in `80 00`, is refused, and so
are bytes that end within a natural or a frame. No number is too large for a natural. So a length
may be more than a word of the machine holds, and it is refused as well, since the bytes end first.

```python
class Reader:
    """Takes values from the front of bytes. A ValueError is a refusal."""

    def __init__(self, data):
        self.rest = data

    def take(self, count):
        if count > len(self.rest):
            raise ValueError("the bytes end")
        taken, self.rest = self.rest[:count], self.rest[count:]
        return taken

    def natural(self):
        value, unit = 0, 1
        while (digit := self.take(1)[0]) >= 128:
            value, unit = value + (digit - 128) * unit, unit * 128
        if digit == 0 and unit > 1:
            raise ValueError("a natural in a longer form")
        return value + digit * unit

    def frame(self):
        return self.take(self.natural())

    def listed(self, item):
        return [item() for _ in range(self.natural())]
```

In Lean: [`Quod.Bytes.Natural`](../quod/Quod/Bytes/Natural.lean) and
[`Quod.Bytes.Frame`](../quod/Quod/Bytes/Frame.lean).

## What an instance fixes

A theorem names an instance by its digest, 32 bytes. On a row of `theorems.txt` in a release it is
the first digest, and a second one is that of a prover. A row of `items.txt` is the bytes behind a
digest, in hexadecimal, and the one whose SHA-256 is the digest of the instance is the **record** of
the instance. It has the digests of the program and of what each unit declares and means. So a
verifier that is written by hand is for one digest of an instance, and has to compare no other. And
the record has all that the line takes from the scheme:

| Name | What it is | At the published sum-check of a table |
|---|---|---|
| `purpose` | bytes that the text gives the line, to keep it apart from other lines | `06` |
| `use` | how the text uses the unit of the line: the key, which is what the text calls this use; the name and the version of the unit; its arguments, which are naturals, in the order in which the text gives them; and the function that computes its hash | the key `line`, the unit `transport` of version 1, the argument 64, and `sha2-256.mgf1` |
| `coins` | the most coins that are drawn with no message between them | 1 |
| `naturals` | the static naturals of the protocol of the scheme, in the order in which the protocol declares them | 2 and 3 |

The unit of the line has one argument, the **slot**: the number of bytes that a coin is read from.

The record has these in the following order:

| Bytes | What they are |
|---|---|
| `00`, `04` | the version of this form, and that an instance follows |
| `00`, `00` | the number of the language, and that of the formats of values, which is `format` in the text |
| `02` | that a line carries the proof |
| a frame | the purpose |
| a use | that of the line. A use is the key and the name of the unit, each as a name; its version, a natural; the list of its arguments; and the list of its functions, each `00`, which says that it is known by a name, and the name |
| a list | the commitments, each a use in another form, which has the types of the messages that it is for too |
| a list | the uses of the units that neither are the line nor commit |
| a natural | `coins` |
| a list | for each use, in the order of the rows above, 64 bytes: the digests of what its unit declares and of what the unit means |
| a list | the naturals |
| 32 bytes | the digest of the program of the verifier |

The code reads no record with a commitment, and this page does not say how one is written:
`CommitmentUse.write` and `KindDecl.write` do, in the modules below. The examples of such an
instance have its purpose, use, coins and naturals too, and `erat show` reads them in the record.
Another number of the language or of the formats stands for other rules than these. As long as no
release is [given out](development.md#releases) the rules may change while the numbers stay, so this
page is of the tree that it stands in.

```python
def read_use(reader):
    key, unit, version = reader.frame(), reader.frame(), reader.natural()
    arguments = reader.listed(reader.natural)
    return key, unit, version, arguments, reader.listed(lambda: (reader.natural(), reader.frame()))


def read_record(instance, item):
    """The purpose, the use of the line, the coins and the naturals in the record of an instance."""
    if sha256(item).digest() != instance:
        raise ValueError("not the record of this instance")
    reader = Reader(item)
    if reader.take(5) != bytes([0, 4, 0, 0, 2]):
        raise ValueError("not an instance over a line in the forms of this page")
    purpose, use = reader.frame(), read_use(reader)
    if reader.natural():
        raise ValueError("an instance with commitments")
    reader.listed(lambda: read_use(reader))
    coins = reader.natural()
    reader.listed(lambda: reader.take(64))
    return purpose, use, coins, reader.listed(reader.natural)
```

In Lean: [`Quod.Codec.Instance`](../quod/Quod/Codec/Instance.lean),
[`Quod.Codec.Deployment`](../quod/Quod/Codec/Deployment.lean) and
[`Quod.Codec.Vocabulary`](../quod/Quod/Codec/Vocabulary.lean).

## Values

A claim and each message are the bytes of a value, by its type:

| Type in a text | Bytes |
|---|---|
| `bool` | `00` for false, `01` for true |
| `nat`, `index<n>` | the natural. That of an `index<n>` is below `n` |
| `bytes` | the frame |
| `(A, B)`, `[A; n]`, `[A for i in 0..n]` | the parts in order, with nothing between them and no number before them |
| a type of a unit | what the unit says, at the numbers that the text gives it. An element of the `field` of `arithmetic` is its residue, a natural below the `modulus`, in as many bytes as `bytes` says. An element of the `group` of `prime_group` is its residue, a natural below the `modulus` whose power by the `order` is 1 modulo the `modulus`, in as many bytes as `bytes` says, and one of its `field` is a natural below the `order`, in as many as `scalar_bytes` says. Each of these has its lowest byte first. A digest of `tree` is its bytes, as many as `digest` says |

Each value has one string of bytes. A natural in a longer form is no value, nor is an `index<n>` of
`n` or more. A residue that is not below the modulus is none, nor is one that is not of the group,
nor one that leaves out bytes of zero at its end. A verifier that takes one of these accepts proofs
that the one in Lean rejects.

In Lean: `writeValue` and `readValue` of
[`Demonstrandum.Semantics.Spec.Format`](../demonstrandum/Demonstrandum/Semantics/Spec/Format.lean),
and for the types of units the modules `Format` of the library, such as
[`QuodLibrary.Arithmetic.Format`](../library/QuodLibrary/Arithmetic/Format.lean) and
[`QuodLibrary.Digest.Format`](../library/QuodLibrary/Digest/Format.lean).

## A proof

Each time that a `send` of the text is run, it says one message, whatever parts its value has. So a
`send` in a loop says one in each round, and two that follow each other say two. A proof is the
frames of the messages, in the order in which the prover says them, and the bytes in such a frame
are a **chunk**. A proof of no bytes has no message. Nothing in a proof tells the type of a message:
the program of the verifier does.

```python
def chunks(proof):
    reader, found = Reader(proof), []
    while reader.rest:
        found.append(reader.frame())
    return found
```

A commitment is one message. So is each **opening** of it: one frame, with the answer and then the
evidence. The unit says what the evidence is. That of `tree` is the digests beside the way from the
entry up to the root, the lowest first, with no number before them. That of `flat` is all that is
committed to, as one value. An opening does not say which entry it is of: the verifier knows what it
asks for. The openings come after all other messages, wherever the checks stand in the text, and in
the order in which the checks ask for them. An entry that is asked for twice is opened twice. An
opening that is heard joins [the line](#the-line) as any other message does. But every coin is drawn
before the first one, so nothing is asked at a line with an opening.

This is the proof of the example `places-falling` of
[a scheme of the tests](../schemes/QuodSchemesTests/Support/LateOpenings/late_openings.quod), in
which one check stands before two more messages. The prover commits to four naturals of two bytes
each with `tree`, and the first check asks for the entry at a place that is drawn then. After it the
prover says the natural 128, and commits with `flat` to what each of the four has over it, which are
naturals of one byte. The second check asks the second vector and then the first one, both at a
place that is drawn after the second commitment. A row has the number of the bytes of a chunk, the
first of them, which in an opening are the answer, and `…` where some are left:

```text
10 5f 4d …           the first commitment, 16 bytes
02 80 01             the natural 128
20 b8 3b …           the second commitment, 32 bytes
22 f3 01 …           the first vector at the first place: two bytes of an answer, 32 of evidence
05 71 70 71 72 73    the second vector at the second place: its answer, and the whole vector
22 f1 01 …           the first vector at the second place
```

In Lean: `isChunked` of
[`QuodLibrary.Transport.Spec`](../library/QuodLibrary/Transport/Spec.lean), and for an opening
[`QuodLibrary.Commitment.Datum`](../library/QuodLibrary/Commitment/Datum.lean), `code` of
[`QuodLibrary.Flat.Datum`](../library/QuodLibrary/Flat/Datum.lean), `siblingsType` of
[`QuodLibrary.HashTree.Datum`](../library/QuodLibrary/HashTree/Datum.lean) and `senderCode` of
[`QuodLibrary.Transport.Opening.Datum`](../library/QuodLibrary/Transport/Opening/Datum.lean).

## The tag of a run

The tag is the SHA-256 of 34 bytes: `00 06`, which are the version of this form and that a run of an
instance follows, and then the digest of the instance. It stands in every question, so a proof for
one instance has other coins at another.

```python
def run_tag(instance):
    return sha256(bytes([0, 6]) + instance).digest()
```

This is the tag of a scheme with no setup, such as parameters that are made before any proof. A text
[has no form for one](language.md#what-has-no-form-in-a-text).

In Lean: `runTag` of [`Quod.Codec.Instance`](../quod/Quod/Codec/Instance.lean).

## The line

The line begins with two frames. The first is that of the purpose. The second holds three frames,
one after the other: of the tag, of the naturals and of the claim. In the one of the naturals stands
a frame for each natural, in order, with no number before them. So 2 and 255 give
`05 01 02 02 ff 01`, and where there is no natural it is `00`. Then comes the frame of each chunk
that the verifier has heard, which is the proof up to that place. Before the first message the line
is the two frames alone.

```python
def line(instance, purpose, naturals, claim, heard):
    numbers = b"".join(frame(natural(value)) for value in naturals)
    given = frame(run_tag(instance)) + frame(numbers) + frame(claim)
    return frame(purpose) + frame(given) + b"".join(frame(chunk) for chunk in heard)
```

In Lean: `lineStart` and `receiveBody` of
[`QuodLibrary.Transport.Datum`](../library/QuodLibrary/Transport/Datum.lean).

## The question and the reply

Coins that are drawn with no message between them are a **block**. At the first coin of a block the
hash is asked once. What it is asked at is the **question**, in which the line stands with every
message before the block. Where no coin is drawn between two messages, nothing is asked there.

The question has more than the line. An operation is what a program asks for by a name: the hash of
the line is one, the unit `tree` has two, for a leaf and for a node, and `flat` has one, for all
that is committed to. One rule makes the question of every operation of every unit, so that no
question is another's, nor the beginning of another's. What an operation is asked at stands there
in pieces, each argument in its own. The line is one argument, and so are the bytes of a leaf and
those that `flat` hashes. A node has two, the digests of its sides. They stand in another form than
in a message: each of their bytes is a natural there, so one from 128 up takes two (`nodeHash` in
[`QuodLibrary.HashTree.Datum`](../library/QuodLibrary/HashTree/Datum.lean)). The question of the
line has, one after the other:

1. the frame of the operation: the key of the use and the name of the unit, each as a name; the
   version; the list of the arguments; `00`, which says that the operation is a unit's; and the name
   `line.hash`. This name does not change with the key. Those of `tree` and `flat` begin with it, as
   `entries/tree.node` does. The function of the use is not in the frame;
2. the line in pieces. As long as 127 bytes of it or more are left, a piece is the byte `7f` and the
   next 127 bytes. The last piece has what is left then, fewer than 127 bytes and maybe none, after
   the byte of their number. So a line of 127 bytes is `7f`, these bytes and `00`;
3. `00 00`: how many static naturals and how many static types the operation is taken at, none here.
   The static naturals of the protocol are in the line;
4. the number of the bytes of the reply, as a natural. It is the slot times `coins` of the record,
   also for a block that has fewer.

```python
def pieces(data):
    full = len(data) // 127
    cut = [data[127 * at:127 * at + 127] for at in range(full + 1)]
    return b"".join(bytes([len(piece)]) + piece for piece in cut)


def question(use, coins, said):
    key, unit, version, arguments, _ = use
    operation = (frame(key) + frame(unit) + natural(version) +
                 listed([natural(argument) for argument in arguments]) +
                 natural(0) + frame(b"line.hash"))
    return (frame(operation) + pieces(said) + natural(0) + natural(0) +
            natural(arguments[0] * coins))
```

So where the line goes on, each `7f` with the 127 bytes after it stays where it is, and the bytes of
the operation before them too. A hash that goes through a question from the front, as SHA-256 does,
has not to go through them again.

This is the first question of the example `zero-at-0` of the opened entry, whose claim is a Boolean
and whose first message is a commitment of 32 bytes:

```text
1d                                     29 bytes of the operation
   04 6c 69 6e 65                      line
   09 74 72 61 6e 73 70 6f 72 74 01    transport, 1
   01 20                               one argument, a slot of 32 bytes
   00 09 6c 69 6e 65 2e 68 61 73 68    line.hash
48                                     the line, one piece of 72 bytes
   01 03                               the purpose
   24                                  36 bytes for the tag, the naturals and the claim
      20 …                             the tag, 32 bytes
      00                               the naturals, none
      01 01                            the claim, true
   20                                  the message, 32 bytes
      19 5f 62 cc ae 6d 48 90 e0 de 5b 3d 9d 2d ca 16
      ea d5 15 e6 9b c4 ee 8d b3 08 50 25 3d 9b ca 6c
00 00                                  no static naturals, no static types
60                                     96 bytes of the reply, for three coins
```

The function `sha2-256.mgf1` is MGF1 of RFC 8017 with SHA-256. It hashes the question with a counter
after it, of four bytes, the highest first, at 0, at 1 and so on. The **reply** is the first bytes
of all these hashes joined in order, as many as the question says. No other function is known by a
name.

```python
def reply(asked, count):
    blocks = range((count + 31) // 32)
    return b"".join(sha256(asked + at.to_bytes(4, "big")).digest() for at in blocks)[:count]
```

In Lean: `input` and `eq_of_prefix` of
[`Demonstrandum.Statement.Rule`](../demonstrandum/Demonstrandum/Statement/Rule.lean), and
`sha256Mgf1` of
[`Demonstrandum.Statement.Rule.Answer`](../demonstrandum/Demonstrandum/Statement/Rule/Answer.lean).

## The coins

The first coin of a block is read from the first bytes of the reply, as many as the slot says, the
second coin from as many bytes after them, and so on. What a block with fewer coins leaves is not
read. The bytes of a coin, all of them, are one natural, the lowest byte first. The coin is given by
the residue of this natural modulo the number of values of its type. For a `bool`, 1 is true and 0
is false. For an `index<n>`, which has `n` values, and for a `field`, the coin is the residue. The
`field` of `arithmetic` has as many values as the `modulus` says, and that of `prime_group` as many
as the `order` says. For another type of a unit, the unit says which value a residue stands for.
Over a line no coin is a pair or an array.

A slot of `s` bytes has 256^s values. There is a coin only where the number of values of the type
divides 256^s or is at most 16^s: then each residue is as likely as another, or nearly. Elsewhere
there is none, nor is there one past the end of the reply: the verifier in Lean rejects, and the
code here raises a ValueError. No released scheme draws one there.

```python
def coin(given, slot, place, size):
    found = given[slot * place:slot * (place + 1)]
    if len(found) < slot:
        raise ValueError("the reply has no slot for this coin")
    if 256 ** slot % size and size > 16 ** slot:
        raise ValueError("a slot is too short for a coin of so many values")
    return int.from_bytes(found, "little") % size
```

In Lean: `reducedCoin` of
[`Demonstrandum.Semantics.Spec.Format`](../demonstrandum/Demonstrandum/Semantics/Spec/Format.lean),
and `coinBody` of
[`QuodLibrary.Transport.Datum`](../library/QuodLibrary/Transport/Datum.lean).

## Where a proof is rejected

A verifier rejects a proof

- that is not frames from its first byte to its last;
- where a message is to be heard and no chunk is left, or the chunk is not the bytes of one value of
  its type with nothing after them;
- where a chunk is left at the end;
- where the evidence of an opening is not right for the commitment, the place and the answer. That
  of `flat` is right where its hash is the commitment and what it has at the place is the answer;
- where a check of the scheme fails.

A claim that is not the bytes of a value of its type has no verdict, whatever the proof is. Once the
claim is read, a verifier may look at these in any order and comes to the same verdict. But which
questions it has asked of a proof that it rejects rests on the order. The verifier in Lean looks

1. at the claim and at the frames of the whole proof. Where one of these is wrong, nothing is asked;
2. at the messages except the openings, from front to back, up to one that is missing or no value.
   It asks the hash at each block that comes before that message;
3. at the checks of the scheme, with the openings that they need, and at what is left of the proof.
   Every coin is drawn before, so where one of these fails, each block has its question.

In Lean: `lineVerifier` of
[`QuodLibrary.Transport.Datum`](../library/QuodLibrary/Transport/Datum.lean), or `verifierCode` of
[`QuodLibrary.Transport.Opening.Datum`](../library/QuodLibrary/Transport/Opening/Datum.lean) where
the deployment has a commitment, and
[`Instance.verdict`](../demonstrandum/Demonstrandum/Statement/Published/Verdict.lean).

## The examples of a release

`examples.txt` in the folder of a release has proofs at its instances, to try a verifier on. No
digest that a theorem names covers this file: it is a test, and no part of a statement.
[`just check`](development.md#releases) refuses it where its examples are others than those of the
cases of the native side, which Lean writes too, and where [a definition that writes
them](development.md#tests-of-the-native-side) has another text than when they were written. It
builds no Lean, so it need not find an example that is changed or left out by hand in the release,
in the cases and in their index alike. It finds one where the Python of this page gives something
else.

A row is a word and what it says. Bytes are in hexadecimal, a digest with `0x` before it, and
numbers are decimal, with commas between them. `-` stands for none. For each instance there are
first the rows of the instance:

| Word | What it says |
|---|---|
| `instance` | the digest of the instance |
| `purpose`, `use`, `coins`, `naturals` | what [the record](#what-an-instance-fixes) has. A use is its key, the name of the unit, the version, the argument and the function, with spaces between them |
| `tag` | the tag of a run |
| `block` | for each block, in order: how many messages come before it and, after a space, of each of its coins how many values the type has |

Then come the examples, each with these rows:

| Word | What it says |
|---|---|
| `example` | its name |
| `claim`, `proof` | the bytes that the verifier is given |
| `asked`, `reply`, `drawn` | for each block, in order: the question, the reply, and the residue of each coin |
| `verdict` | `accepted`, `rejected`, or `none` where the claim is no value |

The first examples are proofs that the prover in Lean gives, with fixed samples in the place of
those that a prover draws anew for each proof. The name says what the claim or the witness is. In
`true-claim` each gate of a circuit adds or multiplies. In `true-claim-of-mixed-gates` all but one
at the most have an element that is neither zero nor one, and do neither. The name of any other
example of a release, from `bit-turned` on, says what was done to the first proof or to its claim,
but for these:

- at sum-check `modulus-for-zero`, `claim-modulus-for-zero` and each whose name begins with `zeros-`
  are made in the same way from `true-claim-of-zeros`;
- at sum-check `zero-result` has the claim of `true-claim` with zeros for the sum, the product, the
  outputs or their value at the point, and the proof of `true-claim-of-zeros`;
- at sum-check `message-too-few` and `message-too-many` have the claim of `true-claim-of-twos`, that
  eight rows of a one and a two have the sum 16. Each message of its proof is a number alone, the
  half of the one before, whatever the coins are. One of the two leaves the last message out, and
  the other says the next half too, so a verifier that does not count the messages accepts both;
- at the equality of two logarithms four are made in another way, from `claim-outside-the-group` to
  `response-too-large`: every element is 1 and the response is 0, but for the one that the name
  speaks of. The equations hold there at any coin, so a verifier that does not look for what the
  name says accepts these four.

A proof that is rejected has the questions that the verifier in Lean comes to before it rejects. A
verifier that takes another order may ask more or fewer. The questions are those of the line alone:
the check of an opening asks a hash too, and what it asks there is not in the file.

**Compare the coins, and not the verdicts alone.** A wrong coin shows in `drawn`, and it need not
show in a verdict. Each instance has an accepted proof that is rejected at other coins:

- at the equality of two logarithms `true-claim`;
- at the opened entry `zero-at-0` to `zero-at-3`. The verifier asks for the entry at the sum of the
  first two coins modulo 4, which is to be zero, and the evidence is right at this place alone. That
  of `zero-everywhere` is right at each place. The third coin shows in no verdict here, unless it is
  taken for 0: then `false-claim` is accepted;
- at the four schemes of [the release of sum-check](../releases/sum-check/theorems.txt)
  `true-claim`, by each coin but the last one, and at the two that are about a circuit not by the
  last coin of a layer's sum-check either. At these coins the verifier computes a value itself,
  which is the one that the prover's messages give wherever these are right, so they show in no
  verdict.

At these instances every block has as many coins as `coins` says, the key of the use is `line`, and
no proof has more than one opening. A block comes after a message, but for the first one at the
outputs of a circuit. The messages of sum-check are elements of a field.

In `true-claim-of-zeros` all elements of the claim are zero, and so are those of the proof, at any
coins. This proof passes all but one check in `zero-result`, and so does what is made of it in the
examples whose names begin with `zeros-`, but for three. A verifier without that check accepts the
example. The examples are chosen so that each equation of the verifier fails alone in one of these,
but for the first one, which does in `false-claim`. No test asks this of each equation. It is tested
that a [program written by hand](development.md#programs-written-by-hand) which leaves out one kind
of equation, wherever it stands, gives another verdict at an example or at another case of the
native side. In `modulus-for-zero` the modulus stands for the last element of the proof, and in
`claim-modulus-for-zero` for the first one of the claim. It is no element at any other place either,
which no example shows.

The three are `zeros-changed-at-message-4` at both circuits and `zeros-changed-at-message-8` at the
one with two layers. They have another message in the place of the two values at the end of a layer.
These go into two equations, the one there and the next one, and both fail. The examples whose names
begin with `zeros-chosen-` have `1` and `k - 1` there, where `k` is the coin that is drawn before
them, as a prover that cheats would choose them. So the first of the two equations holds, and the
second alone fails.

The cases of the native side have [examples in the same form](../erat/cases/release/examples.txt) at
instances that no release has. The last four show what no release does, and two of them are of
schemes of the tests:

- sum-check of a table with one column and two rows, over the integers modulo 3, each in one byte,
  and with slots of one byte. A proof of a false claim is accepted where the coins fall right, and
  the one coin here has three values. Two false claims have the same proof, which is accepted at one
  of them and rejected at the other, as their names say. So these two show the last coin of a
  sum-check in a verdict;
- the outputs of a circuit with twelve layers of one gate, over the integers modulo 256, each in one
  byte, and with slots of one byte. A proof has 24 messages, and its 24 blocks are one coin each,
  which has all 256 values of its slot. Two proofs are made from the proof of zeros, each by turning
  the highest bit of one element. An even number takes that bit to zero, so the coins say whether
  such a proof is accepted: one of the two is and the other is not, as their names say;
- [`uneven_blocks`](../schemes/QuodSchemesTests/Support/UnevenBlocks/uneven_blocks.quod) has another
  key, a static natural of two digits, slots of 129 bytes, and blocks of one, three and one coins,
  the first of them before any message. One of the three has 2^525 values, whose number divides
  256^129 and is above 16^129. Before its last coin the line has twice 127 bytes, so there the last
  piece has none. Its two true claims show both values of each `bool` that is drawn;
- [`late_openings`](../schemes/QuodSchemesTests/Support/LateOpenings/late_openings.quod) has the
  proof that is [shown above](#a-proof), with three openings of two commitments, one of each unit
  that hashes what it commits to. The places are its two coins. The first is the higher one in
  `places-falling` and the lower one in `places-rising`. In `places-equal` they are the same, so one
  opening stands twice. These three are accepted, and a verifier that takes the openings in another
  order, or each entry once, rejects at least one of them. Three more have the openings of the first
  proof in other places and are rejected: `openings-by-commitment`, `openings-by-place` and
  `opening-beside-its-check`. In `first-check-fails` and `second-check-fails`, which are made from
  `entries-alike`, each opening is right, and one check alone fails.

Where a verifier gives another verdict, compare from the front: the tag, the first question, its
reply, its coins. One that gives each verdict here may still accept a wrong proof, since the
examples are few. The command [`erat verify`](development.md#the-native-side) gives a verdict at any
other claim and proof. No theorem is about this command either, so where the two differ, one of them
is wrong.

## A whole verifier

The [text of sum-check](../schemes/QuodSchemes/SumCheck/sum_check.quod) says the rest of the verifier
of its scheme `Table`. Its static naturals are `d` and `n`, and a claim is a table of `d` columns and
`2 ^ n` rows with a number, which is to be the sum of the products of the rows. All of them are
integers modulo 2^255 − 19, each in 32 bytes: the table row by row, and then the number. In each of
the `n` rounds the prover says a message of `d + 1` such integers, the coefficients of a polynomial,
the constant one first, and then one coin is drawn, which is one of them too. The values of the
polynomial at 0 and at 1 are to add up to the number. The next round has the value of the polynomial
at the coin for the number, and half as many rows: each is on the line through two that follow each
other, which stand at 0 and at 1, at the place of the coin. After the last round the product of the
one row that is left is to be the number.

```python
PRIME = 2 ** 255 - 19


def elements(data, count):
    if len(data) != 32 * count:
        raise ValueError("not so many elements")
    values = [int.from_bytes(data[32 * at:32 * at + 32], "little") for at in range(count)]
    if any(value >= PRIME for value in values):
        raise ValueError("a residue that is not below the modulus")
    return values


def accepts(instance, record, claim, proof):
    """Whether a proof is accepted. A ValueError where there is no verdict: the record is not that
    of the instance, or the claim is no value."""
    purpose, use, coins, naturals = read_record(instance, record)
    d, n = naturals
    *table, total = elements(claim, d * 2 ** n + 1)
    try:
        said = chunks(proof)
        polynomials = [elements(message, d + 1) for message in said]
    except ValueError:
        return False
    if len(said) != n:
        return False
    slot, = use[3]
    for heard, polynomial in enumerate(polynomials, start=1):
        if (polynomial[0] + sum(polynomial) - total) % PRIME != 0:
            return False
        asked = question(use, coins, line(instance, purpose, naturals, claim, said[:heard]))
        r = coin(reply(asked, slot * coins), slot, 0, PRIME)
        total = sum(value * r ** power for power, value in enumerate(polynomial)) % PRIME
        table = [(low + r * (high - low)) % PRIME for at in range(0, len(table), 2 * d)
                 for low, high in zip(table[at:at + d], table[at + d:at + 2 * d])]
    product = 1
    for value in table:
        product = product * value % PRIME
    return product == total
```

`just check` compares what this code says of each example at the released instance of this scheme
with the verdict there. The code is for this instance alone: at another digest nothing tells that the
checks are the same.
The published theorem is about the program that the instance names, and not about this code.
