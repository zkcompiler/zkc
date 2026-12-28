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
| claim | what a proof is to show. The verifier is given it beside the proof |
| coin | a random value that the verifier draws |
| line | the bytes that a coin comes from by the hash: which instance and claim the proof is for, and then each message so far |
| commitment | a message that a unit such as `tree` makes, and that stands for values which the prover keeps. What the text of equal ratio calls a commitment is a message like any other |
| opening | one of these values, the answer, with evidence that it is the one committed to |

## What this page does not give

- **What a verifier hears, draws and decides.** That is its program. An instance has the digest of
  it, a release has its code in the bytes that `erat` reads, and the text of the scheme says it to a
  reader.
- **What a unit means**, such as the arithmetic of a field or the check of an opening. That is said
  in Lean, and an instance has the digest of it.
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
the first digest. A row of `items.txt` is the bytes behind a digest, in hexadecimal, and the one
whose SHA-256 is the digest of the instance is the **record** of the instance. It has the digests of
the program and of what each unit declares and means. So a verifier that is written by hand is for
one digest of an instance, and has to compare no other. And the record has all that the line takes
from the scheme:

| Name | What it is | At the published equal ratio |
|---|---|---|
| `purpose` | bytes that the text gives the line, to keep it apart from other lines | `04` |
| `use` | how the text uses the unit of the line: the key, which is what the text calls this use; the name and the version of the unit; its arguments, which are naturals; and the function that computes its hash | `line`, `transport`, 1, 64 and `sha2-256.mgf1` |
| `coins` | the most coins that are drawn with no message between them | 1 |
| `naturals` | the static naturals of the protocol of the scheme, in order | none |

The unit of the line has one argument, the **slot**: the number of bytes that a coin is read from.

The record has these in the following order:

| Bytes | What they are |
|---|---|
| `00`, `04` | the version of this form, and that an instance follows |
| `00`, `00` | the number of the language, and that of the formats of values |
| `02` | that a line carries the proof |
| a frame | the purpose |
| a use | that of the line: the key and the name of the unit, each as a name; its version, a natural; the list of its arguments; and the list of its functions, each `00` and a name |
| a list | the commitments, each a use too, with the types of the messages that it is for |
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
| a type of a unit | what the unit says. An element of the `field` of `arithmetic` is its residue, a natural below the modulus, in as many bytes as the text gives `arithmetic`, the lowest byte first. An element of the `group` of `prime_group` is its residue, a natural below the modulus whose power by the order is 1 modulo it, and one of its `field` is a natural below the order, each in as many bytes as the text gives it, the lowest byte first. A digest of `tree` is its bytes, as many as the text gives `tree` |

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

What the prover sends at once is one message, whatever parts its value has. A proof is the frames of
the messages, in the order in which the prover says them, and the bytes in such a frame are a
**chunk**. A proof of no bytes has no message. Nothing in a proof tells the type of a message: the
program of the verifier does. A commitment is one message. So is each opening of it: one frame, with
the answer and then the evidence, whose form the unit says.

```python
def chunks(proof):
    reader, found = Reader(proof), []
    while reader.rest:
        found.append(reader.frame())
    return found
```

In Lean: `isChunked` of
[`QuodLibrary.Transport.Spec`](../library/QuodLibrary/Transport/Spec.lean), and for an opening
[`QuodLibrary.Commitment.Datum`](../library/QuodLibrary/Commitment/Datum.lean).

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
that the verifier has heard, which is the proof up to that place.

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
hash is asked once, at the line with every message before it. Where no coin is drawn between two
messages, nothing is asked there.

The hash is not asked at the line alone. The **question** is made by a rule for every operation of
every unit, so that no question is another's, nor the beginning of another's:

1. the frame of the operation: the key of the use and the name of the unit, each as a name; the
   version; the list of the arguments; `00`, which says that the operation is a unit's; and the name
   `line.hash`. The function of the use is not in it;
2. `00 00`: how many static naturals and how many static types the operation is taken at, none here;
3. the number of the bytes of the reply, as a natural. It is the slot times `coins` of the record,
   also for a block that has fewer;
4. the frame of the argument. The argument is a value of `bytes`, which is itself a frame. So the
   line stands in a frame within a frame.

```python
def question(use, coins, said):
    key, unit, version, arguments, _ = use
    operation = (frame(key) + frame(unit) + natural(version) +
                 listed([natural(argument) for argument in arguments]) +
                 natural(0) + frame(b"line.hash"))
    return (frame(operation) + natural(0) + natural(0) + natural(arguments[0] * coins) +
            frame(frame(said)))
```

This is the first question of the example `true-claim` of the repeated round, whose claim is a
Boolean and whose first message is an `index<256>`:

```text
1d                                     29 bytes of the operation
   04 6c 69 6e 65                      line
   09 74 72 61 6e 73 70 6f 72 74 01    transport, 1
   01 01                               one argument, a slot of one byte
   00 09 6c 69 6e 65 2e 68 61 73 68    line.hash
00 00                                  no static naturals, no static types
01                                     one byte of the reply
30 2f                                  a frame within a frame, and the line, 47 bytes
01 02                                  the purpose
29                                     41 bytes for the tag, the naturals and the claim
   20 …                                the tag, 32 bytes
   05 01 02 02 ff 01                   the naturals 2 and 255
   01 01                               the claim, true
02 ff 01                               the message, 255
```

The function `sha2-256.mgf1` is MGF1 of RFC 8017 with SHA-256. Its **reply** is the first bytes of
the hashes of the question and a counter of four bytes, the highest first, which begins at 0. No
other function is known by a name.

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
is false. For an `index<n>` and for a `field`, the coin is the residue. For another type of a unit,
the unit says which value a residue stands for. Over a line no coin is a pair or an array.

A slot of `n` bytes has 256^n values. The number of values of the type divides 256^n, or it is at
most 16^n, so that each residue is as likely as another, or nearly. Where neither holds there is no
coin, nor is there one past the end of the reply: the verifier in Lean rejects, and the code here
raises a ValueError. No released scheme draws one there.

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
- where the evidence of an opening is not right for the commitment, the place and the answer;
- where a check of the scheme fails.

A claim that is not the bytes of a value of its type has no verdict, whatever the proof is. Once the
claim is read, the verdict does not rest on the order in which a verifier looks at these. The
questions of a proof that is rejected do. The verifier in Lean looks

1. at the claim and at the frames of the whole proof. Where one of these is wrong, nothing is asked;
2. at the messages from front to back, up to one that is missing or no value, and asks the hash at
   each block on the way. The openings are not among them;
3. at the checks of the scheme, with the openings that they need, and at what is left of the proof.
   Every coin is drawn before, so where one of these fails, each block has its question.

In Lean: `lineVerifier` of
[`QuodLibrary.Transport.Datum`](../library/QuodLibrary/Transport/Datum.lean), or `verifierCode` of
[`QuodLibrary.Transport.Opening.Datum`](../library/QuodLibrary/Transport/Opening/Datum.lean) where
the deployment has a commitment, and
[`Instance.verdict`](../demonstrandum/Demonstrandum/Statement/Published/Verdict.lean).

## The examples of a release

`examples.txt` in the folder of a release has proofs at its instance, to try a verifier on. No
digest that a theorem names covers this file: it is a test, and no part of a statement. Only
[`just releases`](development.md#releases), which writes it again, shows whether an example is
missing. A row is a word and what it says. Bytes are in hexadecimal, a digest with `0x` before it,
and numbers are decimal, with commas between them. `-` stands for none. First come the rows of the
instance:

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
those that a prover draws anew for each proof. The name says what the claim or the witness is. The
name of any other example, from `bit-turned` on, says what was done to the first proof or to its
claim. Four at the equality of two logarithms are made in another way, from
`claim-outside-the-group` to `response-too-large`: every element is 1 and the response is 0, but for
the one that the name speaks of. The equations hold there at any coin, so a verifier that does not
look for what the name says accepts these four.

A proof that is rejected has the questions that the verifier in Lean comes to before it rejects. A
verifier that takes another order may ask more or fewer. The questions are those of the line alone:
the check of an opening asks a hash too, and what it asks there is not in the file.

**Compare the coins, and not the verdicts alone.** A wrong coin shows in `drawn`, and it need not
show in a verdict. Each instance has an accepted proof that is rejected at other coins:

- at equal ratio `true-claim`, and at the equality of two logarithms too;
- at the opened entry `zero-at-0` to `zero-at-3`. The verifier asks for the entry at the sum of the
  first two coins modulo 4, which is to be zero, and the evidence is right at this place alone. That
  of `zero-everywhere` is right at each place. The third coin shows in no verdict here, unless it is
  taken for 0: then `false-claim` is accepted;
- at the repeated round `false-claim-accepted`, by its second coin. A true claim is accepted there
  at any coins, and no example is accepted by its first coin.

Where a verifier gives another verdict, compare from the front: the tag, the first question, its
reply, its coins. One that gives each verdict here may still accept a wrong proof, since the
examples are few. And every block of these instances has as many coins as `coins` says, so no
example shows that the reply is as long for a block that has fewer. The command
[`erat verify`](development.md#the-native-side) gives a verdict at any other claim and proof. No
theorem is about this command either, so where the two differ, one of them is wrong.

## A whole verifier

The [text of equal ratio](../schemes/QuodSchemes/EqualRatioLine/equal_ratio_line.quod) says the rest
of its verifier. A claim is four elements of the integers modulo 2^255 − 19, each in 32 bytes. The
prover says a message of two elements, one coin is drawn, which is an element, and the prover says a
message of one element. The verifier checks two equations.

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
    g, h, u, v = elements(claim, 4)
    try:
        said, answered = chunks(proof)
        (a, b), (z,) = elements(said, 2), elements(answered, 1)
    except ValueError:
        return False
    asked = question(use, coins, line(instance, purpose, naturals, claim, [said]))
    slot, = use[3]
    c = coin(reply(asked, slot * coins), slot, 0, PRIME)
    return (z * g - a - c * u) % PRIME == 0 and (z * h - b - c * v) % PRIME == 0
```

`just check` compares what this code says of each example of this release with the verdict there.
The code is for this instance alone: at another digest nothing tells that the checks are the same.
The published theorem is about the program that the instance names, and not about this code.
