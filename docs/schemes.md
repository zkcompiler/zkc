# The schemes

The folders of [`QuodSchemes`](../schemes/QuodSchemes), one for each scheme:

| Folder | Content |
|---|---|
| `Schnorr` | the Schnorr signature over a group of prime order: no model covers its goal |
| `OpenedEntry` | an entry of a committed vector opened, deployed over the line with a hash tree as the commitment of its kind |
| `EqualLogarithm` | the equality of two logarithms in a group of residues, deployed over the line: its text and its data, whose record passes what is decided of a scheme over the line, the author's part of its two goals, and what is published of it at the group of its text |
| `SumCheck` | sum-check of a table that both sides have, and two protocols whose layers are checked by it: a tree of products, and a circuit of gates, by the value of its outputs at a point or by its outputs. The four schemes are deployed over the line: one text, its data and its rules, the author's part of the goals (`Author`), and what is published of each at every size and at the digest of one instance (`Released`) |

Each has its text beside its data, and [one table](language.md#the-texts-of-the-repository) has the
texts with their tests. The head of a module says what it holds. `Record` is of no one scheme: what
holds of the scheme of every record that a text gives is said in
[what an author proves](proving.md#from-the-record-of-a-text-to-what-is-published).

## What is published of each

[`QuodSchemes.EqualLogarithm`](../schemes/QuodSchemes/EqualLogarithm/Published.lean) is published at
one digest, in the group of 4,096 bits that its text deploys.
[`QuodSchemes.OpenedEntry`](../schemes/QuodSchemes/OpenedEntry/Published.lean) is published at one
digest, and its deployment has a commitment: a tree of hashes. Which unit commits to its message
stands in the instance, and of the two statements only the bound speaks of it, by the queries of the
tree's hash. [`QuodSchemes.SumCheck`](../schemes/QuodSchemes/SumCheck/Published.lean) has the two
statements of each of its four schemes, at every size at which the record makes an instance and the
numbers of the goal cover its protocol, and at one digest of each
([`QuodSchemes.SumCheck.Released`](../schemes/QuodSchemes/SumCheck/Released.lean)): the deployment
gives the modulus, and the statement says that the primitive type is the integers modulo it.

Of `Schnorr` nothing is published, since no model covers [its
goal](development.md#the-library-quodschemes).

## The equality of two logarithms

In `EqualLogarithm` no program and no deployment is written in Lean. The bound of soundness is the
one of the text: the lines that a player hashes and one more, times the share of a scalar in a slot
of 64 bytes, `(2 ^ 256 + 1) / 2 ^ 256` over the order. No theorem asks that the modulus is a prime,
nor how many elements the group has.

## The opened entry

The claim of its protocol is a Boolean. Its hearer hears one oracle message, a vector of four
naturals, and draws one block of three coins, two positions below the length and a natural below
`2 ^ 128`. Its decision computes the position asked as the sum of the two positions by the core's
functions, asks the vector there and accepts where the answer is the natural drawn, or the claim is
true and the answer is zero. The relation is that the claim is true and every entry of the vector is
zero. The error of soundness is one in `2 ^ 128` at the lines asked and four more, times the ratio
of the bias of a block of three slots of 32 bytes, and the loss of the tree's hash over digests of
32 bytes, and that of completeness is zero. The scheme is deployed over the line with the library's
hash tree as the commitment of the vector, whose kind the text declares and the commitment of the
deployment holds.

A text says a scheme at one deployment, with its numbers. The goals of a scheme are stated at a
deployment, and the `Spec` of the opened entry writes out its own (`overLine`): the purpose, the
format and the slot of the line, how many coins a block has, and the tree as the commitment to its
kind. It has no place for the key of the line's use, nor for the names of what computes the hashes.
How many values a type has is not said of a deployment either: a model says it of its own types, and
covers a goal only where a slot gives the coins of the scheme at these numbers. Beside the statement
it is proved that the text chooses the same
([`chosen`](../schemes/QuodSchemes/OpenedEntry/Spec.lean)). So the purpose, the format, the bytes of
a slot and those of a digest of the tree, which `Spec` writes, are those of the text. That the
library makes this deployment of the choices is proved in the module `Instance` (`overLine_chosen`).
The number of coins of a block, which is three, is in `Spec` alone.

Of the schemes over the line `OpenedEntry` has its programs in Lean. `Generated` defines the hearer,
the decision and the program of the roles that speak as what projection gives of the text's protocol
(`stagePrograms`), and over them the verifier and the prover, the wrappers of the line around the
three (`verifierCode`, `proverCode`). `Code` says what the hearer and the decision mean, and
`Speaker` what the prover's program does.

[Reading the statement of a goal](goals.md) has the two goals of `OpenedEntry` as its example, with
their proofs.

## Sum-check, a tree of products and a circuit

The first scheme of the text of sum-check, `Table`, is about a table with `2 ^ n` rows that both
sides have, and the sum of the products of its rows. In each round the prover sends a polynomial by
its coefficients, and at the coin the table becomes one with half as many rows, so the types of what
the loop carries change with the round. The second scheme, `Tree`, is about the product of `2 ^ n`
values. Its protocol takes the layers of a tree of products one after the other, and calls sum-check
once for each, with as many variables as the number of the layer. Its prover computes the layers
once and keeps them in one sequence, whose item at each place is twice as long as the one before it.
Its verifier computes no layer.

The other two are about a circuit of `n` layers, each of `2 ^ w` gates that add or multiply. The
layers are part of the claim. `CircuitAt` is about the value of the list of outputs at a point, and
`Circuit` about the outputs. A gate has an element for its kind and a point for each of its two
inputs. These may be any elements of the field: the relation says what such a gate gives, and the
verifier refuses none. Where the kinds are zeros and ones and the points are corners, which are the
digits of positions of the layer below, the gates are ordinary ones that add or multiply the values
at two positions. Then the relation of `Circuit` says that the outputs are the ones that the gates
compute, and at a corner that of `CircuitAt` says that the value is the output there
(`Circuit.related_ordinary` and `CircuitAt.related_ordinary`, in
[`Author/Ordinary`](../schemes/QuodSchemes/SumCheck/Author/Ordinary.lean)). Whoever wants an
ordinary circuit asks of the claim that each kind, and each coordinate of a gate's points, is zero
or one, and that is enough (`exists_ordinary`).

The protocol takes the layers from the outputs down. A claim on a layer is a weight for each of its
values and their weighted sum, and sum-check brings it down to a gate's place: a point for each of
its two inputs and an element for its kind. There the prover says two values of the layer below, and
a coin makes them one claim. The verifier goes through the gates of each layer once, and computes no
value that a gate gives. In `Circuit` it draws a point first, and calls the protocol of `CircuitAt`
at the value there of the outputs in the claim.

The verifier reads the whole claim, and for each gate it multiplies `2 * w + 1` factors. That is
more than it takes to compute an ordinary gate: the claim gives a circuit gate by gate, and a
verifier saves work only where the layers have a shorter description. For each layer the prover adds
up `2 ^ w` tables, one for each gate, and each has `2 ^ (2 * w + 1)` rows. So its work grows as
`8 ^ w`, and it is a prover for narrow layers. Of one layer with 64, 128 and 256 ordinary gates
[`erat`](releases.md#the-command-erat), in a release build, took 0.7, 5 and 42 seconds to make a
proof, and less than a tenth of a second to verify it.

The stated errors of `Tree`, `CircuitAt` and `Circuit` are not the least that the protocols have,
since each counts the same for every block of coins. The first two count three elements of the
field: a round of sum-check lets a false claim pass at three elements at the most, and the coin that
joins two values at one. `Circuit` counts `w + 3` elements, and the bias of a coin, which is
`(2 ^ 256 + 1) / 2 ^ 256`, to the power `w + 1`. Its first block is the point that the verifier
draws, with `w` coins, and needs `w` elements. Every other block has one coin, and needs three
elements at the most.
