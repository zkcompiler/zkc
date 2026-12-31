module

public meta import QuodLibraryTests.Support.Primes
public meta import QuodSchemes.SumCheck.Datum
public meta import QuodSchemesTests.Support.LineExamples
public meta import QuodSchemesTests.Support.RunFields
public meta import QuodSchemesTests.Support.Tested

/-!
# Sum-check, the tree of products and the circuit as cases of the native command

The schemes of `sum_check.quod` with claims and proofs: `Table`, that the products of the rows of a
table have a sum, `Tree`, that some values have a product, `Circuit`, that a circuit of layers of
gates has some outputs at some inputs, and `CircuitAt`, that these have a value at a point. A claim
is the bytes of its elements one after the other, the result last, and a message is the bytes of
some elements, as the coefficients of a polynomial. So both are given here by the residues of their
elements.

**The cases are chosen so that each equation of a verifier fails alone at one of them**, where a
verifier without it accepts what is refused here. The first one is of the result, and fails alone
where the prover answers a claim with another result. For the others there is the claim of zeros:
all messages of its prover are zeros too, whatever the coins are. This proof is right in all but one
check

* where one message is changed: in the equation that the message goes into next. The exception is
  the message at the end of a layer of a circuit, whose two values go into two equations. Where they
  are changed before any coin is known both fail, and where they are chosen after the coin that is
  drawn before them, as a prover that cheats would choose them, the second alone (`chosen`);
* at a claim whose result is zero and whose other elements are not: in the last equation, which is
  of these elements;
* where one message has a zero more or less: in the number of its elements, which is the check of
  the degree where the message is a polynomial;
* where one element is written as the modulus and not as zero: in that an element is below the
  modulus. The cases have this at the first element of each message, at the last one of the proof
  and at the first one of the claim.

At a table there are two more proofs, of another claim, in which the number of the messages alone is
wrong (`table`).

**What `just test-native` asks of this.** The modulus is refused for each element of the proof of
zeros, which a test writes (`erat/tool/tests/by_hand.rs`). Of the equations it asks less: a program
by hand that leaves out one kind of equation, wherever it stands, gives another verdict than Lean at
some case. The mistakes that leave them out (`scripts/native_tool_mistakes.py`) have names that end
in `is not asked`: the sum of a polynomial at zero and at one, the first sum of a later layer of a
circuit, the product of two halves or at the end of a layer, and the value of the table or of the
inputs. One more holds no polynomial after the first to the one before it. So no test asks that the
equation of each round and layer fails alone, and `CircuitAt` has no program by hand.
-/

namespace QuodSchemesTests.Support.SumCheckCases

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (naturalBytes)
open QuodLibraryTests.Primes (large)
open QuodSchemes.SumCheck (Circuit.scheme CircuitAt.scheme Table.scheme Tree.scheme)
open QuodSchemesTests.Support.LineExamples (Line)
open QuodSchemesTests.Support.ReleaseCases
open QuodSchemesTests.Support.RunFields (schemeOver)

public meta section

/-- At an instance whose claims have no witness of any byte: the claim that some bytes are, with the
proof that the prover gives, and whether the relation holds of it. -/
def claims (released : Released) :
    Except String ((List UInt8 → Except String Proved) × (List UInt8 → Except String Bool)) := do
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly released.whole.deployment.choices
      released.whole.deployment.capacity | throw "a deployment with no meaning"
  let I := a.model.interpretation
  let [type, _] := parametersAt released.text.relation released.naturals
    | throw "a relation of another shape"
  let value := fun bytes : List UInt8 => match readValue I.formats 0 type bytes with
    | some (claim, []) => .ok (encode I.carrier type claim)
    | _ => .error "no claim"
  return (fun claim => do proved I released (← value claim) (.tuple []),
    fun claim => do relates I released (← value claim) (.tuple []))

/-- The bytes of elements, each given by its residue. -/
def written (elements : List Nat) : List UInt8 := elements.flatMap (naturalBytes 32)

/-- The proof with these messages. -/
def saying (messages : List (List Nat)) : List UInt8 :=
  messages.flatMap (Bytes.writeBytes ∘ written)

/-- So many elements that are not alike, the greatest one first. -/
def unlike (count : Nat) : List Nat :=
  (List.range count).map fun place => (2 ^ 200 + 7) ^ place * (large - 1) % large

/-- The proof of zeros where the message at a place is another one, at messages with so many
elements each. -/
def zerosBut (sizes : List Nat) (place : Nat) (message : List Nat) : List UInt8 :=
  saying ((sizes.map (List.replicate · 0)).set place message)

/-- The proofs of zeros where one message is another one, at messages with so many elements each, by
what is wrong with the message:

* `changed`: a polynomial is `2 * X - 1`, whose values at zero and at one have the sum zero and
  which is zero at one half alone, and an element is one;
* `longer`: the message has a zero more;
* `shorter`: it has a zero less. -/
def otherZeros (sizes : List Nat) : List (String × List UInt8) :=
  let others : List (String × (Nat → List Nat)) :=
    [("changed", fun size =>
        if size == 1 then [1] else [large - 1, 2] ++ List.replicate (size - 2) 0),
      ("longer", fun size => List.replicate (size + 1) 0),
      ("shorter", fun size => List.replicate (size - 1) 0)]
  others.flatMap fun (wrong, message) => sizes.zipIdx.map fun (size, place) =>
    (s!"zeros-{wrong}-at-message-{place + 1}", zerosBut sizes place (message size))

/-- A scheme of the text at static naturals, with claims by their elements: some data with their
result, which is a true claim, the claim whose last element is one more, zeros, and `others`, which
are true too, each with its name. An error where the proof of a true claim is refused, where that of
the false one is accepted or a proof of zeros with another message, and where the messages have
other numbers of elements than `sizes` says.

The pairs are each claim with each proof; the true claim with its proof changed: the lowest bit
turned at each length and at each element, a byte more, a byte less, and no byte; the claim changed,
with the proof: each element with its lowest bit turned, each written as the number that is the
modulus more, an element more, one less, a byte more, a byte less, and none; the claim of zeros with
its proof where the first element of a message is the modulus; and the bytes that are refused by a
name. -/
def tested (name : String) (text : Scheme) (naturals sizes data result : List Nat)
    (others : List (String × List Nat) := []) : Except String Tested := do
  let released ← Released.of name text naturals
  let (proving, _) ← claims released
  let said := fun elements : List Nat => proving (written elements)
  let claim := data ++ result
  let related ← said claim
  let other ← said (claim.dropLast ++ [(claim.getLastD 0 + 1) % large])
  let zeros ← said (List.replicate claim.length 0)
  let others ← others.mapM fun (name, claim) => return (name, ← said claim)
  unless (related :: zeros :: others.map (·.2)).all (·.accepted) do
    throw "a true claim has a proof that is refused"
  if other.accepted then throw "the proof of a false claim is accepted"
  unless zeros.proof == saying (sizes.map (List.replicate · 0)) do throw "a proof of another form"
  let raised := fun (bytes : List UInt8) (place : Nat) => renumbered bytes place 32 (· + large)
  let places := (List.range claim.length).map (32 * ·)
  -- A message is its length and so many bytes: the place of the length and those of the elements.
  let (parts, _) := sizes.foldl (init := (([] : List (Nat × List Nat)), 0))
    fun (parts, start) size =>
      let front := start + (Bytes.writeNatural (32 * size)).length
      (parts ++ [(start, (List.range size).map (front + 32 * ·))], front + 32 * size)
  let last := related.proof.length - 32
  let changed := otherZeros sizes
  let above := (parts.filterMap (·.2.head?)).map (raised zeros.proof)
  if (changed.map (·.2) ++ above).any (released.verdict zeros.claim · != some false) then
    throw "a proof is accepted where one message is another one"
  let proofs :=
    [("true-claim", related), ("false-claim", other), ("true-claim-of-zeros", zeros)] ++ others
  -- Where the prover says nothing, the proof has no last element.
  let elements : List Example := if sizes.isEmpty then [] else
    [{ name := "residue-too-large", claim := related.claim, proof := raised related.proof last },
      { name := "modulus-for-zero", claim := zeros.claim, proof := raised zeros.proof last }]
  let refused := elements ++
    [{ name := "claim-residue-too-large", claim := raised related.claim 0, proof := related.proof,
        verdicts := [none] },
      { name := "claim-modulus-for-zero", claim := raised zeros.claim 0, proof := zeros.proof,
        verdicts := [none] },
      { name := "zero-result", claim := written (data ++ result.map fun _ => 0),
        proof := zeros.proof }] ++
      changed.map fun (name, proof) => { name, claim := zeros.claim, proof }
  return ⟨released, proofs, refused,
    proofs.flatMap (fun one => proofs.map fun two => (one.2.claim, two.2.proof)) ++
      ((parts.flatMap fun (length, elements) => length :: elements).map (turned related.proof) ++
        lengths related.proof).map (related.claim, ·) ++
      (places.map (turned related.claim) ++ places.map (raised related.claim) ++
        [related.claim ++ written [0], related.claim.drop 32] ++
        lengths related.claim).map (·, related.proof) ++
      above.map (zeros.claim, ·) ++ refused.map fun one => (one.claim, one.proof)⟩

/-- The sum of the products of the rows of a table with so many columns and `2 ^ n` rows, whose
elements are given one row after the other.

**The number of the messages alone is wrong at two proofs.** The claim is that `2 ^ n` rows which
end with a two, after ones, have the sum `2 ^ (n + 1)`. Each message of its prover is a number
alone, the half of the sum that is left, and the product of a row is the number of the last one. A
message less leaves two rows with the sum of their products, and one more leaves no row, whose
product is one. An error where the prover says something else. -/
def table (columns n : Nat) : Except String Tested := do
  let values := unlike (2 ^ n * columns)
  let row := fun place : Nat => (values.drop (columns * place)).take columns
  let products := (List.range (2 ^ n)).map fun place => (row place).foldl (· * ·) 1
  let row := List.replicate (columns - 1) 1 ++ [2]
  let twos := (List.replicate (2 ^ n) row).flatten ++ [2 ^ (n + 1)]
  let halves := fun count => saying <| (List.range count).map fun place =>
    2 ^ (n - place) :: List.replicate columns 0
  let tested ← tested "Table" Table.scheme [columns, n] (List.replicate n (columns + 1)) values
    [products.sum % large] [("true-claim-of-twos", twos)]
  unless (tested.proofs.lookup "true-claim-of-twos").any (·.proof == halves n) do
    throw "the messages at a table of twos are other ones"
  let claim := written twos
  return { tested with refused := tested.refused ++
    [{ name := "message-too-few", claim, proof := halves (n - 1) },
      { name := "message-too-many", claim, proof := halves (n + 1) }] }

/-- The product of `2 ^ n` values. In layer `i` the prover says `i` polynomials of degree three, and
then two elements. -/
def tree (n : Nat) : Except String Tested :=
  let values := unlike (2 ^ n)
  let sizes := (List.range n).flatMap fun i => List.replicate i 4 ++ [1, 1]
  tested "Tree" Tree.scheme [n] sizes values [values.foldl (· * ·) 1 % large]

/-- The value at a point of the polynomial that is linear in each variable and has these values at
zeros and ones, the lowest digit of a place first. -/
def valueAt (values point : List Nat) : Nat :=
  let half := fun (values : List Nat) (x : Nat) => (List.range (values.length / 2)).map fun place =>
    let (low, high) := (values.getD (2 * place) 0, values.getD (2 * place + 1) 0)
    (low * (large + 1 - x) + high * x) % large
  (point.foldl half values).headD 0

/-- A gate by its elements: its kind, and the coordinates of the places of its two inputs, the left
one first. -/
abbrev Gate := List Nat

/-- What a gate makes of the layer below: a sum where its kind is zero, and a product where it is
one. -/
def output (values : List Nat) (gate : Gate) : Nat :=
  let (kind, places) := (gate.headD 0, gate.tail)
  let (left, right) := places.splitAt (places.length / 2)
  let (left, right) := (valueAt values left, valueAt values right)
  ((large + 1 - kind) * (left + right) + kind * left * right) % large

/-- The gates of a circuit, a layer of `2 ^ w` after the other from the inputs up. They add and
multiply by turns, and the places of their inputs go by one and by three. The fourth gate of a layer
is the first one again. -/
def gates (w n : Nat) : List Gate :=
  let digits := fun place => (List.range w).map fun digit => place / 2 ^ digit % 2
  (List.range n).flatMap fun layer => (List.range (2 ^ w)).map fun gate =>
    let gate := gate % 3
    (layer + gate) % 2 :: digits (layer + gate) ++ digits (3 * gate + 1)

/-- These gates with some elements that are neither zeros nor ones: two, and elements near the
modulus. By turns it is the last element of a gate alone, the kind alone, the first coordinate
alone, none, and all. So in a circuit of four gates one adds or multiplies and the others do
neither. With no coordinate the kind is the only element. -/
def mixedGates (w n : Nat) : List Gate :=
  (gates w n).zipIdx.map fun (gate, number) =>
    let last := 2 * w
    let others := [[last], [0], [min 1 last], [], List.range (last + 1)].getD ((number + w) % 5) []
    gate.zipIdx.map fun (element, place) =>
      if !others.contains place then element
      else if (number + place) % 2 == 0 then 2 else large - 1 - place

/-- In a layer of gates the prover says a polynomial of degree three for each coordinate of a gate,
and then two elements. -/
def layers (w n : Nat) : List Nat :=
  (List.replicate n (List.replicate (2 * w + 1) 4 ++ [2])).flatten

/-- At each layer of a circuit the claim and the proof of zeros with two other values at the end of
the layer, which are chosen after the coin `k` that is drawn before them: `1` and `k - 1`. The check
there is that a product is zero, whose last factor is `(1 - k) * (1 + (k - 1)) + k * (k - 1)`, so it
holds at these. The next one fails alone, which is the first of the layer below, or the last of all.
-/
def chosen (w n : Nat) (tested : Tested) : Except String (List Example) := do
  let some zeros := tested.proofs.lookup "true-claim-of-zeros" | throw "there is no proof of zeros"
  let some drawn := (← Line.of tested.released).drawn zeros.claim zeros.proof
    | throw "there is no run on the proof of zeros"
  (List.range n).mapM fun layer => do
    let before := (2 * w + 2) * layer + 2 * w + 1
    let some [coin] := drawn.lookup before | throw "a layer ends with another number of coins"
    return {
      name := s!"zeros-chosen-at-message-{before + 1}", claim := zeros.claim
      proof := zerosBut (layers w n) before [1, (coin + large - 1) % large] }

/-- A scheme about a circuit with `n` layers of `2 ^ w` gates: the result is the outputs, or their
value at a point, which the claim has too. Where there is a gate, another true claim has the mixed
gates. No two elements of the inputs and of the point are alike, and none is the greatest one, so
each is another element where its lowest bit is turned. -/
def circuit (name : String) (text : Scheme) (w n : Nat) (atPoint : Bool) :
    Except String Tested := do
  let (inputs, point) := ((unlike (1 + 2 ^ w + w)).drop 1).splitAt (2 ^ w)
  let claim := fun gates : List Gate =>
    let outputs := (List.range n).foldl (init := inputs) fun values layer =>
      ((gates.drop (2 ^ w * layer)).take (2 ^ w)).map (output values)
    if atPoint then (gates.flatten ++ inputs ++ point, [valueAt outputs point])
    else (gates.flatten ++ inputs, outputs)
  let (data, result) := claim (gates w n)
  let (mixed, itsResult) := claim (mixedGates w n)
  let tested ← tested name text [w, n] (layers w n) data result
    (if n == 0 then [] else [("true-claim-of-mixed-gates", mixed ++ itsResult)])
  return { tested with refused := tested.refused ++ (← chosen w n tested) }

/-- The outputs of a circuit with `n` layers of `2 ^ w` gates. -/
def outputs (w n : Nat) : Except String Tested :=
  circuit "Circuit" Circuit.scheme w n (atPoint := false)

/-- The circuits that are timed, each with four layers of gates. Their programs are made at each
width, since the coins of the first point are one block. -/
def timed : Except String (List Released) :=
  [3, 4, 5, 6, 7].mapM fun w => Released.of "Circuit" Circuit.scheme [w, 4]

/-- The value of these outputs at a point. -/
def outputsAt (w n : Nat) : Except String Tested :=
  circuit "CircuitAt" CircuitAt.scheme w n (atPoint := true)

/-! ## Elements of one byte

Over so few elements a proof that no prover gives is accepted where a coin falls right, and few
tries find one. -/

/-- Two examples among claims with proofs, by a name: the first one that is accepted and the first
one that is rejected. An error where all of them have one verdict. -/
def byVerdict (released : Released) (name : String) (pairs : List (List UInt8 × List UInt8)) :
    Except String (List Example) :=
  [("accepted", true), ("rejected", false)].mapM fun (word, accepted) =>
    match pairs.find? fun (claim, proof) => released.verdict claim proof == some accepted with
    | some (claim, proof) =>
      .ok { name := s!"{name}-{word}", claim, proof, verdicts := [some accepted] }
    | none => .error s!"{released.name}: no {name} is {word}"

/-- A table with one column and two rows over the integers modulo 3, each in one byte, with a coin
that is read from one byte. The pairs are every claim with every message of two elements.

**A claim that has no witness is accepted where its coin falls right.** A witness of this scheme has
no bytes, so there is one alone. The claims that are looked at say that `a` and `b` have the sum
zero where they have not, and the message says the polynomial zero. It is right in the first check,
and in the last one where `a + (b - a) * X` is zero at the coin. In these examples a verdict shows
the last coin of a sum-check: with the messages of the prover the last check is right at any coin.

An error where the relation holds of such a claim, and where it does not hold of the true one. -/
def overThree : Except String Tested := do
  let released ← Released.of "TableOverThree" (schemeOver Table.scheme 3 1 1) [1, 1]
  let (proving, holds) ← claims released
  let known ← proving [1, 0, 1]
  unless (← holds known.claim) && known.accepted && known.proof == [2, 1, 2] do
    throw "the true claim has another proof"
  let elements : List UInt8 := [0, 1, 2]
  let pairs := elements.flatMap fun first => elements.map (first, ·)
  let others := (pairs.filter fun (first, second) => (first + second) % 3 != 0).map
    fun (first, second) => [first, second, 0]
  if ← others.anyM holds then throw "a claim that is looked at has a witness"
  let chosen ← byVerdict released "false-claim" (others.map (·, Bytes.writeBytes [0, 0]))
  return ⟨released, [("true-claim", known)],
    chosen ++ [{ name := "residue-too-large", claim := known.claim, proof := [2, 4, 2] },
      { name := "claim-residue-too-large", claim := [1, 0, 4], proof := known.proof,
        verdicts := [none] }],
    pairs.flatMap fun (first, second) => elements.flatMap fun sum =>
      pairs.map fun (low, high) => ([first, second, sum], Bytes.writeBytes [low, high])⟩

/-- A circuit with twelve layers of one gate over the integers modulo 256, each in one byte: every
byte is an element. **A run has 24 blocks**, of one coin each, and a coin has all values of the one
byte that it is read from. The kinds of the gates and the input are the odd numbers from 3 on, so
the value of each layer is odd.

**A proof with a bit turned is accepted where the coins fall right**, at the claim of zeros, whose
proof is zeros at any coins. The bit is the highest one of the second value at the end of a layer.
It is 128, which an even number takes to zero. In the check there it is multiplied by a number that
the coins before it give, and in the next claim by the coin after it.

The pairs are both claims with each element at the end of a layer changed so, one at a time. -/
def overBytes : Except String Tested := do
  let layers := 12
  let released ← Released.of "CircuitOverBytes" (schemeOver Circuit.scheme 256 1 1) [0, layers]
  let (proving, holds) ← claims released
  let front : List UInt8 := (List.range (layers + 1)).map fun place => (2 * place + 3).toUInt8
  let some output ← (List.range 256).findM? fun output => holds (front ++ [output.toUInt8])
    | throw "a circuit has no output"
  let known ← proving (front ++ [output.toUInt8])
  let zeros ← proving (List.replicate (layers + 2) 0)
  unless known.accepted && zeros.accepted do throw "a true claim has a proof that is refused"
  let turned := fun (one : Proved) (element : Nat) => (List.range layers).map fun layer =>
    (one.claim, one.proof.modify (8 * layer + 6 + element) (· ^^^ 128))
  return ⟨released, [("true-claim-of-mixed-gates", known), ("true-claim-of-zeros", zeros)],
    ← byVerdict released "highest-bit-turned" (turned zeros 1),
    [known, zeros].flatMap fun one => turned one 0 ++ turned one 1⟩

end

end QuodSchemesTests.Support.SumCheckCases
