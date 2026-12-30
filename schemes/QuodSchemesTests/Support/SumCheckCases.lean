module

public meta import QuodLibraryTests.Support.Primes
public meta import QuodSchemes.SumCheck.Datum
public meta import QuodSchemesTests.Support.Tested

/-!
# Sum-check, the tree of products and the circuit as cases of the native command

The schemes of `sum_check.quod` with claims and proofs: `Table`, that the products of the rows of a
table have a sum, `Tree`, that some values have a product, `Circuit`, that a circuit of layers of
gates has some outputs at some inputs, and `CircuitAt`, that these have a value at a point. A claim
is the bytes of its elements one after the other, the result last, and a message is the bytes of
some elements, as the coefficients of a polynomial. So both are given here by the residues of their
elements.

**Each check fails alone somewhere.** Where all values are zero, so are all messages of the prover,
whatever the coins are. With one message changed such a proof is right in all but the check that
this message goes into next, and a verifier without the check would accept it. With a zero more or
less in one message it is right in all but the number of elements there, which is the check of the
degree where the message is a polynomial. The first check is of the claim, and fails alone where the
prover answers a claim with another result.
-/

namespace QuodSchemesTests.Support.SumCheckCases

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (naturalBytes)
open QuodLibraryTests.Primes (large)
open QuodSchemes.SumCheck (Circuit.scheme CircuitAt.scheme Table.scheme Tree.scheme)
open QuodSchemesTests.Support.ReleaseCases

public meta section

/-- The bytes of elements, each given by its residue. -/
def written (elements : List Nat) : List UInt8 := elements.flatMap (naturalBytes 32)

/-- The proof with these messages. -/
def saying (messages : List (List Nat)) : List UInt8 :=
  messages.flatMap (Bytes.writeBytes ∘ written)

/-- So many elements that are not alike, the greatest one first. -/
def unlike (count : Nat) : List Nat :=
  (List.range count).map fun place => (2 ^ 200 + 7) ^ place * (large - 1) % large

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
  others.flatMap fun (wrong, message) => (List.range sizes.length).map fun place =>
    (s!"zeros-{wrong}-at-message-{place + 1}", saying <| sizes.zipIdx.map fun (size, here) =>
      if here == place then message size else List.replicate size 0)

/-- A scheme of the text at static naturals, with claims by their elements: the one that is given,
which is true, the one whose last element is one more, and zeros. An error where the proof of a true
claim is refused, where that of the false one is accepted or a proof of zeros with another message,
and where the messages have other numbers of elements than `sizes` says.

The pairs are each claim with each proof; the true claim with its proof changed: the lowest bit
turned at each length and at each element, a byte more, a byte less, and no byte; the claim changed,
with the proof: the lowest bit of every third element turned, every third element written as the
number that is the modulus more, an element more, one less, a byte more, a byte less, and none; and
the bytes that are refused by a name. -/
def tested (name : String) (text : Scheme) (naturals sizes claim : List Nat) :
    Except String Tested := do
  let released ← Released.of name text naturals
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly released.whole.deployment.choices
      released.whole.deployment.capacity | throw "a deployment with no meaning"
  let I := a.model.interpretation
  let [type, _] := parametersAt text.relation naturals | throw "a relation of another shape"
  let said := fun elements : List Nat => match readValue I.formats 0 type (written elements) with
    | some (claim, []) => proved I released (encode I.carrier type claim) (.tuple [])
    | _ => .error "no claim"
  let related ← said claim
  let other ← said (claim.dropLast ++ [(claim.getLastD 0 + 1) % large])
  let zeros ← said (List.replicate claim.length 0)
  unless related.accepted && zeros.accepted do throw "a true claim has a proof that is refused"
  if other.accepted then throw "the proof of a false claim is accepted"
  unless zeros.proof == saying (sizes.map (List.replicate · 0)) do throw "a proof of another form"
  let others := otherZeros sizes
  if others.any (released.verdict zeros.claim ·.2 != some false) then
    throw "a proof is accepted where one message is another one"
  let raised := fun (bytes : List UInt8) (place : Nat) => renumbered bytes place 32 (· + large)
  let places := ((List.range claim.length).filter (· % 3 == 0)).map (32 * ·)
  -- A message has so many bytes after its length. The places are of its length and its elements.
  let (parts, _) := sizes.foldl (init := (([] : List Nat), 0)) fun (parts, start) size =>
    let front := (Bytes.writeNatural (32 * size)).length
    (parts ++ start :: (List.range size).map (start + front + 32 * ·), start + front + 32 * size)
  let last := related.proof.length - 32
  let proofs := [("true-claim", related), ("false-claim", other), ("true-claim-of-zeros", zeros)]
  -- Where the prover says nothing, the proof has no last element.
  let elements : List Example := if sizes.isEmpty then [] else
    [{ name := "residue-too-large", claim := related.claim, proof := raised related.proof last },
      { name := "modulus-for-zero", claim := zeros.claim, proof := raised zeros.proof last }]
  let refused := elements ++
    [{ name := "claim-residue-too-large", claim := raised related.claim 0, proof := related.proof,
        verdicts := [none] },
      { name := "claim-modulus-for-zero", claim := raised zeros.claim 0, proof := zeros.proof,
        verdicts := [none] }] ++
      others.map fun (name, proof) => { name, claim := zeros.claim, proof }
  return ⟨released, proofs, refused,
    proofs.flatMap (fun one => proofs.map fun two => (one.2.claim, two.2.proof)) ++
      (parts.map (turned related.proof) ++ lengths related.proof).map (related.claim, ·) ++
      (places.map (turned related.claim) ++ places.map (raised related.claim) ++
        [related.claim ++ written [0], related.claim.drop 32] ++
        lengths related.claim).map (·, related.proof) ++
      refused.map fun one => (one.claim, one.proof)⟩

/-- The sum of the products of the rows of a table with so many columns and `2 ^ n` rows, whose
elements are given one row after the other. -/
def table (columns n : Nat) : Except String Tested :=
  let values := unlike (2 ^ n * columns)
  let row := fun place : Nat => (values.drop (columns * place)).take columns
  let products := (List.range (2 ^ n)).map fun place => (row place).foldl (· * ·) 1
  tested "Table" Table.scheme [columns, n] (List.replicate n (columns + 1))
    (values ++ [products.sum % large])

/-- The product of `2 ^ n` values. In layer `i` the prover says `i` polynomials of degree three, and
then two elements. -/
def tree (n : Nat) : Except String Tested :=
  let values := unlike (2 ^ n)
  let sizes := (List.range n).flatMap fun i => List.replicate i 4 ++ [1, 1]
  tested "Tree" Tree.scheme [n] sizes (values ++ [values.foldl (· * ·) 1 % large])

/-- The value at a point of the polynomial that is linear in each variable and has these values at
zeros and ones, the lowest digit of a place first. -/
def valueAt (values point : List Nat) : Nat :=
  let half := fun (values : List Nat) (x : Nat) => (List.range (values.length / 2)).map fun place =>
    let (low, high) := (values.getD (2 * place) 0, values.getD (2 * place + 1) 0)
    (low * (large + 1 - x) + high * x) % large
  (point.foldl half values).headD 0

/-- A gate: its kind, and the places of its two inputs by their coordinates. -/
abbrev Gate := Nat × List Nat × List Nat

/-- What a gate makes of the layer below: a sum where its kind is zero, and a product where it is
one. -/
def output (values : List Nat) : Gate → Nat
  | (kind, left, right) =>
    let (left, right) := (valueAt values left, valueAt values right)
    ((large + 1 - kind) * (left + right) + kind * left * right) % large

/-- Layers of gates of a circuit, from the inputs up, each with `2 ^ w` gates. They add and multiply
by turns, and the places of their inputs go by one and by three. The first gate of all has elements
that are neither zeros nor ones. -/
def gates (w n : Nat) : List (List Gate) :=
  let digits := fun place => (List.range w).map fun digit => place / 2 ^ digit % 2
  let layers := (List.range n).map fun layer => (List.range (2 ^ w)).map fun gate =>
    ((layer + gate) % 2, digits (layer + gate), digits (3 * gate + 1))
  let other := unlike (2 * w + 1)
  layers.modify 0 (·.modify 0 fun _ => (other.getD 0 0, (other.drop 1).splitAt w))

/-- The elements of layers of gates, and the inputs of the circuit with its outputs. -/
def circuit (w n : Nat) : List Nat × List Nat × List Nat :=
  let gates := gates w n
  let inputs := unlike (2 ^ w)
  let outputs := gates.foldl (fun values layer => layer.map (output values)) inputs
  (gates.flatten.flatMap fun (kind, left, right) => kind :: left ++ right, inputs, outputs)

/-- In a layer of gates the prover says a polynomial of degree three for each coordinate of a gate,
and then two elements. -/
def layers (w n : Nat) : List Nat :=
  (List.replicate n (List.replicate (2 * w + 1) 4 ++ [2])).flatten

/-- The outputs of a circuit with `n` layers of `2 ^ w` gates. -/
def outputs (w n : Nat) : Except String Tested :=
  let (gates, inputs, outputs) := circuit w n
  tested "Circuit" Circuit.scheme [w, n] (layers w n) (gates ++ inputs ++ outputs)

/-- The circuits that are timed, each with four layers of gates. Their programs are made at each
width, since the coins of the first point are one block. -/
def timed : Except String (List Released) :=
  [3, 4, 5, 6, 7].mapM fun w => Released.of "Circuit" Circuit.scheme [w, 4]

/-- The value of these outputs at a point. -/
def outputsAt (w n : Nat) : Except String Tested :=
  let (gates, inputs, outputs) := circuit w n
  let point := (unlike (w + 1)).drop 1
  tested "CircuitAt" CircuitAt.scheme [w, n] (layers w n)
    (gates ++ inputs ++ point ++ [valueAt outputs point])

end

end QuodSchemesTests.Support.SumCheckCases
