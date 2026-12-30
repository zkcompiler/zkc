module

public import Demonstrandum.Statement.Published
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Arithmetic.Spec
public import QuodLibrary.Catalogue
public import QuodSchemes.SumCheck.Author.Relations
public import QuodSchemes.SumCheck.Stated
import QuodSchemes.SumCheck.Published

/-!
# Sum-check, the tree of products and the circuit, as they are released

`QuodSchemes.SumCheck.Published` has what is published of each scheme of the text at every size, of
the instance that the record makes there. Here are the same statements at one size of each, where
the digests stand in the place of the instance and of its prover: these are the theorems of the
release. A name ends with the static naturals.

At another size a statement has the naturals of that size and the digests of its instance. Nothing
else differs, in it or in its proof. The kernel makes the instance, computes the digests, and
decides that the numbers of the goal cover the protocol.
-/

namespace QuodSchemes.SumCheck.Released

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic hiding meaning

public section

/-! ## A table with two columns and eight rows -/

/-- The digests of the instance and of its prover. -/
private theorem Table.digests_2_3 :
    ∃ made : (Table.scheme.made [2, 3] catalogue provers).isSome = true,
      ((Table.scheme.made [2, 3] catalogue provers).get made).1.digest =
          0xee3480b13fb5fe579b0f498be6bd2b35c82138d132908e4fdfb7ae891d381f06 ∧
        ((Table.scheme.made [2, 3] catalogue provers).get made).2.digestNumber =
          0xcf5cff7aa94fd06231ccf69b20b87f4a850d8a8ae6affa3eebaf0638e5ceef05 := by
  decide +kernel

/-- **Sum-check of a table with two columns and eight rows is sound.** A player that hashes `q`
lines gives a claim, which is a table and a number, and a proof. The chance that the verifier
accepts them and the number is not the sum over the rows of the products of their two entries is at
most `(q + 3) * (1 + 1 / 2 ^ 256) * 2 / p`, where `p` is the prime of the field. -/
theorem Table.sound_2_3 : Demonstrandum.Sound catalogue
    0xee3480b13fb5fe579b0f498be6bd2b35c82138d132908e4fdfb7ae891d381f06
    (Arithmetic.carrier (ZMod Primes.p25519)) (Table.claim 2 3) Table.witness
    (Author.Table.Related (F := ZMod Primes.p25519) 2 3) (Table.bound 2 3) :=
  let ⟨made, digest, _⟩ := Table.digests_2_3
  ⟨_, digest, Published.Table.sound 2 3 made (by decide +kernel)⟩

/-- **It is complete.** The verifier always accepts what the prover gives of a claim whose number is
the sum. -/
theorem Table.complete_2_3 : Demonstrandum.Complete catalogue
    0xee3480b13fb5fe579b0f498be6bd2b35c82138d132908e4fdfb7ae891d381f06
    0xcf5cff7aa94fd06231ccf69b20b87f4a850d8a8ae6affa3eebaf0638e5ceef05
    (Arithmetic.carrier (ZMod Primes.p25519)) (Table.claim 2 3) Table.witness
    (Author.Table.Related (F := ZMod Primes.p25519) 2 3) fun _ => 0 :=
  let ⟨made, digest, prover⟩ := Table.digests_2_3
  ⟨_, _, digest, prover, Published.Table.complete 2 3 made⟩

/-! ## The product of eight values -/

/-- The digests of the instance and of its prover. -/
private theorem Tree.digests_3 :
    ∃ made : (Tree.scheme.made [3] catalogue provers).isSome = true,
      ((Tree.scheme.made [3] catalogue provers).get made).1.digest =
          0x656e64612094c355409a317f97554feb24ca1cb9f9be9e93e296658fd8727013 ∧
        ((Tree.scheme.made [3] catalogue provers).get made).2.digestNumber =
          0x6905c6e1ba2089a9f213e67d376c4e8896efda7c16f1b3f88fd37ea8dd13abc3 := by
  decide +kernel

/-- **The tree of products of eight values is sound.** A player that hashes `q` lines gives a claim,
which is eight inputs and an output, and a proof. The chance that the verifier accepts them and the
output is not the product of the inputs is at most `(q + 6) * (1 + 1 / 2 ^ 256) * 3 / p`, where `p`
is the prime of the field. -/
theorem Tree.sound_3 : Demonstrandum.Sound catalogue
    0x656e64612094c355409a317f97554feb24ca1cb9f9be9e93e296658fd8727013
    (Arithmetic.carrier (ZMod Primes.p25519)) (Tree.claim 3) Tree.witness
    (Author.Tree.Related (F := ZMod Primes.p25519) 3) (Tree.bound 3) :=
  let ⟨made, digest, _⟩ := Tree.digests_3
  ⟨_, digest, Published.Tree.sound 3 made (by decide +kernel)⟩

/-- **It is complete.** The verifier always accepts what the prover gives of a claim whose output is
the product. -/
theorem Tree.complete_3 : Demonstrandum.Complete catalogue
    0x656e64612094c355409a317f97554feb24ca1cb9f9be9e93e296658fd8727013
    0x6905c6e1ba2089a9f213e67d376c4e8896efda7c16f1b3f88fd37ea8dd13abc3
    (Arithmetic.carrier (ZMod Primes.p25519)) (Tree.claim 3) Tree.witness
    (Author.Tree.Related (F := ZMod Primes.p25519) 3) fun _ => 0 :=
  let ⟨made, digest, prover⟩ := Tree.digests_3
  ⟨_, _, digest, prover, Published.Tree.complete 3 made⟩

/-!
## One layer of two gates, at a point

A gate is an element for its kind and a point for each of its two inputs. These may be any elements
of the field: the relation says what such a gate gives, and the verifier refuses none. Where all are
zeros and ones, each gate adds or multiplies two values of the layer below it, and what the relation
says of a circuit of such gates is in `QuodSchemes.SumCheck.Author.Ordinary`.
-/

/-- The digests of the instance and of its prover. -/
private theorem CircuitAt.digests_1_1 :
    ∃ made : (CircuitAt.scheme.made [1, 1] catalogue provers).isSome = true,
      ((CircuitAt.scheme.made [1, 1] catalogue provers).get made).1.digest =
          0xb070cb39b5dd833e5ec719227b1500d216a5a903137104660fcfde3d2fe8ac38 ∧
        ((CircuitAt.scheme.made [1, 1] catalogue provers).get made).2.digestNumber =
          0xa8af1e2e7d986cc049cb540678adb6c900fe0c3c7dc31f448fbb8349aee1ffa9 := by
  decide +kernel

/-- **A value of the outputs of one layer of two gates is sound.** A player that hashes `q` lines
gives a claim, which is the two gates, two inputs, a point and a value, and a proof. The chance that
the verifier accepts them and the value is not that of the extension of the outputs at the point is
at most `(q + 4) * (1 + 1 / 2 ^ 256) * 3 / p`, where `p` is the prime of the field. The kinds, the
places and the point are any elements of it. Where all are zeros and ones, the value is one output
of gates that add and multiply (`CircuitAt.related_ordinary`). -/
theorem CircuitAt.sound_1_1 : Demonstrandum.Sound catalogue
    0xb070cb39b5dd833e5ec719227b1500d216a5a903137104660fcfde3d2fe8ac38
    (Arithmetic.carrier (ZMod Primes.p25519)) (CircuitAt.claim 1 1) CircuitAt.witness
    (Author.CircuitAt.Related (F := ZMod Primes.p25519) 1 1) (CircuitAt.bound 1 1) :=
  let ⟨made, digest, _⟩ := CircuitAt.digests_1_1
  ⟨_, digest, Published.CircuitAt.sound 1 1 made (by decide +kernel)⟩

/-- **It is complete.** The verifier always accepts what the prover gives of a claim whose value is
that of the outputs at the point. The kinds, the places and the point are any elements here too, and
`CircuitAt.related_ordinary` is about zeros and ones. -/
theorem CircuitAt.complete_1_1 : Demonstrandum.Complete catalogue
    0xb070cb39b5dd833e5ec719227b1500d216a5a903137104660fcfde3d2fe8ac38
    0xa8af1e2e7d986cc049cb540678adb6c900fe0c3c7dc31f448fbb8349aee1ffa9
    (Arithmetic.carrier (ZMod Primes.p25519)) (CircuitAt.claim 1 1) CircuitAt.witness
    (Author.CircuitAt.Related (F := ZMod Primes.p25519) 1 1) fun _ => 0 :=
  let ⟨made, digest, prover⟩ := CircuitAt.digests_1_1
  ⟨_, _, digest, prover, Published.CircuitAt.complete 1 1 made⟩

/-! ## The outputs of two layers of two gates -/

/-- The digests of the instance and of its prover. -/
private theorem Circuit.digests_1_2 :
    ∃ made : (Circuit.scheme.made [1, 2] catalogue provers).isSome = true,
      ((Circuit.scheme.made [1, 2] catalogue provers).get made).1.digest =
          0x2fc971d8fba169d089c523893e2012889d380fffe5f4b9494621faac17f8b15a ∧
        ((Circuit.scheme.made [1, 2] catalogue provers).get made).2.digestNumber =
          0x6beb263d6b710f3651f6cfe4b6660f412f103a1ac51fefcd3416894320caf6d9 := by
  decide +kernel

/-- **The outputs of two layers of two gates are sound.** A player that hashes `q` lines gives a
claim, which is the four gates, two inputs and two outputs, and a proof. The chance that the
verifier accepts them and the outputs are not those of the circuit at the inputs is at most
`(q + 9) * (1 + 1 / 2 ^ 256) ^ 2 * 4 / p`, where `p` is the prime of the field. The kinds and the
places are any elements of it. Where all are zeros and ones, the outputs are those of gates that add
and multiply (`Circuit.related_ordinary`). -/
theorem Circuit.sound_1_2 : Demonstrandum.Sound catalogue
    0x2fc971d8fba169d089c523893e2012889d380fffe5f4b9494621faac17f8b15a
    (Arithmetic.carrier (ZMod Primes.p25519)) (Circuit.claim 1 2) Circuit.witness
    (Author.Circuit.Related (F := ZMod Primes.p25519) 1 2) (Circuit.bound 1 2) :=
  let ⟨made, digest, _⟩ := Circuit.digests_1_2
  ⟨_, digest, Published.Circuit.sound 1 2 made (by decide +kernel)⟩

/-- **It is complete.** The verifier always accepts what the prover gives of a claim whose outputs
are those of the circuit. The kinds and the places are any elements here too, and
`Circuit.related_ordinary` is about zeros and ones. -/
theorem Circuit.complete_1_2 : Demonstrandum.Complete catalogue
    0x2fc971d8fba169d089c523893e2012889d380fffe5f4b9494621faac17f8b15a
    0x6beb263d6b710f3651f6cfe4b6660f412f103a1ac51fefcd3416894320caf6d9
    (Arithmetic.carrier (ZMod Primes.p25519)) (Circuit.claim 1 2) Circuit.witness
    (Author.Circuit.Related (F := ZMod Primes.p25519) 1 2) fun _ => 0 :=
  let ⟨made, digest, prover⟩ := Circuit.digests_1_2
  ⟨_, _, digest, prover, Published.Circuit.complete 1 2 made⟩

end

end QuodSchemes.SumCheck.Released
