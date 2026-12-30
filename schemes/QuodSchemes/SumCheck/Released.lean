module

public import Demonstrandum.Statement.Published
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Arithmetic.Spec
public import QuodLibrary.Catalogue
public import QuodSchemes.SumCheck.Author.Relations
public import QuodSchemes.SumCheck.Stated
import QuodSchemes.SumCheck.Published

/-!
# Sum-check and the tree of products, as they are released

`QuodSchemes.SumCheck.Published` has what is published of each scheme of the text at every size, of
the instance that the record makes there. Here are the same statements of two schemes, each at one
size, where the digests stand in the place of the instance and of its prover: these are the theorems
of the release. A name ends with the static naturals.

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

end

end QuodSchemes.SumCheck.Released
