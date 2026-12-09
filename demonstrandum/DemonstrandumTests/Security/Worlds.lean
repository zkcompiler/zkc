module

import Demonstrandum.Security.Spec.World
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-! Worlds provide interfaces: every node has an answer, worlds are put together along their
interfaces with no proof, code at its interface runs under a world to a closed computation,
and an idealized operation is answered by a construction of the probability library through
its typed signature. -/

namespace DemonstrandumTests.Security.Worlds

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- An operation whose reply is a natural below its static parameter. -/
def challenge : OperationDecl := ⟨.declared key% "challenge", ⟨1, []⟩, [], .bounded (.parameter 0)⟩

/-- A hash: bytes to a natural below 256. -/
def hash : OperationDecl := ⟨.declared key% "hash", ⟨0, []⟩, [.bytes], .bounded (.literal 256)⟩

def vocabulary : Vocabulary := ⟨[], [], [challenge, hash], []⟩

/-! ## Every node has an answer -/

-- With the static parameter zero the reply would have no value: that is no node.
example : admits vocabulary challenge [0] [] = false := rfl
example : admits vocabulary challenge [5] [] = true := rfl

/-- The reply type of every node has a value, with no hypothesis on the node. -/
example (I : Interpretation vocabulary) (operation : Operation I) :
    Nonempty ((operations I).Range operation) :=
  nonempty_of_hasValue I _ operation.hasReply

/-! ## Worlds along their interfaces -/

/-- The world of coins and samples: the two worlds together. Its interface is the two
interfaces, by computation. -/
def drawWorld (I : Interpretation vocabulary) (sampling : Sampling I) :
    World I [Core.coin.key, Core.sample.key] :=
  sampling.coins.or sampling.samples

/-- Code in hand, kept to its interface, under the world: a closed computation of its
outcome. -/
example (I : Interpretation vocabulary) (sampling : Sampling I) (code : Resolved)
    (naturals : List Nat) (inputs : List (Val I.carrier)) :
    ProbComp (Except Exit (Val I.carrier)) :=
  (drawWorld I sampling).run
    (confine I [Core.coin.key, Core.sample.key] (meaning I code naturals inputs))

/-- A coin of a Boolean is a uniform Boolean. -/
example (I : Interpretation vocabulary) (sampling : Sampling I) :
    sampling.coins.handler ⟨⟨Core.coin, [], [.bool], rfl, ()⟩, rfl⟩ =
      liftM (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp chance Bool) := rfl

/-! ## An idealized operation, through its typed signature -/

/-- The typed signature of the hash, and the lens: a node is one typed query. -/
def hashLens (I : Interpretation vocabulary) : Lens I [hash.key] where
  Index := ByteArray
  typed := ByteArray →ₒ Fin 256
  ask := ⟨fun operation => by
    obtain ⟨⟨declaration, naturals, types, admitted, value⟩, inside⟩ := operation
    have same := declaration_of_key hash declaration naturals types admitted rfl inside
    subst same
    exact liftM ((ByteArray →ₒ Fin 256).query (show ByteArray × Unit from value).1)⟩

/-- The library's lazily sampled random oracle is the world of the hash. -/
noncomputable def randomOracleWorld (I : Interpretation vocabulary) : World I [hash.key] :=
  (hashLens I).world ∅ (drawing (ByteArray →ₒ Fin 256).randomOracle)

/-- Coins and the random oracle together. -/
noncomputable def model (I : Interpretation vocabulary) (sampling : Sampling I) :
    World I [Core.coin.key, hash.key] :=
  sampling.coins.or (randomOracleWorld I)

/-- An adversary over the interface, under the model: a computation over draws alone. -/
noncomputable example (I : Interpretation vocabulary) (sampling : Sampling I)
    (adversary : Adversary I (within [Core.coin.key, hash.key])) (inputs : List (Val I.carrier)) :
    OracleComp chance (Val I.carrier × (model I sampling).State) :=
  (simulateQ (model I sampling).handler (adversary.run inputs)).run (model I sampling).initial

end DemonstrandumTests.Security.Worlds
