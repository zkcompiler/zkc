module

import Demonstrandum.Security.Spec.World
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-! Worlds over the signature of an interface: a world of every operation of an interface
exists, code at its interface runs under it, and an idealized operation is answered by a
construction of the probability library through its typed signature. -/

namespace DemonstrandumTests.Security.Worlds

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## No operation of an interface asks for a value that does not exist -/

/-- An operation whose reply is a natural below its static parameter. -/
def challenge : OperationDecl := ⟨.declared ⟨"challenge"⟩, ⟨1, []⟩, [], .bounded (.parameter 0)⟩

/-- With the static parameter zero the reply would have no value; that node is no operation of
the interface. -/
example (I : Interpretation) :
    ¬ within [challenge] (⟨challenge, ⟨[0], []⟩, ()⟩ : Operation I) :=
  fun inside => Bool.noConfusion (show false = true from inside.2.reply)

/-- The reply type of every operation of an interface has a value. -/
example (I : Interpretation) (interface : List OperationDecl) (operation : Operation I)
    (inside : within interface operation) : Nonempty ((operations I).Range operation) :=
  nonempty_of_hasValue I _ inside.2.reply

/-! ## The world of the coins -/

/-- The world of an interface whose one operation is the coin. -/
def coinWorld {I : Interpretation} (sampling : Sampling I) : World I (within [Core.coin]) :=
  sampling.coins.narrow fun _ inside => ⟨List.mem_singleton.mp inside.1, inside.2⟩

/-- The world of an interface of coins and samples: the two worlds together. -/
noncomputable def drawWorld {I : Interpretation} (sampling : Sampling I) :
    World I (within [Core.coin, Core.sample]) :=
  (sampling.coins.or sampling.samples).narrow fun _ inside => by
    rcases List.mem_cons.mp inside.1 with isCoin | isSample
    · exact .inl ⟨isCoin, inside.2⟩
    · exact .inr ⟨List.mem_singleton.mp isSample, inside.2⟩

/-- Code in hand, at its interface, under the world: the strict run, with the world's state. -/
noncomputable example {I : Interpretation} (sampling : Sampling I) (code : Resolved)
    (naturals : List Nat) (inputs : List (Val I.carrier)) :
    ExceptT Exit (StateT Unit ProbComp) (Val I.carrier) :=
  simulateQ (strictWith (coinWorld sampling).handler)
    (confine I [Core.coin] (meaning I code naturals inputs))

/-- A coin of a Boolean is a uniform Boolean. -/
example {I : Interpretation} (sampling : Sampling I)
    (meets : (⟨Core.coin, ⟨[], [fun _ => .bool]⟩, ()⟩ : Operation I).Meets) :
    sampling.coins.handler ⟨⟨Core.coin, ⟨[], [fun _ => .bool]⟩, ()⟩, rfl, meets⟩ =
      liftM ($ᵗ Bool : ProbComp Bool) := rfl

/-! ## An idealized operation, through its typed signature -/

/-- A hash: bytes to a natural below 256. -/
def hash : OperationDecl := ⟨.declared ⟨"hash"⟩, ⟨0, []⟩, [.bytes], .bounded (.literal 256)⟩

/-- The typed signature of the hash, and the lens: a node is one typed query. -/
def hashLens (I : Interpretation) : Lens I (fun operation => operation.declaration = hash) where
  Index := ByteArray
  typed := ByteArray →ₒ Fin 256
  ask := ⟨fun
    | ⟨⟨_, _, value⟩, rfl⟩ =>
      liftM ((ByteArray →ₒ Fin 256).query (show ByteArray × Unit from value).1)⟩

/-- The library's lazily sampled random oracle is the world of the hash. -/
noncomputable def randomOracleWorld (I : Interpretation) :
    World I (fun operation => operation.declaration = hash) :=
  (hashLens I).world ∅ (ByteArray →ₒ Fin 256).randomOracle

/-- Coins and the random oracle together: the world of an interface with both. -/
noncomputable def model {I : Interpretation} (sampling : Sampling I) :
    World I (within [Core.coin, hash]) :=
  (sampling.coins.or (randomOracleWorld I)).narrow fun _ inside => by
    rcases List.mem_cons.mp inside.1 with isCoin | isHash
    · exact .inl ⟨isCoin, inside.2⟩
    · exact .inr (List.mem_singleton.mp isHash)

/-- An adversary over the interface, under the model: a closed computation. -/
noncomputable example {I : Interpretation} (sampling : Sampling I)
    (adversary : Adversary I (within [Core.coin, hash])) (inputs : List (Val I.carrier)) :
    ProbComp (Val I.carrier × (model sampling).State) :=
  (simulateQ (model sampling).handler (adversary.run inputs)).run (model sampling).initial

end DemonstrandumTests.Security.Worlds
