module

import Demonstrandum.Statement.Sampling
import Demonstrandum.Semantics.Spec.Eval
import DemonstrandumTests.Support.Unwritten
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-! Worlds provide interfaces: every node has an answer, worlds are put together along their
interfaces with no proof, code at its interface runs under a world to a closed computation,
and an idealized operation is answered by a construction of the probability library through
its typed signature. -/

namespace DemonstrandumTests.Statement.World

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- An operation whose reply is a natural below its static parameter. -/
def challenge : OperationDecl := ⟨.declared key% "challenge", ⟨1, []⟩, [], .bounded (.parameter 0)⟩

/-- A hash: bytes to a natural below 256. -/
def hash : OperationDecl := ⟨.declared key% "hash", ⟨0, []⟩, [.bytes], .bounded (.literal 256)⟩

def vocabulary : Vocabulary := ⟨[], [], [hash], []⟩

-- A node admitted at five is insufficient for an interpretation. The declared
-- reply must be inhabited for every static input, including zero.
def invalid : Vocabulary := { vocabulary with operations := [hash, challenge] }

example : invalid.check = .error (.type "reply") := by decide +kernel
example : ({ invalid with operations := [challenge, hash] }).check =
    .error (.order "operations") := by decide +kernel

def actual (v : Vocabulary) (checked : v.check = .ok ()) (noKinds : v.kinds = [])
    (noFunctions : v.functions = []) : Interpretation v where
  checked := checked
  carrier := fun _ => Bool
  inhabited := fun _ => ⟨false⟩
  functions := by rw [noFunctions]; exact ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty noKinds

def base := actual vocabulary rfl rfl rfl

/-! ## Every node has an answer -/

-- With the static parameter zero the reply would have no value: that is no node.
example : admits invalid challenge [0] [] = false := rfl
example : admits invalid challenge [5] [] = true := rfl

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
    ProbComp (Except Ending (Val I.carrier)) :=
  (drawWorld I sampling).run
    (confine I [Core.coin.key, Core.sample.key] (meaning I code naturals inputs))

/-- A coin of a Boolean is a uniform Boolean. -/
example (I : Interpretation vocabulary) (sampling : Sampling I) :
    sampling.coins.handler ⟨⟨Core.coin, [], [.bool], rfl, ()⟩, rfl⟩ =
      liftM ($ᵗ Bool : ProbComp Bool) := rfl

/-! ## An idealized operation, through its typed signature

The world of a unit's operation is stated once, at every vocabulary that holds the unit's
declarations: a statement about code of several units uses it at its own vocabulary. -/

/-- The typed signature of the hash, and the lens: a node is one typed query. -/
def hashLens {whole : Vocabulary} (held : whole.holds vocabulary = true)
    (I : Interpretation whole) : Lens I [hash.key] where
  Index := ByteArray
  typed := ByteArray →ₒ Fin 256
  ask := ⟨fun operation => by
    obtain ⟨⟨declaration, naturals, types, admitted, value⟩, inside⟩ := operation
    have same := declaration_of_key hash declaration naturals types admitted
      (Vocabulary.operationInScope?_of_holds held rfl) inside
    subst same
    exact liftM ((ByteArray →ₒ Fin 256).query (show ByteArray × Unit from value).1)⟩

/-- The library's lazily sampled random oracle is the world of the hash. -/
noncomputable def randomOracleWorld {whole : Vocabulary} (held : whole.holds vocabulary = true)
    (I : Interpretation whole) : World I [hash.key] :=
  (hashLens held I).world ∅ (ByteArray →ₒ Fin 256).randomOracle

/-- Coins and the random oracle together. -/
noncomputable def model {whole : Vocabulary} (held : whole.holds vocabulary = true)
    (I : Interpretation whole) (sampling : Sampling I) : World I [Core.coin.key, hash.key] :=
  sampling.coins.or (randomOracleWorld held I)

/-- An adversary over the interface, under the model: a closed computation. -/
noncomputable example (I : Interpretation vocabulary) (sampling : Sampling I)
    (adversary : Adversary I (within [Core.coin.key, hash.key])) (inputs : List (Val I.carrier)) :
    ProbComp (Val I.carrier × (model (by decide) I sampling).State) :=
  (simulateQ (model (by decide) I sampling).handler (adversary.run inputs)).run
    (model (by decide) I sampling).initial

/-- A vocabulary of a statement about code of two units: the hash, and a unit with a type
and an operation of its own. -/
def wider : Vocabulary :=
  ⟨[⟨key% "field", true⟩], [], [hash, ⟨.declared key% "open", ⟨0, []⟩, [.bytes], .bool⟩],
    []⟩

def extended := actual wider rfl rfl rfl

example (bytes : ByteArray) :
    (hashLens (whole := wider) rfl extended).ask ⟨⟨hash, [], [], rfl, (bytes, ())⟩, rfl⟩ =
      (liftM ((ByteArray →ₒ Fin 256).query bytes) : OracleComp (ByteArray →ₒ Fin 256) (Fin 256)) := rfl

example (bytes : ByteArray) :
    (hashLens (whole := vocabulary) rfl base).ask ⟨⟨hash, [], [], rfl, (bytes, ())⟩, rfl⟩ =
      (liftM ((ByteArray →ₒ Fin 256).query bytes) : OracleComp (ByteArray →ₒ Fin 256) (Fin 256)) := rfl

/-- The same world of the hash, at the wider vocabulary. -/
noncomputable example (I : Interpretation wider) (sampling : Sampling I) :
    World I [Core.coin.key, hash.key] :=
  model (by decide) I sampling

-- A vocabulary that declares the hash with another reply does not hold the unit, so the
-- unit's world is not stated at it.
example : ({ wider with operations := [{ hash with reply := .bool }] }).holds
    vocabulary = false := by decide

end DemonstrandumTests.Statement.World
