module

public import QuodLibrary.Digest.Spec.Supplied
public import QuodLibrary.HashTree.Datum
public import Demonstrandum.Statement.Ownership
public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# The unit of the tree at a use, and its hashes as one random function

The unit of the tree at the key of a use (`entry`) declares under that key the two hashes and the
type of a digest that is said with its two functions, whose meanings are those of
`QuodLibrary.Digest.functionsAt`. Two uses of the tree are two units, each named by the key of its
use. A deployment names the tree's hash by `hashKey`.

The two hashes are asked at the bytes of a leaf or at two digests (`Asked`). Each is a port of the
operation it projects (`leafAsked`, `nodeAsked`), and the two joined are one random function from
what is asked to a digest (`treePort`): two ports of one service with one cache. The names of the
two ports (`leafPort`, `nodePort`) name the unit that owns the hashes at the use. `oracle` is the
random function installed under an instance name and a charge. There is no domain tag or concrete
hash function in this model.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum
open QuodLibrary.Digest (digest_values functionsAt)

/-! ## The unit at a use -/

/-- The name by which a deployment names the tree's hash. -/
def hashKey : Key := key% "tree.hash"

/-- The record of the unit at the key of a use, over carriers that hold the digests at the key of
the type of one that is said. -/
def entry (carrier : Carriers) (use : Key) (width : Nat)
    (held : Digest width = carrier (names use).type) : UnitSpec carrier where
  declarations := declarations use width
  functions := functionsAt held

/-! ## The hashes as one random function -/

/-- What the hash of the tree is asked at: the bytes of a leaf, or two digests. -/
abbrev Asked (width : Nat) : Type := List UInt8 ⊕ Digest width × Digest width

/-- The port of the hash of a leaf at the key of a use, owned by `owner`: the operation, asked at
the bytes. -/
def leafPort (owner : UnitName) (use : Key) (width : Nat) : PortName :=
  ⟨owner, (leafHash use width).key, key% "tree.leaf.bytes"⟩

/-- The port of the hash of a node at the key of a use, owned by `owner`: the operation, asked at
two digests. -/
def nodePort (owner : UnitName) (use : Key) (width : Nat) : PortName :=
  ⟨owner, (nodeHash use width).key, key% "tree.node.children"⟩

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}
  (leafFound : v.operationInScope? (leafHash use width).key = some (leafHash use width))
  (nodeFound : v.operationInScope? (nodeHash use width).key = some (nodeHash use width))

/-- The hash of a leaf, asked at the bytes of the leaf. -/
def leafAsked : Ideal.Port I [(leafHash use width).key] (Asked width) (Digest width) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key (leafHash use width) d ns ts admitted leafFound inside
    subst d
    exact ⟨.inl (show ByteArray × Unit from args).1.data.toList, digest_values I.carrier width ns _⟩

/-- The hash of a node, asked at the digests of its two children. -/
def nodeAsked : Ideal.Port I [(nodeHash use width).key] (Asked width) (Digest width) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key (nodeHash use width) d ns ts admitted nodeFound inside
    subst d
    exact ⟨.inr (cast (digest_values I.carrier width ns _).symm args.1,
      cast (digest_values I.carrier width ns _).symm args.2.1),
      digest_values I.carrier width ns _⟩

/-- The two hashes as one random function: a leaf at its bytes, a node at its children. -/
def treePort : Ideal.Port I [(leafHash use width).key, (nodeHash use width).key] (Asked width)
    (Digest width) :=
  (leafAsked I leafFound).join (nodeAsked I nodeFound)

/-- The random function of the tree's hash at a use, installed under an instance name and a charge:
the class of its queries, leaves and nodes alike. -/
def oracle (instanceName charge : Key) : Ideal.Recipe I :=
  .oracle instanceName charge
    [leafPort (declarations use width).name use width,
      nodePort (declarations use width).name use width] (treePort I leafFound nodeFound)

end QuodLibrary.HashTree

end
