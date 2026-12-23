module

public import QuodLibrary.HashTree.Check
public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# The tree's hashes as one random function

The two hashes of the tree at the key of a use are asked at the bytes of a leaf or at two digests
(`Asked`). Each is a port of the operation it projects (`leafAsked`, `nodeAsked`), and the two
joined are one random function from what is asked to a digest (`treePort`). The names of the two
ports (`leafPort`, `nodePort`) name the unit that owns the hashes at the use.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum

/-- What the hash of the tree is asked at: the bytes of a leaf, or two digests. -/
abbrev Asked (width : Nat) : Type := ByteArray ⊕ Digest width × Digest width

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
    exact ⟨.inl (show ByteArray × Unit from args).1, digest_values I.carrier width ns _⟩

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

end QuodLibrary.HashTree

end
