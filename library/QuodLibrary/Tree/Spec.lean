module

public import QuodLibrary.Tree.Datum
public import QuodLibrary.Tree.Wrapper
public import Demonstrandum.Statement.Ownership
public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# The meanings of the tree's unit, and its hash as one random function

Whether a position is below two to a depth, the bit of a position at a level, the equality of
two digests, each by its bytes in order, the place of a sibling at a level (the position shifted
down by the level, its last bit flipped), and a position below a bound as its natural.
The record of the unit supplies the reader of deployments of the tree provider over the line
(`entryWithReader`), at the line's sizes and the bounds of the handles and the openings that the
reader is written at; the record with no reader (`entry`) serves a library that deploys nothing
with the tree.

The hash of a leaf and the hash of a node are one random function from what they are asked at,
the bytes of a leaf or two digests, to a digest (`treePort`): two ports of one service, with one
cache, so the leaves and the nodes are hashed by one function whose inputs of the two
operations are apart. There is no domain tag or concrete hash function in this model.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum

@[expose] public section

/-- The naturals of a digest, in order. -/
def digestBytes {count : Nat} {bound : Fin count → Nat}
    (value : (position : Fin count) → Fin (bound position)) : List Nat :=
  List.ofFn fun position => (value position).val

/-- The meanings of the unit's functions over any carriers. -/
def entry (carrier : Carriers) (width : Nat) : UnitSpec carrier where
  declarations := declarations width
  functions :=
    ((.total fun _ (position, level, ()) => (show Nat from position).testBit level :
        FunctionMeaning carrier bit),
     (.total fun _ (left, right, ()) => decide (digestBytes left = digestBytes right) :
        FunctionMeaning carrier (same width)),
     (.total fun _ (position, depth, ()) =>
        decide ((show Nat from position) < 2 ^ (show Nat from depth)) :
        FunctionMeaning carrier inside),
     (.total fun _ (position, level, ()) =>
        ((show Nat from position) >>> (show Nat from level)) ^^^ 1 :
        FunctionMeaning carrier siblingPlace),
     (.total fun _ (position, ()) => position.val : FunctionMeaning carrier positionNatural), ())

/-- The record of the unit with the reader of deployments of the tree provider over the line, at
the line's width and capacity, at most `handles` handles and `openings` openings of each. -/
def entryWithReader (carrier : Carriers) (width lineWidth lineCapacity handles openings : Nat) :
    UnitSpec carrier :=
  { entry carrier width with
    deploymentReaders := [providerReader lineWidth lineCapacity width handles openings] }

/-! ## The hash of the tree -/

/-- A digest: a natural below 256 at each byte. -/
abbrev Digest (width : Nat) : Type := Fin width → Fin 256

/-- What the hash of the tree is asked at: the bytes of a leaf, or two digests. -/
abbrev Asked (width : Nat) : Type := ByteArray ⊕ Digest width × Digest width

private theorem literal_eval (value : Nat) (naturals indices : List Nat) :
    (Size.literal value).eval naturals indices = value := by
  rcases value with _ | value <;>
    simp [Size.literal, Term.insert, Term.coefficient, Size.eval, Term.evalAll, Term.eval,
      Atom.evalAll, Size.zero]

private theorem fin_pi {length other : Nat} {item : Fin length → Type} {same : Type}
    (equal : length = other) (each : ∀ position, item position = same) :
    ((position : Fin length) → item position) = (Fin other → same) := by
  subst equal
  exact congrArg (fun item : Fin length → Type => (position : Fin length) → item position)
    (funext each)

/-- The values of the type of a digest, at any static values, are digests. -/
theorem digest_values (carrier : Carriers) (width : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) :
    Digest width = El carrier ((digest width).eval naturals families []) :=
  (fin_pi (literal_eval width naturals []) fun _ =>
    congrArg Fin (literal_eval 256 naturals _)).symm

variable {v : Vocabulary} (I : Interpretation v) {width : Nat}
  (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
  (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))

/-- The hash of a leaf, asked at the bytes of the leaf. -/
def leafAsked : Ideal.Port I [(leafHash width).key] (Asked width) (Digest width) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key (leafHash width) d ns ts admitted leafFound inside
    subst d
    exact ⟨.inl (show ByteArray × Unit from args).1, digest_values I.carrier width ns _⟩

/-- The hash of a node, asked at the digests of its two children. -/
def nodeAsked : Ideal.Port I [(nodeHash width).key] (Asked width) (Digest width) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key (nodeHash width) d ns ts admitted nodeFound inside
    subst d
    exact ⟨.inr (cast (digest_values I.carrier width ns _).symm args.1,
      cast (digest_values I.carrier width ns _).symm args.2.1),
      digest_values I.carrier width ns _⟩

/-- The two hashes as one random function: a leaf at its bytes, a node at its children. -/
def treePort :
    Ideal.Port I [(leafHash width).key, (nodeHash width).key] (Asked width) (Digest width) :=
  (leafAsked I leafFound).join (nodeAsked I nodeFound)

/-- The random function of the tree's hash, installed under an instance name and a charge: the
class of its queries, leaves and nodes alike. -/
def oracle (instanceName charge : Key) : Ideal.Recipe I :=
  .oracle instanceName charge [leafPort width, nodePort width] (treePort I leafFound nodeFound)

end

end QuodLibrary.Tree
