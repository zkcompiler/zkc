module

public import Quod.Datum.Link

/-!
# Schemes, goals, manifests

A scheme is two linked entry definitions, `prove` and `verify`, at static arguments, with the
definition that generates its keys where it has keys, and with the goals it claims. A goal is
data; one function of the formal side gives its statement. Both hold code by digest where
they have bytes, and in hand where a statement speaks of them: one shape, with the way code
is held as its parameter.

A goal names its property by key: a game of the theory. So a further game (strong
unforgeability, a game for another class of adversary) is an entry of the theory and no
change of the datum. The error of a claim is data too: an expression over the scheme's
naturals, the adversary's budget and the advantages against the problems that the goal's
reductions solve. A claim cannot hide an assumption in its error.

SKELETON: the data is real. Owed: canonical bytes; the tag, a hole; the check of a goal
against what its property takes; a root in an error (a bound by rewinding).
-/

namespace Quod.Datum

/-! The keys of the properties that the theory gives a game from the start. They are exposed:
the statement of a goal is a function of the key, so a module that imports this one finds
which property a key is by evaluation. -/

@[expose] public section

namespace Property

def completeness : Key := key% "completeness"
def soundness : Key := key% "soundness"
def knowledge : Key := key% "knowledge"
def honestVerifierZeroKnowledge : Key := key% "honestVerifierZeroKnowledge"
def zeroKnowledge : Key := key% "zeroKnowledge"
def unforgeability : Key := key% "unforgeability"
def strongUnforgeability : Key := key% "strongUnforgeability"

end Property

end

public section

/-- The error of a claim. -/
inductive Error where
  /-- A constant: the ratio of two naturals written over the scheme's naturals. -/
  | ratio (numerator denominator : NatExpr)
  /-- How many queries of a named class the player may make. The game of the goal's property
  names its classes: operations of the model, and oracles of the game's own. -/
  | count (queries : Key)
  /-- The advantage of the solver that the goal's reduction at a position builds. -/
  | advantage (reduction : Nat)
  | add (left right : Error)
  | mul (left right : Error)

/-- A goal. `Code` is how the goal holds code: by digest, in a manifest and in bytes; in hand
(`Resolved`), in the statement that the formal side gives of it. -/
structure Goal (Code : Type) where
  /-- The property: the key of a game of the theory. -/
  property : Key
  /-- The relation: a definition from a claim, the payloads its handles name and a witness to a
  Boolean; code for statements only. -/
  relation : Code
  /-- For a property with a constructed algorithm: its code part, and the key of the theory's
  general construction. -/
  construction : Option (Code × Key)
  /-- For a claim under computational assumptions: for each, the code part of the reduction
  and the key of the problem that it solves. A reduction is code, as an extractor is. -/
  reductions : List (Code × Key) := []
  /-- What the claim bounds the adversary's advantage by. -/
  error : Error

/-- A scheme. -/
structure Scheme (Code : Type) where
  verify : Code
  prove : Code
  /-- For a scheme with keys: the definition that generates them, from what a setup gives and
  from an index. The key generation of a signature and the indexer of an argument with
  preprocessing are this one definition; `prove` and `verify` take the keys that it gives. -/
  keys : Option Code
  /-- The scheme's naturals: the static arguments of both entry definitions. -/
  naturals : List Nat
  goals : List (Goal Code)

set_option warn.sorry false in
/-- The tag: the digest of what `verify` reaches and of the scheme's naturals. Both entry
definitions take it as their first parameter, as bytes; it is not among the scheme's
naturals, which it digests. A verifier's key is not in the tag: the transcript line absorbs
it.

HOLE(datum.scheme.tag): the body. -/
def Scheme.tag (store : Store) (scheme : Scheme Digest) : Digest := sorry

/-- A goal of a release with what closes it, by name: the declaration that states it, the
theorem of that statement, and the registry entries that the theorem leaves open. -/
structure ClosedGoal where
  goal : Goal Digest
  claim : String
  proof : String
  hypotheses : List String

/-- What a release says of itself. -/
structure Manifest where
  tag : Digest
  /-- The digest of what `prove` reaches. -/
  prover : Digest
  goals : List ClosedGoal

end

end Quod.Datum
