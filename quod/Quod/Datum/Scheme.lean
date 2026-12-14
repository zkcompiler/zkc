module

public import Quod.Datum.NatExpr
public import Quod.Datum.Ty

/-!
# Goals, and the entries of a release

A goal is data; one function of the formal side gives its statement. It holds code by digest
where it has bytes, and in hand where a statement speaks of it: one shape, with the way code is
held as its parameter. A goal claims a property of a checked scheme
(`Demonstrandum.CheckedScheme`): the scheme has one relation, and its verifier, its prover and
its keys are generated from its stages, so a goal names no entry of its own.

A goal names its property by key: a game of the theory. So a further game (strong
unforgeability, a game for another class of adversary) is an entry of the theory and no
change of the datum. The error of a claim is data too: an expression over the scheme's
naturals, the adversary's budget and the advantages against the problems that the goal's
reductions solve. A claim cannot hide an assumption in its error.

An algorithm that a goal needs (an extractor, the solver of a reduction) is constructed: the
key of a generic part in the theory's registry and a code part that the generic part calls.
The goal states strict counts of it, as data: how many runs of the adversary and how many
calls of the code part it makes, and for a reduction how many queries of each class of its
problem its solver makes, over the scheme's naturals and the adversary's budget. An advantage
against a problem is a claim only beside what the solver spends.

The entries of a release (`Scheme`) are what the store tags: the generated verifier and prover
and the generated keys, by digest, with the naturals and the goals. No statement reads them.

SKELETON: the data is real; the tag of a release is in `Quod.Store.Tag` and the manifest of a
release in `Quod.Store.Manifest`. Owed: canonical bytes; the cost of the code part beside its
calls.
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

/-- The class of the queries of the signing oracle, which the game of unforgeability has of its
own beside the model's: an error of that property may count them. -/
def signingClass : Key := key% "signing"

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
  /-- The square root: a bound by rewinding (the forking lemma) bounds the square of an
  advantage. -/
  | squareRoot (inner : Error)

/-- A number of queries: over the scheme's naturals and the budget of the goal's player. -/
inductive Count where
  | natural (value : NatExpr)
  /-- What the goal's player may ask of a named class of the goal's game. -/
  | queries (counted : Key)
  | add (left right : Count)
  | mul (left right : Count)

/-- A constructed algorithm: the key of a generic part in the theory's registry, the code part
that the generic part calls, and the strict counts that the goal states of it at the scheme's
naturals and the budget of the goal's player: how many runs of the adversary it makes at most,
and how many calls of the code part. It is never a function of Lean. -/
structure Constructed (Code : Type) where
  generic : Key
  code : Code
  runs : Count
  calls : Count

/-- A reduction of a goal: the constructed algorithm that solves the problem from a player of
the goal's game, the key of the problem, and what the solver asks at most of each named class
of the problem's game; of a class that is not listed, nothing. -/
structure Reduction (Code : Type) where
  construction : Constructed Code
  problem : Key
  counts : List (Key × Count) := []

/-- A goal. `Code` is how the goal holds code: by digest, in a manifest and in bytes; in hand
(`Resolved`), in the statement that the formal side gives of it. -/
structure Goal (Code : Type) where
  /-- The property: the key of a game of the theory. -/
  property : Key
  /-- For a property whose game takes an algorithm (an extractor): the algorithm. -/
  construction : Option (Constructed Code)
  /-- For a claim under computational assumptions: its reductions. -/
  reductions : List (Reduction Code) := []
  /-- What the claim bounds the adversary's advantage by. -/
  error : Error

/-- The entries of a release, as the store tags them: the verifier and the prover that the
generation gives a checked scheme, the keys where a stage generates them, the scheme's
naturals and its goals. A statement reads the checked scheme and not this record. -/
structure Scheme (Code : Type) where
  verify : Code
  prove : Code
  /-- The program that generates the keys, where the scheme has a setup stage. -/
  keys : Option Code
  /-- The scheme's naturals: the static arguments of the generated programs. -/
  naturals : List Nat
  goals : List (Goal Code)

end

end Quod.Datum
