module

public import Quod.Datum.Def

/-!
# Descriptions

A description is a protocol written once for all its roles. It has one environment, the joint
one: a step binds values there, each with the roles that hold it, and a value is named by its
distance from the use, as in a definition. A role's program holds the values that the role
holds; the public ones are held by everyone.

A block of steps yields several values, with different holders: the output claim, which is
public, and what each role keeps of its own.

SKELETON: the data is real. Owed: canonical bytes (HOLE(datum.protocol.bytes)); the check of a
description (who holds what a step reads; that the declared types are the computed ones); a
loop whose number of rounds is known only at run time; an address for a private send among
more than two roles.
-/

namespace Quod.Datum

@[expose] public section

/-- A role. A public verifier sends only coins and samples only coins. -/
structure Role where
  publicVerifier : Bool

/-- Who holds a value of the joint environment. -/
inductive Holders where
  | everyone
  | roles (roles : List Nat)

/-- Whether a value is public. -/
def Holders.isEveryone : Holders → Bool
  | .everyone => true
  | .roles _ => false

/-- A value that a block yields: who holds it, and its type. -/
structure Bound where
  holders : Holders
  type : Ty

/-- A value carried through the rounds of a loop: who holds it, its type at the round (the
round is the innermost public natural), and where it starts. -/
structure Carried where
  holders : Holders
  type : Ty
  initial : Nat

mutual

/-- A step of a description. -/
inductive Step where
  /-- A statement of one role; only that role holds its value. -/
  | own (role : Nat) (statement : Statement)
  /-- A statement that every role runs on public values, with no operation; public. -/
  | shared (statement : Statement)
  /-- A role sends a value it holds. `receivers` is empty for a public send. Binds the value
  as the sender and the receivers hold it. -/
  | send (sender : Nat) (receivers : List Nat) (type : Ty) (value : Nat)
  /-- A role sends an oracle message of a kind. Binds its handle, which is public. -/
  | sendOracle (sender : Nat) (kind : Key) (payload : Nat)
  /-- A coin of a public verifier; public. -/
  | coin (verifier : Nat) (type : Ty)
  /-- A check is told: a slot of the description, at naturals and public values. It is not
  run in place: the decision runs it on the transcript. Binds nothing. -/
  | tell (check : Nat) (naturals : List NatExpr) (arguments : List Nat)
  /-- A branch among `roles`, each of which holds the subject. Every arm yields `results`.
  In an arm of a variant, value 0 is the payload, held by `roles`. -/
  | branch (roles : Holders) (form : BranchForm) (subject : Nat) (results : List Bound)
      (arms : List Protocol)
  /-- `bound` rounds among all roles. In `body` the round is the innermost public natural and
  the carried values are in scope, the last nearest; the body yields their next values. Binds
  the last carried values and then the sequence of the rounds' transcripts, which is public. -/
  | loop (bound : NatExpr) (carried : List Carried) (body : Protocol)
  /-- Another description, by slot. `roles` gives, for each of its roles, the role here that
  plays it; `witnesses` the value that each starts with. Binds its output claim, which is
  public, and then each of its roles' own result, held by the role that played it. The types
  are the slot's at these naturals. -/
  | call (protocol : Nat) (naturals : List NatExpr) (roles : List Nat) (claim : Nat)
      (witnesses : List Nat) (output : Ty) (results : List Ty) (transcript : Ty)

/-- Steps, and the positions after them of what the block yields. -/
inductive Protocol where
  | mk (steps : List Step) (results : List Nat)

end

/-- The type of a description, and of a slot for one. Its types are written over the families
of the description that holds it and over its own naturals. -/
structure DescriptionSignature where
  naturals : Nat
  roles : List Role
  /-- The input claim, which is public. -/
  claim : Ty
  /-- The witness that each role starts with (the empty tuple for none). -/
  witnesses : List Ty
  /-- The output claim, which is public. -/
  output : Ty
  /-- What each role ends with of its own (the empty tuple for none). -/
  results : List Ty
  /-- The public transcript: what is on the wire for everyone, in order. -/
  transcript : Ty
  /-- For each role, the operations that its program leaves unbound. -/
  roleInterfaces : List (List Key)
  /-- The operations that the program of no role leaves unbound: it only observes. -/
  observerInterface : List Key
  /-- The operations that the decision leaves unbound. -/
  decisionInterface : List Key

/-- A description. Its checks are among its slots: a check is a definition over the queries
of the kinds, with the public values it reads as parameters. At the start of `body` the values
in scope are the claim and then each role's witness, the last role's nearest. The body yields
the output claim and then each role's own result. -/
structure Description extends Header where
  signature : DescriptionSignature
  /-- The descriptions it calls; bound at linking. -/
  protocols : List DescriptionSignature
  body : Protocol

end

end Quod.Datum
