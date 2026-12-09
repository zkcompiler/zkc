module

public import Quod.Datum.Def

/-!
# Descriptions

A description is a protocol written once for all its roles. It has one environment, the joint
one: every step binds one value there, and a value is named by its distance from the use, as
in a definition. A role holds some of those values: its own, and the public ones.

SKELETON: the data is real. Owed: canonical bytes (HOLE(datum.protocol.bytes)); a loop whose
bound a set of roles holds.
-/

namespace Quod.Datum

@[expose] public section

/-- A role. A public verifier sends only coins and samples only coins. -/
structure Role where
  publicVerifier : Bool

mutual

/-- A step of a description. -/
inductive Step where
  /-- A statement of one role; only that role holds its value. -/
  | own (role : Nat) (statement : Statement)
  /-- A value that every role computes from public values. -/
  | shared (type : Ty) (value : Expr)
  /-- A role sends a value it holds. `receivers` is empty for a public send. The receivers
  hold the value bound here. -/
  | send (sender : Nat) (receivers : List Nat) (type : Ty) (value : Nat)
  /-- A role sends an oracle message of a kind. The value bound here is its handle, which is
  public. -/
  | sendOracle (sender : Nat) (kind : Key) (payload : Nat)
  /-- A coin of the public verifier; public. -/
  | coin (type : Ty)
  /-- A check is told: a slot of the description, at naturals and public values. It is not
  run in place: the decision program runs it on the transcript. Binds the empty tuple. -/
  | tell (check : Nat) (naturals : List NatExpr) (arguments : List Nat)
  /-- A branch among `roles`, each of which holds the subject. Every step of an arm has all its
  participants among `roles`. -/
  | branch (roles : List Nat) (type : Ty) (form : BranchForm) (subject : Nat)
      (arms : List Protocol)
  /-- A loop with a static bound, among all roles; as a definition's loop. -/
  | loop (type : Ty) (bound : NatExpr) (state : Ty) (initial : Nat) (item : Ty) (body : Protocol)
  /-- Another description, by slot, on an input claim; the value bound is its output claim. -/
  | call (type : Ty) (protocol : Nat) (naturals : List NatExpr) (claim : Nat)

/-- Steps, and the position of the output claim after them. -/
inductive Protocol where
  | mk (steps : List Step) (claim : Nat)

end

/-- The type of a description, and of a slot for one. -/
structure DescriptionSignature where
  naturals : Nat
  roles : List Role
  /-- The input claim, which is public. -/
  claim : Ty
  /-- The witness that each role starts with (the empty tuple for none). -/
  witnesses : List Ty
  /-- The output claim. -/
  output : Ty
  /-- What each role ends with of its own (the empty tuple for none): a prover's output
  witness. -/
  results : List Ty

/-- A description. Its checks are among its slots: a check is a definition over the queries
of the kinds, with the public values it reads as parameters. -/
structure Description extends Header where
  signature : DescriptionSignature
  /-- The descriptions it calls; bound at linking. -/
  protocols : List DescriptionSignature
  /-- The steps; the position after them is the output claim's. -/
  body : Protocol
  /-- The position, after the steps, of each role's own result. -/
  results : List Nat

end

end Quod.Datum
