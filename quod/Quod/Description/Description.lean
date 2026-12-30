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

A step of one role does one thing: it computes, it calls a definition, or it performs an
operation of its own. What a role does with a loop, a branch or a package of its own is a
definition that it calls. So a step holds no statement inside it, and every position that a
step names is a value of the joint environment.

A loop of a description has the number of rounds that the naturals fix: its rounds are among
all roles, and their transcripts are a sequence. What one role repeats until it succeeds is
not such a loop, since nothing of an attempt that failed is public. A signer whose response
may be to give up is such a role: its description is of one attempt, with the response a
case, and the attempts are a search around the role's program, outside the description, in
code that runs that program under what keeps the things it says until an attempt succeeds.
No such code is in the tree yet.

The joint check is in `Quod.Description.Typing`. A description has no interpreter of its
own. The programs and decision it gives are ordinary definitions. Still open are canonical
bytes, a public transcript entry for an answer that a verifier reads, and a value that
the verifier computes in place of a message (a first message that it recovers from the
response), which a decision can compute and no step of a description says.
-/

namespace Quod.Datum

@[expose] public section

/-- What a role can put on the public wire. A parameter denotes sends only.
Coin draws remain explicit. There is no separate parameter for the listeners. -/
inductive Announcement where
  | fixed (key : OperationKey)
  | sends (index : Nat)
  deriving DecidableEq

instance : Coe OperationKey Announcement := ⟨.fixed⟩

/-- Operations named explicitly. Only those can authorize a concrete step. -/
def Announcement.keys (entries : List Announcement) : List OperationKey :=
  entries.filterMap fun entry => match entry with
    | .fixed k => some k
    | _ => none

/-- Parameters bound by the sender and heard by everyone outside its group. -/
def Announcement.indices (entries : List Announcement) : List Nat :=
  entries.filterMap fun entry => match entry with
    | .sends i => some i
    | _ => none

/-- A role of a description. -/
structure Role where
  /-- Whether the role is of the public verifier: the program of the roles so marked together
  is what a statement about the description reads. The mark says who the verifier is, not
  what it does: whether the records declare that it hears and draws coins alone is decided
  of the description (`Description.publicCoin`). -/
  publicVerifier : Bool
  /-- The witness that the role starts with (the empty tuple for none). -/
  witness : Ty
  /-- What the role ends with of its own (the empty tuple for none). -/
  result : Ty
  /-- The operations of the role's own statements, and what the slots that it calls leave
  unbound. -/
  own : Interface
  /-- Public sends and coin draws, including the parameters of child protocols. -/
  says : List Announcement
  /-- The roles that it sends to in private. -/
  tells : List Nat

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

/-- A value carried through the rounds of a loop: who holds it, its type under the rounds
done and the rounds left (the two innermost public naturals), and where it starts. -/
structure Carried where
  holders : Holders
  type : Ty
  initial : Nat

/-- What a step computes with no operation: a value, or a call of a slot at naturals and
values. It binds one value of type `type`. -/
inductive Action where
  | compute (type : Ty) (value : Expression)
  | call (type : Ty) (slot : Nat) (naturals : List Size) (arguments : List Nat)

mutual

/-- A step of a description. -/
inductive Step where
  /-- One role computes; only that role holds the value. -/
  | own (role : Nat) (action : Action)
  /-- One role performs an operation of its own; only that role holds the reply. -/
  | perform (role : Nat) (type : Ty) (key : OperationKey) (statics : StaticArgs)
      (arguments : List Nat)
  /-- Every role computes, on public values; public. -/
  | shared (action : Action)
  /-- A role says a value it holds in public. Binds the value, which is public. -/
  | send (sender : Nat) (type : Ty) (value : Nat)
  /-- A role sends a value it holds to one role in private. Binds the value as the two hold
  it. -/
  | sendTo (sender receiver : Nat) (type : Ty) (value : Nat)
  /-- A role sends an oracle message of a kind at the kind's static arguments (the length at
  this round is one). Binds its handle, which is public. -/
  | sendOracle (sender : Nat) (kind : Key) (statics : StaticArgs) (payload : Nat)
  /-- A coin of a public verifier; public. -/
  | coin (verifier : Nat) (type : Ty)
  /-- A check is told: a slot of the description, at naturals and public values. It is not
  run in place: the decision runs it on the transcript. Binds nothing. -/
  | tell (check : Nat) (naturals : List Size) (arguments : List Nat)
  /-- A branch among `roles`, each of which holds the subject. Every arm yields `results`.
  In an arm of a variant, value 0 is the payload, held by `roles`. -/
  | branch (roles : Holders) (form : BranchForm) (subject : Nat) (results : List Bound)
      (arms : List Protocol)
  /-- `bound` rounds among all roles. In `body` the rounds done are the innermost public
  natural and the rounds after this one the next. The values in scope are the items at the
  round of the sequences at the positions `over`, each a sequence of `bound` items and each
  item held as its sequence is, and then the carried values, the last nearest; the body
  yields their next values. Binds the last carried values and then the sequence of the
  rounds' transcripts, which is public. -/
  | loop (bound : Size) (carried : List Carried) (over : List Nat) (body : Protocol)
  /-- Invoke a protocol slot. Each formal role has a player here and a witness.
  Bind the child's public transcript, then its public output, then the private results
  in formal order. With n roles the output is at position n and the transcript at n+1.
  Each private result belongs to the corresponding player, even if players repeat. -/
  | invoke (protocol : Nat) (naturals : List Size) (roles : List Nat) (claim : Nat)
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
  /-- The output claim, which is public. -/
  output : Ty
  /-- The public transcript: what is on the wire for everyone, in order. -/
  transcript : Ty
  /-- The operations that the decision leaves unbound: what its checks do. -/
  decisionInterface : Interface

/-- The public verifier of a description: its roles that are marked so, in order. The program
of these roles together is the verifier that a statement about the description reads. -/
def DescriptionSignature.verifiers (signature : DescriptionSignature) : List Nat :=
  (List.range signature.roles.length).filter fun role =>
    (signature.roles[role]?.map (·.publicVerifier)).getD false

/-- A description. Its checks are among its slots: a check reads public values
and may perform declared local operations. At the start of `body` the values
in scope are the claim and then each role's witness, the last role's nearest. The body yields
the output claim and then each role's own result. -/
structure Description extends Header where
  signature : DescriptionSignature
  /-- The descriptions it calls; bound at linking. -/
  protocols : List DescriptionSignature
  body : Protocol

end

end Quod.Datum
