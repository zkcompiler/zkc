module

public import Quod.Description.Description

/-!
# Projection errors and structural requirements

A public computation, coin, public send, deferred check, loop or protocol call can
occur only among everyone. This ensures a skipped private branch never consumes
a public transcript entry or a callee slot. A block must return exactly as many values
as its context expects. These requirements are independent of the group of readers.

Use this structural check even for standalone projections of unchecked descriptions.
Joint typing additionally checks the actual permissions, operands and types.
-/

namespace Quod.Datum

@[expose] public section

/-- Why a description has no program for a set of roles, or no decision. -/
inductive ProjectError where
  /-- A step uses a value of the joint environment that the program does not hold: it is not
  in scope, or no role of the program holds it. -/
  | notHeld (value : Nat)
  /-- A step names a role that the description does not have. -/
  | noRole (role : Nat)
  /-- A step of a branch that not everyone takes is not of the branch's roles alone, or a
  value that the branch yields is held by a role outside them. -/
  | outsideBranch
  /-- A branch is among no role, or a value that a block yields is held by none. -/
  | noHolder
  /-- A call names no description among those called, or gives another number of players,
  witnesses or results than the called description has roles. -/
  | call (protocol : Nat)
  /-- A block yields another number of values than its place takes. -/
  | results
  deriving DecidableEq

/-- A role of a description of `count` roles. -/
def roleBelow (count role : Nat) : Except ProjectError Unit :=
  if role < count then pure () else throw (.noRole role)

/-- The holders are roles of a description of `count` roles, at least one, and all of them
are among `allowed`, the roles of the block. -/
def Holders.within (holders : Holders) (count : Nat) (allowed : Holders) :
    Except ProjectError Unit :=
  match holders with
  | .everyone => if allowed.isEveryone then pure () else throw .outsideBranch
  | .roles [] => throw .noHolder
  | .roles members => do
    members.forM (roleBelow count)
    match allowed with
    | .everyone => pure ()
    | .roles outer => if members.all outer.contains then pure () else throw .outsideBranch

/-- Every role has a part in the step, so its block is among everyone. -/
abbrev amongEveryone (count : Nat) (allowed : Holders) : Except ProjectError Unit :=
  Holders.everyone.within count allowed

/-- The step is of these roles, which are roles of its block. -/
abbrev amongRoles (count : Nat) (allowed : Holders) (roles : List Nat) :
    Except ProjectError Unit :=
  (Holders.roles roles).within count allowed

mutual

/-- The roles and the places of a step of a block among `allowed`, in a description of
`count` roles. -/
def Step.shape (count : Nat) (allowed : Holders) : Step → Except ProjectError Unit
  | .own role _ => amongRoles count allowed [role]
  | .perform role _ _ _ _ => amongRoles count allowed [role]
  | .shared _ => amongEveryone count allowed
  | .send sender _ _ => do
    roleBelow count sender
    amongEveryone count allowed
  | .sendTo sender receiver _ _ => amongRoles count allowed [sender, receiver]
  | .sendOracle sender _ _ _ => do
    roleBelow count sender
    amongEveryone count allowed
  | .coin verifier _ => do
    roleBelow count verifier
    amongEveryone count allowed
  | .tell _ _ _ => amongEveryone count allowed
  | .branch roles _ _ results arms => do
    roles.within count allowed
    results.forM (·.holders.within count roles)
    Protocol.shapes count roles results.length arms
  | .loop _ carried _ body => do
    amongEveryone count allowed
    carried.forM (·.holders.within count .everyone)
    body.shape count .everyone carried.length
  | .invoke protocol _ roles _ witnesses _ results _ => do
    amongEveryone count allowed
    roles.forM (roleBelow count)
    if witnesses.length = roles.length ∧ results.length = roles.length then pure ()
    else throw (.call protocol)
termination_by structural step => step

/-- The shape of each step. -/
def Step.shapes (count : Nat) (allowed : Holders) : List Step → Except ProjectError Unit
  | [] => pure ()
  | step :: rest => do
    step.shape count allowed
    Step.shapes count allowed rest
termination_by structural steps => steps

/-- The shape of a block among `allowed` that yields `places` values. -/
def Protocol.shape (count : Nat) (allowed : Holders) (places : Nat) :
    Protocol → Except ProjectError Unit
  | .mk steps results => do
    Step.shapes count allowed steps
    if results.length = places then pure () else throw .results
termination_by structural protocol => protocol

/-- The shape of each arm. -/
def Protocol.shapes (count : Nat) (allowed : Holders) (places : Nat) :
    List Protocol → Except ProjectError Unit
  | [] => pure ()
  | protocol :: rest => do
    protocol.shape count allowed places
    Protocol.shapes count allowed places rest
termination_by structural protocols => protocols

end

/-- The shape of a description: its body is among everyone, and yields the output claim and
a result for each role. -/
def Description.shape (description : Description) : Except ProjectError Unit :=
  description.body.shape description.signature.roles.length .everyone
    (1 + description.signature.roles.length)

end

end Quod.Datum
