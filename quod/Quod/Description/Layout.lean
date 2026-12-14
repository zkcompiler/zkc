module

public import Quod.Datum.Check.Static
public import Quod.Description.Description

/-!
# The layout of a description

Typing returns its derivation, the layout: the description decorated with what typing
learned. Each step has a node with the values that it binds, with their holders and types, and
its entries on the public transcript; a branch has the layout of each arm and a loop the
layout of its body. The local description of each group of roles (`Quod.Description.Local`)
is a projection of the layout, and every consumer of a description is a fold of a local
description, so no consumer walks the steps again.
-/

namespace Quod.Datum

@[expose] public section

/-! ## Why a description has no code -/

/-- Why a description has no program for a set of roles, no decision or no hearer. -/
inductive ProjectError where
  /-- Typing refuses the description: code is generated from its layout only. -/
  | untyped (refusal : CheckError)
  /-- A step uses a value of the joint environment that the group does not hold: it is not
  in scope, or no role of the group holds it. -/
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
  /-- The view of the public verifier has no hearer: it does what a hearer cannot do. -/
  | unheard (refusal : CheckError)
  /-- The hearer is asked without its claim, and reads it. -/
  | readsClaim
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

/-! ## The layout -/

mutual

/-- One node of typing's derivation: the step; the values that it binds, the latest first,
each with its holders and its type; what it puts on the public transcript, in order; and the
layout of each block that it holds (each arm of a branch, the body of a loop). The blocks of
the step itself are read from the layouts and not from the step. -/
inductive LayoutNode where
  | node (step : Step) (binds : List Bound) (wire : List Ty) (blocks : List LayoutBlock)

/-- The layout of a block: the node of each step, and the positions after them of what the
block yields. -/
inductive LayoutBlock where
  | mk (nodes : List LayoutNode) (results : List Nat)

end

/-- The values that a node binds, the latest first. -/
def LayoutNode.binds : LayoutNode → List Bound
  | .node _ binds _ _ => binds

/-- What a node puts on the public transcript. -/
def LayoutNode.wire : LayoutNode → List Ty
  | .node _ _ wire _ => wire

/-- What the nodes of a block put on the public transcript, in order. -/
def LayoutNode.wires (nodes : List LayoutNode) : List Ty :=
  nodes.flatMap LayoutNode.wire

/-- The type of a block's public transcript: the tuple of its entries. -/
def LayoutBlock.transcript : LayoutBlock → Ty
  | .mk nodes _ => .tuple (LayoutNode.wires nodes)

/-- The layout of a description: the values in scope at the start (the claim, then each
role's witness, the last role's nearest) and the layout of its body, which yields the output
claim and then each role's own result. -/
structure Layout where
  start : List Bound
  body : LayoutBlock

end

end Quod.Datum
