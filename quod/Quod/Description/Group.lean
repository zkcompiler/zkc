module

public import Quod.Description.Description

/-!
# Groups of roles

A group of roles of a description is a set of its roles (`RoleSet`): who is inside, the record
of each role with whether the group has it, and the address of each role, a natural of the
group's program. At a call, a group plays the roles of the child whose players are inside it
(`groupBelow`). The meaning of a description for a group and the code of the group both read
these.
-/

namespace Quod.Datum

@[expose] public section

/-- A set of roles of a description. -/
structure RoleSet where
  count : Nat
  /-- In increasing order. -/
  members : List Nat
  /-- The natural parameter of the program that is the address of role 0; the addresses of
  the roles follow in order. -/
  addresses : Nat

/-- The roles of `roles` among those of a signature, in increasing order. -/
def RoleSet.of (signature : DescriptionSignature) (roles : List Nat) : RoleSet :=
  ⟨signature.roles.length, (List.range signature.roles.length).filter (roles.contains ·),
    signature.naturals⟩

/-- Whether the set has a role. -/
def RoleSet.has (set : RoleSet) (role : Nat) : Bool :=
  set.members.contains role

/-- The address of a role: a natural parameter of the program. -/
def RoleSet.address (set : RoleSet) (role : Nat) : Size :=
  .parameter (set.addresses + role)

/-- The record of each role of a signature, with whether the set has the role. -/
def RoleSet.records (set : RoleSet) (signature : DescriptionSignature) : List (Bool × Role) :=
  signature.roles.zipIdx.map fun (record, role) => (set.has role, record)

/-- The records of the roles of the set, in order. -/
def RoleSet.inside (set : RoleSet) (signature : DescriptionSignature) : List Role :=
  ((set.records signature).filter (·.1)).map (·.2)

/-- The roles of a child that a group plays, given the player of each of the child's roles:
the inverse image of the group, in formal order. Two child roles can have the same player. In
that case a group containing that player keeps both roles. -/
def groupBelow (group players : List Nat) : List Nat :=
  (players.zipIdx.filter fun (player, _) => group.contains player).map Prod.snd

end

end Quod.Datum
