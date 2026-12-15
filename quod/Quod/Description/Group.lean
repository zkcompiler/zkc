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

/-- The records of the roles at the positions that a test holds of: as many as the positions
below the number of roles that it holds of. -/
theorem zipIdx_filter_length {α : Type} (test : Nat → Bool) :
    (items : List α) → (start : Nat) →
    ((items.zipIdx start).filter fun entry => test entry.2).length =
      ((List.range' start items.length).filter test).length
  | [], _ => rfl
  | item :: rest, start => by
    simp only [List.zipIdx_cons, List.length_cons, List.range'_succ, List.filter_cons]
    have others := zipIdx_filter_length test rest (start + 1)
    cases test start <;> simp [others]

/-- **The public verifiers inside their own group are all of them**: the group of the public
verifiers of a signature has as many roles inside as the signature has public verifiers. -/
theorem RoleSet.inside_verifiers (signature : DescriptionSignature) :
    ((RoleSet.of signature signature.verifiers).inside signature).length =
      signature.verifiers.length := by
  have held : ∀ role ∈ List.range signature.roles.length,
      signature.verifiers.contains role =
        (signature.roles[role]?.map (·.publicVerifier)).getD false := by
    intro role within
    simp [DescriptionSignature.verifiers, List.mem_range.mp within]
  have members : (RoleSet.of signature signature.verifiers).members = signature.verifiers :=
    List.filter_congr held
  have counted := zipIdx_filter_length (signature.verifiers.contains ·) signature.roles 0
  simp only [RoleSet.inside, RoleSet.records, RoleSet.has, members, List.filter_map,
    List.length_map, Function.comp_def]
  rw [counted, ← List.range_eq_range']
  exact congrArg List.length (List.filter_congr held)

end

end Quod.Datum
